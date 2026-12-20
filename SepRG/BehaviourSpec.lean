import SepRG.Interference

/-!
# Resources as behavioural specifications

A variant of `SepRG.Interference` in which a resource's point is read as a *behaviour* rather
than a set of states. A resource `x = (R, S)` specifies

    ⟦x⟧ = [R ; ρ*] ⋒ rely ρ ⋒ guar γ        (ρ = ⋃ S′, γ = ⋃ S)

in assumption–commitment form: while the environment's steps are in the rely, the program's
steps are in the guarantee, and, if the environment kept to the rely throughout, the run as a
whole relates its first and last states by `R ; ρ*`. The point is made *tolerant* of the rely
(`R ; ρ*`) because the environment's steps are part of the run.

## Main results

* `par_ACR` : the parallel rule for such specifications. The end-to-end relations combine by
  intersection: the merged run satisfies `R` whenever `R₁ ∩ R₂ ⊆ R`.
* `par_bspec` : `⟦·⟧` is a lax morphism of partial monoids, `⟦y⟧ ∥ ⟦z⟧ ⊆ ⟦y ∗ z⟧`, under the
  condition `tol y ∩ tol z ⊆ tol (y ∗ z)` on the tolerant points. This is the relational
  analogue of `states (y ∗ z) = states y ∩ states z`, and fails in general (two commuting
  relations can each be defined where their composite is not).
* `Liberation` : liberation by the Galois connection between commands and assertions,
  `E c = γ (P ∗ (P -∗ α c))`; it is extensive, monotone and idempotent for any `P`.
-/

namespace SepRG.BehaviourSpec

open SepAlg SepRG.Interference

variable {σ : Type}

/-! ### Specifications with an end-to-end relation -/

/-- The environment's steps in `t` are all in `r`. -/
def EnvIn (r : Set (σ × σ)) (t : Trace σ) : Prop := ∀ j < t.len, ¬ t.prog j → t.step j ∈ r

/-- While the environment keeps to `r`, program steps are in `g`; and if it keeps to `r`
throughout, the run relates its endpoints by `R`. -/
def ACR (R r g : Set (σ × σ)) : Set (Trace σ) :=
  AC Set.univ r g ∩ {t | EnvIn r t → (t.st 0, t.st t.len) ∈ R}

/-- The key step of the parallel rule: if the environment of the merge keeps to `r`, each side
keeps its guarantee, and so each side's environment keeps to its rely. -/
theorem par_env {r₁ r₂ r g₁ g₂ : Set (σ × σ)} (hr₁ : r ⊆ r₁) (hr₂ : r ⊆ r₂)
    (h₁₂ : g₁ ⊆ r₂) (h₂₁ : g₂ ⊆ r₁) {t₁ t₂ t : Trace σ}
    (h₁ : t₁ ∈ AC Set.univ r₁ g₁) (h₂ : t₂ ∈ AC Set.univ r₂ g₂) (hm : Merge t₁ t₂ t)
    (henv : EnvIn r t) : EnvIn r₁ t₁ ∧ EnvIn r₂ t₂ := by
  have key : ∀ k < t.len, (t₁.prog k → t.step k ∈ g₁) ∧ (t₂.prog k → t.step k ∈ g₂) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      have hj : ∀ j < k, j < t.len := fun j hj => lt_trans hj hk
      constructor
      · intro hk₁
        have env : ∀ j < k, ¬ t₁.prog j → t₁.step j ∈ r₁ := by
          intro j hjk hnp
          rw [hm.step₁ (hj j hjk)]
          by_cases hpj : t.prog j
          · exact h₂₁ ((ih j hjk (hj j hjk)).2
              (((hm.prog_iff j (hj j hjk)).mp hpj).resolve_left hnp))
          · exact hr₁ (henv j (hj j hjk) hpj)
        have := h₁ k (by rw [hm.len₁]; exact hk) trivial env hk₁
        rwa [hm.step₁ hk] at this
      · intro hk₂
        have env : ∀ j < k, ¬ t₂.prog j → t₂.step j ∈ r₂ := by
          intro j hjk hnp
          rw [hm.step₂ (hj j hjk)]
          by_cases hpj : t.prog j
          · exact h₁₂ ((ih j hjk (hj j hjk)).1
              (((hm.prog_iff j (hj j hjk)).mp hpj).resolve_right hnp))
          · exact hr₂ (henv j (hj j hjk) hpj)
        have := h₂ k (by rw [hm.len₂]; exact hk) trivial env hk₂
        rwa [hm.step₂ hk] at this
  constructor
  · intro j hj hnp
    rw [hm.len₁] at hj
    rw [hm.step₁ hj]
    by_cases hpj : t.prog j
    · exact h₂₁ ((key j hj).2 (((hm.prog_iff j hj).mp hpj).resolve_left hnp))
    · exact hr₁ (henv j hj hpj)
  · intro j hj hnp
    rw [hm.len₂] at hj
    rw [hm.step₂ hj]
    by_cases hpj : t.prog j
    · exact h₁₂ ((key j hj).1 (((hm.prog_iff j hj).mp hpj).resolve_right hnp))
    · exact hr₂ (henv j hj hpj)

/-- The parallel rule: guarantees as in `par_AC`, and the end-to-end relations intersect. -/
theorem par_ACR {R₁ R₂ R r₁ r₂ r g₁ g₂ g : Set (σ × σ)} (hR : R₁ ∩ R₂ ⊆ R)
    (hr₁ : r ⊆ r₁) (hr₂ : r ⊆ r₂) (h₁₂ : g₁ ⊆ r₂) (h₂₁ : g₂ ⊆ r₁) (hg₁ : g₁ ⊆ g)
    (hg₂ : g₂ ⊆ g) : par (ACR R₁ r₁ g₁) (ACR R₂ r₂ g₂) ⊆ ACR R r g := by
  rintro t ⟨t₁, h₁, t₂, h₂, hm⟩
  refine ⟨par_AC (p := Set.univ) (fun _ _ => ⟨trivial, trivial⟩)
      hr₁ hr₂ h₁₂ h₂₁ hg₁ hg₂ ⟨t₁, h₁.1, t₂, h₂.1, hm⟩, ?_⟩
  intro henv
  obtain ⟨e₁, e₂⟩ := par_env hr₁ hr₂ h₁₂ h₂₁ h₁.1 h₂.1 hm henv
  have end₁ := h₁.2 e₁
  have end₂ := h₂.2 e₂
  rw [hm.len₁, hm.st₁ 0 (Nat.zero_le _), hm.st₁ _ le_rfl] at end₁
  rw [hm.len₂, hm.st₂ 0 (Nat.zero_le _), hm.st₂ _ le_rfl] at end₂
  exact hR ⟨end₁, end₂⟩

/-! ### Resources -/

/-- The point of a resource, made tolerant of its rely: `R ; ρ*`. -/
def tol (x : relResource σ) : Set (σ × σ) :=
  {e | ∃ u, x.point e.1 u ∧ Relation.ReflTransGen (fun a b => (a, b) ∈ relyRel x) u e.2}

/-- The behavioural specification of a resource. -/
def bspec (x : relResource σ) : Set (Trace σ) := ACR (tol x) (relyRel x) (guarRel x)

/-- The lax morphism, given that tolerant points intersect to the tolerant point of the
merge. -/
theorem par_bspec {y z : relResource σ} (h : y ## z)
    (hR : tol y ∩ tol z ⊆ tol (partial_semigroup.mul y z)) :
    par (bspec y) (bspec z) ⊆ bspec (partial_semigroup.mul y z) :=
  par_ACR hR (rely_mul_subset_left y z) (rely_mul_subset_right y z) (guar_subset_rely h)
    (guar_subset_rely (ClosedSet.D_comm.mp h)) (guar_subset_guar_mul_left y z)
    (guar_subset_guar_mul_right y z)

/-- The empty point specifies only runs in which the environment breaks the rely. -/
theorem bspec_empty {x : relResource σ} (hx : ∀ a b, ¬ x.point a b) {t : Trace σ}
    (ht : t ∈ bspec x) : ¬ EnvIn (relyRel x) t := fun henv => by
  obtain ⟨u, hu, -⟩ := ht.2 henv
  exact hx _ _ hu

/-! ### Liberation by the Galois connection -/

section Liberation

set_option linter.unusedSectionVars false

variable {ρ : Type} [partial_semigroup ρ] (spec : ρ → Set (Trace σ))

/-- The strongest command meeting every resource in `X`. -/
def γ (X : Assertion ρ) : Set (Trace σ) := ⋂ (r : ρ) (_ : X r), spec r

/-- The resources whose specification `c` meets. -/
def α (c : Set (Trace σ)) : Assertion ρ := ConvolutionAlgebra.ofFun fun r => c ⊆ spec r

theorem galois {c : Set (Trace σ)} {X : Assertion ρ} : c ⊆ γ spec X ↔ X ≤ α spec c := by
  simp only [γ, Set.subset_iInter_iff]
  exact ⟨fun h r hr => h r hr, fun h r hr => h r hr⟩

@[gcongr] theorem γ_anti {X Y : Assertion ρ} (h : X ≤ Y) : γ spec Y ⊆ γ spec X :=
  (galois spec).mpr (h.trans ((galois spec).mp le_rfl))

@[gcongr] theorem α_anti {c d : Set (Trace σ)} (h : c ⊆ d) : α spec d ≤ α spec c :=
  fun _ hr => h.trans hr

variable [partial_monoid ρ] [commutative_partial_semigroup ρ]

/-- Liberating `P` from `c`: the strongest command meeting every resource that owns `P` and
whose every `P`-variant `c` meets. -/
def lib (P : Assertion ρ) (c : Set (Trace σ)) : Set (Trace σ) :=
  γ spec (P * (P -∗ α spec c))

theorem le_lib (P : Assertion ρ) (c : Set (Trace σ)) : c ⊆ lib spec P c :=
  (galois spec).mpr wand_elim

@[gcongr] theorem lib_mono (P : Assertion ρ) {c d : Set (Trace σ)} (h : c ⊆ d) :
    lib spec P c ⊆ lib spec P d :=
  γ_anti spec (sep_mono_right (bres_iso (α_anti spec h)))

theorem lib_lib (P : Assertion ρ) (c : Set (Trace σ)) :
    lib spec P (lib spec P c) = lib spec P c := by
  refine le_antisymm ?_ (le_lib spec P _)
  -- `α (γ X) ⊇ X`, and the interior is idempotent
  have hX : P * (P -∗ α spec c) ≤ α spec (lib spec P c) := (galois spec).mp le_rfl
  refine γ_anti spec ?_
  calc P * (P -∗ α spec c)
      ≤ P * (P -∗ P * (P -∗ α spec c)) := sep_mono_right (le_wand_sep P _)
    _ ≤ P * (P -∗ α spec (lib spec P c)) := sep_mono_right (bres_iso hX)

end Liberation

end SepRG.BehaviourSpec
