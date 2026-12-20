import SepAlg.RelResource

/-!
# Resources as interference specifications

An experiment in convolving into commands rather than `Prop`. A relational resource `x` is read
as a rely-guarantee specification:

* its *guarantee* is the union of its basis: the program's steps are among the relations it
  owns;
* its *rely* is the union of the commutant of its basis: the environment's steps commute with
  everything it owns;
* its *precondition* is the states it describes.

Commands are sets of finite traces in which every step is a program step or an environment
step, and parallel composition synchronises traces: at each step at most one side takes a
program step, which the other sees as an environment step. The specification `⟦x⟧` is in
assumption–commitment form: as long as the initial state is in `states x` and every environment
step so far is in the rely, every program step is in the guarantee (`AC`). The assumptions
matter: if a violation did not release the commitment, the lax morphism below would fail,
because `states (y ∗ z)` is only included in `states y ∩ states z`.

## Main results

* `par_AC` : the rely-guarantee parallel rule, in this model.
* `par_spec` : `⟦·⟧` is a lax morphism of partial monoids: for compatible `y` and `z`,
  `⟦y⟧ ∥ ⟦z⟧ ⊆ ⟦y ∗ z⟧`. Compatibility of resources is exactly the rely-guarantee side condition
  (each guarantee lies in the other's rely).
* `lift_mul_le` : convolving lifted assertions with `∥` stays within the specification of the
  whole: `(P̂ ∗ Q̂) x ≤ ⟦x⟧`. So `P ∗ Q` says the behaviour splits into a thread confined to a
  `P`-resource and one confined to a `Q`-resource.
* `rely_stable` : the states of a resource are stable under its own rely, for free from
  commutation.
* `skip_le_spec` : doing nothing meets every specification.
* For points-to: the rely never changes the focus (`rely_pt`), and the guarantee includes every
  update of it (`set_mem_guar_pt`).
-/

namespace SepRG.Interference

open SepAlg SepAlg.RelLens Optics

variable {σ : Type}

/-! ### Traces and parallel composition -/

/-- A finite trace: `len` steps, step `i` going from `st i` to `st (i + 1)`, each a program
step or an environment step. Values beyond `len` are irrelevant. -/
structure Trace (σ : Type) where
  len : ℕ
  st : ℕ → σ
  prog : ℕ → Prop

namespace Trace

/-- Step `i`, as a pair of states. -/
def step (t : Trace σ) (i : ℕ) : σ × σ := (t.st i, t.st (i + 1))

end Trace

/-- `t` is a synchronisation of `t₁` and `t₂`: the same states, and each program step of `t`
is a program step of exactly one side. -/
structure Merge (t₁ t₂ t : Trace σ) : Prop where
  len₁ : t₁.len = t.len
  len₂ : t₂.len = t.len
  st₁ : ∀ i ≤ t.len, t₁.st i = t.st i
  st₂ : ∀ i ≤ t.len, t₂.st i = t.st i
  prog_iff : ∀ i < t.len, t.prog i ↔ t₁.prog i ∨ t₂.prog i
  disj : ∀ i < t.len, ¬ (t₁.prog i ∧ t₂.prog i)

theorem Merge.step₁ {t₁ t₂ t : Trace σ} (h : Merge t₁ t₂ t) {i : ℕ} (hi : i < t.len) :
    t₁.step i = t.step i :=
  Prod.ext (h.st₁ i hi.le) (h.st₁ (i + 1) hi)

theorem Merge.step₂ {t₁ t₂ t : Trace σ} (h : Merge t₁ t₂ t) {i : ℕ} (hi : i < t.len) :
    t₂.step i = t.step i :=
  Prod.ext (h.st₂ i hi.le) (h.st₂ (i + 1) hi)

/-- Parallel composition of sets of traces. -/
def par (c d : Set (Trace σ)) : Set (Trace σ) := {t | ∃ t₁ ∈ c, ∃ t₂ ∈ d, Merge t₁ t₂ t}

@[gcongr] theorem par_mono {c c' d d' : Set (Trace σ)} (hc : c ⊆ c') (hd : d ⊆ d') :
    par c d ⊆ par c' d' :=
  fun _ ⟨t₁, h₁, t₂, h₂, hm⟩ => ⟨t₁, hc h₁, t₂, hd h₂, hm⟩

/-- Doing nothing: only environment steps. -/
def skip : Set (Trace σ) := {t | ∀ i < t.len, ¬ t.prog i}

/-! ### Assumption–commitment specifications -/

/-- From a state in `p`, while the environment's steps are in `r`, the program's steps are in
`g`. -/
def AC (p : Set σ) (r g : Set (σ × σ)) : Set (Trace σ) :=
  {t | ∀ i < t.len, t.st 0 ∈ p → (∀ j < i, ¬ t.prog j → t.step j ∈ r) → t.prog i →
    t.step i ∈ g}

/-- The parallel rule: if each side's guarantee lies in the other's rely, the composition
guarantees the union, relying on what both rely on. -/
theorem par_AC {p₁ p₂ p : Set σ} {r₁ r₂ r g₁ g₂ g : Set (σ × σ)} (hp : p ⊆ p₁ ∩ p₂)
    (hr₁ : r ⊆ r₁) (hr₂ : r ⊆ r₂) (h₁₂ : g₁ ⊆ r₂) (h₂₁ : g₂ ⊆ r₁) (hg₁ : g₁ ⊆ g)
    (hg₂ : g₂ ⊆ g) : par (AC p₁ r₁ g₁) (AC p₂ r₂ g₂) ⊆ AC p r g := by
  rintro t ⟨t₁, h₁, t₂, h₂, hm⟩ i hi hp0 hrel hprog
  -- up to step `i`, each side keeps its guarantee: by induction, since each side's environment
  -- is the outer environment or the other side
  have key : ∀ k, k ≤ i →
      (t₁.prog k → t.step k ∈ g₁) ∧ (t₂.prog k → t.step k ∈ g₂) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hki
      have hk : k < t.len := lt_of_le_of_lt hki hi
      have hj : ∀ j < k, j < t.len := fun j hj => lt_trans hj hk
      constructor
      · intro hk₁
        have env : ∀ j < k, ¬ t₁.prog j → t₁.step j ∈ r₁ := by
          intro j hjk hnp
          rw [hm.step₁ (hj j hjk)]
          by_cases hpj : t.prog j
          · have : t₂.prog j := ((hm.prog_iff j (hj j hjk)).mp hpj).resolve_left hnp
            exact h₂₁ ((ih j hjk (le_trans hjk.le hki)).2 this)
          · exact hr₁ (hrel j (lt_of_lt_of_le hjk hki) hpj)
        have := h₁ k (by rw [hm.len₁]; exact hk)
          (by rw [hm.st₁ 0 (Nat.zero_le _)]; exact (hp hp0).1) env hk₁
        rwa [hm.step₁ hk] at this
      · intro hk₂
        have env : ∀ j < k, ¬ t₂.prog j → t₂.step j ∈ r₂ := by
          intro j hjk hnp
          rw [hm.step₂ (hj j hjk)]
          by_cases hpj : t.prog j
          · have : t₁.prog j := ((hm.prog_iff j (hj j hjk)).mp hpj).resolve_right hnp
            exact h₁₂ ((ih j hjk (le_trans hjk.le hki)).1 this)
          · exact hr₂ (hrel j (lt_of_lt_of_le hjk hki) hpj)
        have := h₂ k (by rw [hm.len₂]; exact hk)
          (by rw [hm.st₂ 0 (Nat.zero_le _)]; exact (hp hp0).2) env hk₂
        rwa [hm.step₂ hk] at this
  rcases (hm.prog_iff i hi).mp hprog with h | h
  · exact hg₁ ((key i le_rfl).1 h)
  · exact hg₂ ((key i le_rfl).2 h)

/-! ### Resources as specifications -/

/-- The guarantee of a resource: the union of its basis. -/
def guarRel (x : relResource σ) : Set (σ × σ) := {e | ∃ q ∈ x.basis.carrier, q e.1 e.2}

/-- The rely of a resource: the union of the commutant of its basis. -/
def relyRel (x : relResource σ) : Set (σ × σ) :=
  {e | ∃ q ∈ (relCommuteRel σ).polar x.basis.carrier, q e.1 e.2}

/-- The specification of a resource. -/
def spec (x : relResource σ) : Set (Trace σ) :=
  AC (PointedResource.states x) (relyRel x) (guarRel x)

/-- Compatibility is the rely-guarantee side condition. -/
theorem guar_subset_rely {y z : relResource σ} (h : y ## z) : guarRel y ⊆ relyRel z :=
  fun _ ⟨q, hq, he⟩ => ⟨q, h hq, he⟩

theorem guar_subset_guar_mul_left (y z : relResource σ) :
    guarRel y ⊆ guarRel (partial_semigroup.mul y z) :=
  fun _ ⟨q, hq, he⟩ => ⟨q, SymmRel.subset_polar_polar _ (Or.inl hq), he⟩

theorem guar_subset_guar_mul_right (y z : relResource σ) :
    guarRel z ⊆ guarRel (partial_semigroup.mul y z) :=
  fun _ ⟨q, hq, he⟩ => ⟨q, SymmRel.subset_polar_polar _ (Or.inr hq), he⟩

theorem polar_basis_mul (y z : relResource σ) :
    (relCommuteRel σ).polar (partial_semigroup.mul y z).basis.carrier =
      (relCommuteRel σ).polar y.basis.carrier ∩ (relCommuteRel σ).polar z.basis.carrier := by
  change (relCommuteRel σ).polar ((relCommuteRel σ).polar ((relCommuteRel σ).polar
    (y.basis.carrier ∪ z.basis.carrier))) = _
  rw [SymmRel.polar_polar_polar, SymmRel.polar_union]

theorem rely_mul_subset_left (y z : relResource σ) :
    relyRel (partial_semigroup.mul y z) ⊆ relyRel y := by
  rintro _ ⟨q, hq, he⟩
  rw [polar_basis_mul] at hq
  exact ⟨q, hq.1, he⟩

theorem rely_mul_subset_right (y z : relResource σ) :
    relyRel (partial_semigroup.mul y z) ⊆ relyRel z := by
  rintro _ ⟨q, hq, he⟩
  rw [polar_basis_mul] at hq
  exact ⟨q, hq.2, he⟩

/-- The specification is a lax morphism: compatible resources run in parallel within the
specification of their merge. -/
theorem par_spec {y z : relResource σ} (h : y ## z) :
    par (spec y) (spec z) ⊆ spec (partial_semigroup.mul y z) :=
  par_AC (StateResource.states_mul_subset h) (rely_mul_subset_left y z)
    (rely_mul_subset_right y z) (guar_subset_rely h) (guar_subset_rely (ClosedSet.D_comm.mp h))
    (guar_subset_guar_mul_left y z) (guar_subset_guar_mul_right y z)

/-- The parallel rule for programs: programs meeting the specifications of compatible resources
run in parallel within the specification of their merge. -/
theorem par_rule {c d : Set (Trace σ)} {y z : relResource σ} (hc : c ⊆ spec y)
    (hd : d ⊆ spec z) (h : y ## z) : par c d ⊆ spec (partial_semigroup.mul y z) :=
  (par_mono hc hd).trans (par_spec h)

/-- Doing nothing meets every specification. -/
theorem skip_le_spec (x : relResource σ) : skip ⊆ spec x :=
  fun _ ht i hi _ _ hp => absurd hp (ht i hi)

/-- The states of a resource are stable under its rely: environment steps commute with its
point. -/
theorem rely_stable (x : relResource σ) {s s' : σ} (hs : s ∈ PointedResource.states x)
    (he : (s, s') ∈ relyRel x) : s' ∈ PointedResource.states x := by
  obtain ⟨u, hu⟩ := hs
  obtain ⟨q, hq, hss'⟩ := he
  have hc := rel_mem_polar.mp hq x.point x.point_mem_basis
  have : Endorel.comp x.point q u s' := ⟨s, hu, hss'⟩
  rw [hc] at this
  obtain ⟨w, _, hw⟩ := this
  exact ⟨w, hw⟩

/-! ### Points-to -/

variable {a : Type} (l : LawfulLens σ a)

/-- The rely of `l ↦ v` never changes the focus. -/
theorem rely_pt (v : a) : relyRel (mapsTo l v) ⊆ {e | l.get e.2 = l.get e.1} :=
  fun _ ⟨_, hq, he⟩ => (ignores_of_mem_polar_basis hq).get_eq he

/-- The guarantee of `l ↦ v` includes every update of the focus. -/
theorem set_mem_guar_pt (v : a) (s : σ) (b : a) : (s, l.set s b) ∈ guarRel (mapsTo l v) :=
  ⟨setRel l b, setRel_mem_basis l b, rfl⟩

/-! ### Convolving into commands -/

/-- Commands of the trace model, with parallel composition as the product. -/
def Cmd (σ : Type) : Type := Set (Trace σ)

instance : CompleteLattice (Cmd σ) := inferInstanceAs (CompleteLattice (Set (Trace σ)))

instance : Mul (Cmd σ) := ⟨par⟩

/-- Lifting an assertion: each resource it holds of, to its specification. -/
def lift (P : Assertion (relResource σ)) : ConvolutionAlgebra (relResource σ) (Cmd σ) :=
  fun y => ⨆ (_ : P y), (spec y : Cmd σ)

/-- `P ∗ Q`, convolved with `∥`, stays within the specification of the whole: the behaviour
splits into a thread confined to a `P`-resource and one confined to a compatible
`Q`-resource. -/
theorem lift_mul_le (P Q : Assertion (relResource σ)) (x : relResource σ) :
    (lift P * lift Q) x ≤ (spec x : Cmd σ) := by
  rw [ConvolutionAlgebra.mul_apply]
  refine iSup_le fun y => iSup_le fun z => iSup_le fun ⟨hD, hx⟩ => ?_
  subst hx
  exact (par_mono (iSup_le fun _ => le_rfl) (iSup_le fun _ => le_rfl)).trans (par_spec hD)

end SepRG.Interference
