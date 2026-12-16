import SepRG.Interference
import SepAlgArchive.Liberation

/-!
# Liberation from parallel composition, in the trace model

The abstract development (`RGAlgebra.Liberation`) computes liberation as `P ∥ L c`, from two
hypotheses: a left adjoint `L` of `P ∥ ·`, and cancellation of the liberated thread against
`P`. Here both are discharged in the trace model of `SepRG.Interference`, with `P` the thread
whose program steps are all in a step set `W` (for liberation, the pure writes of a lens focus,
`xw`).

Neither holds on all commands, for two reasons.

* *Attribution.* A `W`-step of a merge might be `P`'s or the other side's, so `P ∥ ·` does not
  preserve meets (`par_not_inf`): two commands that disagree only on who took a `W`-step have
  no traces in common, but `P ∥ ·` sends both to the same trace.
* *Junk.* A `Trace` carries states and flags beyond its length, which `Merge` ignores, so
  `P ∥ a` only sees `a` up to agreement on the first `len` steps (`Agree`).

So the adjunction is relative to the *remainders*: commands closed under agreement whose
program steps avoid `W` (`Rem`). On remainders the side that took a `W`-step is determined,
and `P ∥ ·` has a left adjoint, stripping `W`-steps from the program (`L`, `L_subset_iff`).
Cancellation holds for any thread that can idle (`cancel`).

## Main results

* `par_not_inf` : `P ∥ ·` does not preserve meets on all commands, for `W` nonempty.
* `L_rem`, `L_subset_iff` : `L` is left adjoint to `P ∥ ·` relative to remainders, which is
  the hypothesis `RGAlgebra.RelAdj`. Remainders are closed under unions (`rem_sUnion`).
* `cancel` : a thread `X` that can idle cancels against `P` on remainders:
  `X ∥ y ⊆ P ∥ z → y ⊆ z`.
* `piece_not_precise` : a single piece (one program step) does not cancel, so the precision
  hypothesis of `RGAlgebra.libE_pieces` fails here: a remainder run with no slot for the piece
  disappears from `piece a ∥ y`.
* `libE_eq` : but the resulting liberation `P ∥ L c` only forgets *who* took each `W`-step.
  It keeps every state of every run (`libE_states`), so it is not state-by-state liberation
  (`SepRG.Constrainer.libT`). In this model `∥` relabels steps and cannot move state.
-/

namespace SepRG.ParLiberation

open SepRG.Interference

variable {σ : Type}

/-! ### Agreement up to length -/

/-- Two traces agree: same length, and the same states and flags up to it. -/
def Agree (t u : Trace σ) : Prop :=
  t.len = u.len ∧ (∀ i ≤ t.len, t.st i = u.st i) ∧ ∀ i < t.len, (t.prog i ↔ u.prog i)

theorem Agree.refl (t : Trace σ) : Agree t t := ⟨rfl, fun _ _ => rfl, fun _ _ => Iff.rfl⟩

theorem Agree.symm {t u : Trace σ} (h : Agree t u) : Agree u t :=
  ⟨h.1.symm, fun i hi => (h.2.1 i (h.1 ▸ hi)).symm, fun i hi => (h.2.2 i (h.1 ▸ hi)).symm⟩

theorem Agree.trans {t u v : Trace σ} (h₁ : Agree t u) (h₂ : Agree u v) : Agree t v :=
  ⟨h₁.1.trans h₂.1, fun i hi => (h₁.2.1 i hi).trans (h₂.2.1 i (h₁.1 ▸ hi)),
    fun i hi => (h₁.2.2 i hi).trans (h₂.2.2 i (h₁.1 ▸ hi))⟩

theorem Agree.step {t u : Trace σ} (h : Agree t u) {i : ℕ} (hi : i < t.len) :
    t.step i = u.step i :=
  Prod.ext (h.2.1 i hi.le) (h.2.1 (i + 1) hi)

/-- A command is saturated if it is closed under agreement. -/
def Saturated (c : Set (Trace σ)) : Prop := ∀ t u, Agree t u → t ∈ c → u ∈ c

/-! ### The thread `P`, and remainders -/

variable (W : Set (σ × σ))

/-- The thread whose program steps are all in `W`. -/
def thread : Set (Trace σ) := {t | ∀ i < t.len, t.prog i → t.step i ∈ W}

/-- A trace avoids `W` if none of its program steps is in `W`. -/
def AvoidsT (t : Trace σ) : Prop := ∀ i < t.len, t.prog i → t.step i ∉ W

/-- A remainder: saturated, and never taking a `W`-step. -/
def Rem (c : Set (Trace σ)) : Prop := Saturated c ∧ ∀ t ∈ c, AvoidsT W t

/-- The `W`-steps of a trace, as program steps of `P`. -/
def take (t : Trace σ) : Trace σ := ⟨t.len, t.st, fun i => t.prog i ∧ t.step i ∈ W⟩

/-- A trace with its `W`-steps handed to the environment. -/
def strip (t : Trace σ) : Trace σ := ⟨t.len, t.st, fun i => t.prog i ∧ t.step i ∉ W⟩

/-- The left adjoint of `P ∥ ·`: strip the `W`-steps, up to agreement. -/
def L (c : Set (Trace σ)) : Set (Trace σ) := {u | ∃ t ∈ c, Agree (strip W t) u}

variable {W}

theorem take_mem (t : Trace σ) : take W t ∈ thread W := fun _ _ h => h.2

theorem strip_avoids (t : Trace σ) : AvoidsT W (strip W t) := fun _ _ h => h.2

/-- Every trace splits into its `W`-steps and the rest. -/
theorem merge_take_strip (t : Trace σ) : Merge (take W t) (strip W t) t where
  len₁ := rfl
  len₂ := rfl
  st₁ _ _ := rfl
  st₂ _ _ := rfl
  prog_iff i _ := by
    change t.prog i ↔ (t.prog i ∧ t.step i ∈ W) ∨ (t.prog i ∧ t.step i ∉ W)
    tauto
  disj _ _ h := h.2.2 h.1.2

/-- On remainders the split is unique: the side that avoids `W` is the stripped trace. -/
theorem agree_strip_of_merge {t₁ t₂ t : Trace σ} (h₁ : t₁ ∈ thread W) (h₂ : AvoidsT W t₂)
    (hm : Merge t₁ t₂ t) : Agree t₂ (strip W t) := by
  refine ⟨hm.len₂, fun i hi => hm.st₂ i (hm.len₂ ▸ hi), fun i hi => ?_⟩
  have hi' : i < t.len := hm.len₂ ▸ hi
  change t₂.prog i ↔ t.prog i ∧ t.step i ∉ W
  rw [← hm.step₂ hi', hm.prog_iff i hi']
  constructor
  · exact fun h => ⟨Or.inr h, h₂ i hi h⟩
  · rintro ⟨h | h, hW⟩
    · have := h₁ i (hm.len₁ ▸ hi') h
      rw [hm.step₁ hi', ← hm.step₂ hi'] at this
      exact absurd this hW
    · exact h

/-- A trace that avoids `W` agrees with its stripping. -/
theorem agree_strip_self {t : Trace σ} (h : AvoidsT W t) : Agree (strip W t) t :=
  ⟨rfl, fun _ _ => rfl, fun i hi => ⟨fun h' => h'.1, fun h' => ⟨h', h i hi h'⟩⟩⟩

/-! ### Attribution: no adjoint on all commands -/

/-- For `W` nonempty, `P ∥ ·` does not preserve meets: a `W`-step taken by the other side,
and the same step taken by `P`, give the same merge. -/
theorem par_not_inf (hW : W.Nonempty) :
    ¬ ∀ a b : Set (Trace σ), par (thread W) a ∩ par (thread W) b ⊆ par (thread W) (a ∩ b) := by
  obtain ⟨e, he⟩ := hW
  let st : ℕ → σ := fun i => if i = 0 then e.1 else e.2
  let t : Trace σ := ⟨1, st, fun _ => True⟩
  let t₀ : Trace σ := ⟨1, st, fun _ => False⟩
  have hstep : t.step 0 = e := rfl
  have hmA : Merge t₀ t t :=
    ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => by simp [t, t₀],
      fun _ _ h => h.1⟩
  have hmB : Merge t t₀ t :=
    ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => by simp [t, t₀],
      fun _ _ h => h.2⟩
  intro h
  obtain ⟨-, -, t₂, ⟨h₂, h₂'⟩, -⟩ :=
    h {t} {t₀} ⟨⟨t₀, fun _ _ h => h.elim, t, rfl, hmA⟩, ⟨t, fun i hi _ => by
      rw [show i = 0 by simpa [t] using hi, hstep]; exact he, t₀, rfl, hmB⟩⟩
  have h₀ : t = t₀ := (Set.mem_singleton_iff.mp h₂).symm.trans h₂'
  simpa [t, t₀] using congrArg (·.prog 0) h₀

/-! ### The relative adjunction -/

/-- `L c` is a remainder. -/
theorem L_rem (c : Set (Trace σ)) : Rem W (L W c) := by
  refine ⟨fun u v huv ⟨t, ht, htu⟩ => ⟨t, ht, htu.trans huv⟩, ?_⟩
  rintro u ⟨t, -, htu⟩ i hi hp
  have hi' : i < (strip W t).len := htu.1 ▸ hi
  rw [← htu.step hi']
  exact strip_avoids t i hi' ((htu.2.2 i hi').mpr hp)

/-- `L` is left adjoint to `P ∥ ·`, relative to remainders. -/
theorem L_subset_iff (c : Set (Trace σ)) {a : Set (Trace σ)} (ha : Rem W a) :
    L W c ⊆ a ↔ c ⊆ par (thread W) a := by
  constructor
  · intro h t ht
    exact ⟨take W t, take_mem t, strip W t, h ⟨t, ht, Agree.refl _⟩, merge_take_strip t⟩
  · rintro h u ⟨t, ht, htu⟩
    obtain ⟨t₁, h₁, t₂, h₂, hm⟩ := h ht
    exact ha.1 _ _ ((agree_strip_of_merge h₁ (ha.2 t₂ h₂) hm).trans htu) h₂

/-- Remainders are closed under unions, so liberation preserves joins. -/
theorem rem_sUnion {S : Set (Set (Trace σ))} (hS : ∀ a ∈ S, Rem W a) : Rem W (⋃₀ S) :=
  ⟨fun t u htu ⟨a, ha, ht⟩ => ⟨a, ha, (hS a ha).1 t u htu ht⟩,
    fun t ⟨a, ha, ht⟩ => (hS a ha).2 t ht⟩

/-! ### Cancellation -/

/-- A thread that can idle cancels against `P` on remainders. -/
theorem cancel {X y z : Set (Trace σ)} (hX : skip ⊆ X) (hy : ∀ t ∈ y, AvoidsT W t)
    (hz : Rem W z) (h : par X y ⊆ par (thread W) z) : y ⊆ z := by
  intro t ht
  let t₀ : Trace σ := ⟨t.len, t.st, fun _ => False⟩
  have hm : Merge t₀ t t :=
    ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => by simp [t₀],
      fun _ _ h => h.1⟩
  obtain ⟨t₁, h₁, t₂, h₂, hm'⟩ := h ⟨t₀, hX fun _ _ h => h, t, ht, hm⟩
  exact hz.1 _ _ ((agree_strip_of_merge h₁ (hz.2 t₂ h₂) hm').trans
    (agree_strip_self (hy t ht))) h₂

/-! ### What this liberation is -/

/-- `P ∥ L c` is `c` with authorship of `W`-steps forgotten. -/
theorem libE_eq (c : Set (Trace σ)) :
    par (thread W) (L W c) = {t | ∃ t' ∈ c, Agree (strip W t') (strip W t)} := by
  ext t
  constructor
  · rintro ⟨t₁, h₁, t₂, ⟨t', ht', ht'₂⟩, hm⟩
    exact ⟨t', ht', ht'₂.trans
      (agree_strip_of_merge h₁ ((L_rem c).2 t₂ ⟨t', ht', ht'₂⟩) hm)⟩
  · rintro ⟨t', ht', h⟩
    exact ⟨take W t, take_mem t, strip W t, ⟨t', ht', h⟩, merge_take_strip t⟩

/-- So it keeps every state of every run: it does not liberate state. -/
theorem libE_states {c : Set (Trace σ)} {t : Trace σ} (ht : t ∈ par (thread W) (L W c)) :
    ∃ t' ∈ c, t'.len = t.len ∧ ∀ i ≤ t.len, t'.st i = t.st i := by
  rw [libE_eq] at ht
  obtain ⟨t', ht', h⟩ := ht
  exact ⟨t', ht', h.1, fun i hi => h.2.1 i (h.1 ▸ hi)⟩

/-! ### Single pieces are not precise -/

/-- A piece: exactly one program step, in `a`, among any environment steps. -/
def piece (a : Set (σ × σ)) : Set (Trace σ) :=
  {t | ∃ i < t.len, t.prog i ∧ t.step i ∈ a ∧ ∀ j < t.len, t.prog j → j = i}

/-- A piece cannot cancel against `P`, even on remainders: a remainder run with no slot for
the piece (here, the empty run) is lost in `piece a ∥ y`, so `piece a ∥ y ⊆ P ∥ z` says
nothing about it. -/
theorem piece_not_precise (a : Set (σ × σ)) (s : σ) :
    ¬ ∀ y z : Set (Trace σ), Rem W y → Rem W z →
      par (piece a) y ⊆ par (thread W) z → y ⊆ z := by
  intro h
  let y : Set (Trace σ) := {t | t.len = 0 ∧ t.st 0 = s}
  have hy : Rem W y :=
    ⟨fun t u htu ⟨h0, hs⟩ => ⟨htu.1 ▸ h0, (htu.2.1 0 (by omega)).symm.trans hs⟩,
      fun t ⟨h0, _⟩ i hi => absurd hi (by omega)⟩
  have hz : Rem W (∅ : Set (Trace σ)) := ⟨fun _ _ _ h => h.elim, fun _ h => h.elim⟩
  have hpar : par (piece a) y ⊆ par (thread W) ∅ := by
    rintro t ⟨t₁, ⟨i, hi, -⟩, t₂, ⟨h0, -⟩, hm⟩
    rw [hm.len₁, ← hm.len₂, h0] at hi
    exact absurd hi (Nat.not_lt_zero i)
  exact h y ∅ hy hz hpar (show (⟨0, fun _ => s, fun _ => False⟩ : Trace σ) ∈ y from
    ⟨rfl, rfl⟩)

/-! ### Liberating a lens focus -/

variable {a : Type} (l : Optics.LawfulLens σ a)

/-- The pure writes of a focus: steps that change the focus and nothing else. Remainders for
these steps may still take joint steps that change the focus together with the rest. -/
def xw : Set (σ × σ) := {e | SepAlg.RelLens.havoc l e.1 e.2 ∧ e.1 ≠ e.2}

end SepRG.ParLiberation
