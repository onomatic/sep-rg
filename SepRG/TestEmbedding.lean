import SepAlg.LensLogic
import RGAlgebra.Model.Rel

/-!
# Separation logic assertions as tests

An assertion over resources `P : Assertion ρ` embeds as a state predicate `⟦P⟧`
(`SepAlg.Embedding`), and so as a test `τ ⟦P⟧` in any sequential algebra with tests on states.
This file checks how much of separation logic survives that embedding.

## What survives

* Choice: `τ ⟦⨆ P⟧ = ⨆ τ ⟦P⟧` (`assertTest_sSup`), and monotonicity (`assertTest_mono`).
* `emp`: `τ ⟦emp⟧ = nil` (`assertTest_one`).
* Separating conjunction becomes sequential composition of tests, i.e. conjunction of
  predicates, as an inequality: `τ ⟦P ∗ Q⟧ ≤ τ ⟦P⟧ ⨾ τ ⟦Q⟧` (`assertTest_sep_le`). For
  points-to assertions on independent lenses it is an equality (`assertTest_pt_sep`).
* The internal triples of `SepAlg.Logic` are sound for test-based Hoare triples
  (`htriple_of_triple`).

## What does not

* Separating conjunction and the wand are not operations on state predicates: two assertions
  with the same states can behave differently under `∗` (ownership is not visible in states).
  Wands into tests exist only with a resource-level left argument, as right adjoints of
  `R ↦ ⟦P ∗ R⟧`.
* The frame rule fails: with preconditions as tests, a program may write into the frame
  (`frame_rule_fails`). It is recovered by making frames explicit (`SepRG.FramedHoare`).
-/

namespace SepRG

open SepAlg SepAlg.LensRes Optics PointedResource RGAlgebra SeqAlgebra SeqTests

/-! ### Generic embedding -/

section Generic

variable {ρ α C : Type} [partial_semigroup ρ] [partial_monoid ρ] [StateResource ρ α]
  [SeqAlgebra C] [SeqTests C (Set α)]

variable (C) in
/-- The test for an assertion: its embedding as a state predicate. -/
def assertTest (P : Assertion ρ) : C := τ (embed P : Set α)

@[gcongr] theorem assertTest_mono {P Q : Assertion ρ} (h : P ≤ Q) :
    assertTest C P ≤ assertTest C Q :=
  test_mono (embed_mono h)

theorem assertTest_sSup (S : Set (Assertion ρ)) :
    assertTest C (sSup S) = ⨆ P ∈ S, assertTest C P := by
  rw [assertTest, embed_sSup, ← Set.sUnion_image, ← Set.sSup_eq_sUnion, test_sSup, iSup_image]
  rfl

theorem assertTest_one [Nonempty ρ] : assertTest C (1 : Assertion ρ) = nil := by
  rw [assertTest, embed_one, ← Set.top_eq_univ, test_top]

/-- Separating conjunction is below conjunction of tests. -/
theorem assertTest_sep_le (P Q : Assertion ρ) :
    assertTest C (P * Q) ≤ assertTest C P ⨾ assertTest C Q := by
  rw [assertTest, assertTest, assertTest, test_seq]
  exact test_mono (embed_mul_subset P Q)

end Generic

/-! ### Points-to assertions -/

section PointsTo

variable {σ a b : Type}

/-- For independent lenses, separating conjunction of points-to assertions embeds exactly as
conjunction. -/
theorem embed_pt_sep {l : LawfulLens σ a} {m : LawfulLens σ b} (h : Independent l m)
    (v : a) (w : b) :
    (embed ((l ↦ₐ v) * (m ↦ₐ w)) : Set σ) = {s | l.get s = v ∧ m.get s = w} := by
  apply Set.Subset.antisymm
  · intro s hs
    have := embed_mul_subset _ _ hs
    rw [embed_pt, embed_pt] at this
    exact this
  · rintro s ⟨hv, hw⟩
    refine ⟨_, pt_sep_satisfiable h v w, s, ?_⟩
    change l.set (m.set s w) v = s
    rw [← hw, m.set_get, ← hv, l.set_get]

theorem assertTest_pt_sep {C : Type} [SeqAlgebra C] [SeqTests C (Set σ)]
    {l : LawfulLens σ a} {m : LawfulLens σ b} (h : Independent l m) (v : a) (w : b) :
    assertTest C ((l ↦ₐ v) * (m ↦ₐ w)) = assertTest C (l ↦ₐ v) ⨾ assertTest C (m ↦ₐ w) := by
  rw [assertTest, assertTest, assertTest, test_seq, embed_pt_sep h, embed_pt, embed_pt]
  rfl

end PointsTo

/-! ### Relating the two notions of triple -/

/-- The internal triples of `SepAlg.Logic` are sound for test-based triples of functions. -/
theorem htriple_of_triple {α : Type} {P Q : Assertion (closedResource α)} {c : α → α}
    (h : SepAlg.Triple P c Q) :
    HTriple (embed P : Set α) (RelCmd.graph c) (embed Q : Set α) :=
  RelCmd.htriple_graph_iff.mpr fun _ hs => h.sound hs

/-! ### The frame rule fails for test-based triples -/

section Counterexample

/-- The lens onto the first field. -/
def xL : LawfulLens (ℕ × ℕ) ℕ where
  get := Prod.fst
  set p v := (v, p.2)
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

/-- The lens onto the second field. -/
def yL : LawfulLens (ℕ × ℕ) ℕ where
  get := Prod.snd
  set p w := (p.1, w)
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

theorem xL_yL_independent : Independent xL yL := fun _ _ _ => rfl

/-- `y := 1` preserves `x ↦ 0`. -/
theorem triple_x : HTriple (embed (xL ↦ₐ 0) : Set (ℕ × ℕ)) (RelCmd.graph (setTo yL 1))
    (embed (xL ↦ₐ 0)) := by
  rw [RelCmd.htriple_graph_iff, embed_pt]
  exact fun _ hs => hs

/-- But it does not preserve the frame `y ↦ 0`: the program writes into it. -/
theorem frame_rule_fails :
    ¬ HTriple (embed ((xL ↦ₐ 0) * (yL ↦ₐ 0)) : Set (ℕ × ℕ)) (RelCmd.graph (setTo yL 1))
      (embed ((xL ↦ₐ 0) * (yL ↦ₐ 0))) := by
  rw [RelCmd.htriple_graph_iff, embed_pt_sep xL_yL_independent]
  intro h
  have := h (0, 0) ⟨rfl, rfl⟩
  exact absurd this.2 (by decide)

end Counterexample

end SepRG
