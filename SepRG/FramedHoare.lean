import SepRG.TestEmbedding

/-!
# Hoare logic with explicit frames

Test-based Hoare triples `τ p ⨾ c ≤ c ⨾ τ q` have no frame rule: a program may write into
anything the precondition does not mention (`SepRG.frame_rule_fails`). We make frames explicit
by asking the triple to hold for every frame:

    {P} c {Q}  :⟺  ∀ R, τ ⟦P ∗ R⟧ ⨾ c ≤ c ⨾ τ ⟦Q ∗ R⟧

(`FTriple`). This is an ordinary statement in the rely-guarantee algebra, about ordinary
test-based triples; the frames are part of what is proved, rather than built into the
semantics.

## Main results

* The frame rule (`FTriple.frame`, `FTriple.frame_left`), consequence, sequencing, choice of
  preconditions, and the plain triple as the empty frame (`FTriple.htriple`).
* The total-function model of `SepAlg.Logic` embeds: every internal triple gives a framed
  test-based triple for the graph of the function (`ftriple_of_triple`). In particular the
  points-to rules hold.
* The two-field program of `SepAlgTest.TwoFields`, verified in the relational model with
  explicit frames (`prog_ftriple`, `prog_correct`).
-/

namespace SepRG

open SepAlg SepAlg.LensRes Optics PointedResource RGAlgebra SeqAlgebra SeqTests

section Generic

-- All rules share one set of hypotheses, for uniform use downstream.
set_option linter.unusedSectionVars false

variable {ρ α C : Type} [partial_semigroup ρ] [partial_monoid ρ]
  [commutative_partial_semigroup ρ] [PointedResource ρ α] [SeqAlgebra C] [SeqTests C (Set α)]

variable (C) in
/-- The framed triple: the test-based triple holds for every frame. -/
def FTriple (P : Assertion ρ) (c : C) (Q : Assertion ρ) : Prop :=
  ∀ R : Assertion ρ, HTriple (embed (P * R) : Set α) c (embed (Q * R))

namespace FTriple

variable {P P' Q Q' R F : Assertion ρ} {c d : C}

/-- The frame rule. -/
theorem frame (h : FTriple C P c Q) : FTriple C (P * F) c (Q * F) := fun R => by
  rw [sep_assoc, sep_assoc]
  exact h (F * R)

/-- The frame rule, framing on the left. -/
theorem frame_left (h : FTriple C P c Q) : FTriple C (F * P) c (F * Q) := by
  rw [sep_comm F P, sep_comm F Q]
  exact h.frame

/-- The rule of consequence. -/
theorem conseq (hP : P' ≤ P) (hQ : Q ≤ Q') (h : FTriple C P c Q) : FTriple C P' c Q' :=
  fun R => (h R).conseq (embed_mono (sep_mono_left hP)) (embed_mono (sep_mono_left hQ))

/-- Sequencing. -/
theorem seq (h₁ : FTriple C P c Q) (h₂ : FTriple C Q d R) : FTriple C P (c ⨾ d) R :=
  fun F => (h₁ F).seq (h₂ F)

/-- Choice of preconditions. -/
theorem exists_pre {ι : Sort*} {P : ι → Assertion ρ} (h : ∀ i, FTriple C (P i) c Q) :
    FTriple C (⨆ i, P i) c Q := fun R => by
  rw [exists_sep, embed_gc.l_iSup]
  exact HTriple.pre_iSup fun i => h i R

/-- With the empty frame, a framed triple is a plain test-based triple. -/
theorem htriple (h : FTriple C P c Q) : HTriple (embed P : Set α) c (embed Q) := by
  have := h 1
  rwa [mul_one, mul_one] at this

end FTriple

end Generic

/-! ### Embedding the total-function model -/

/-- The internal triples of `SepAlg.Logic` give framed test-based triples for the graph of the
function. -/
theorem ftriple_of_triple {α : Type} {P Q : Assertion (closedResource α)} {c : α → α}
    (h : SepAlg.Triple P c Q) : FTriple (RelCmd α) P (RelCmd.graph c) Q :=
  fun _ => htriple_of_triple h.frame

/-- Setting through a lens, as a framed triple. -/
theorem ftriple_set {σ a : Type} (l : LawfulLens σ a) (v w : a) :
    FTriple (RelCmd σ) (l ↦ₐ v) (RelCmd.graph (setTo l w)) (l ↦ₐ w) :=
  ftriple_of_triple (triple_set l v w)

/-! ### Example: two field updates with explicit frames -/

section Example

/-- The program `x := 1; y := 2`. -/
def prog : ℕ × ℕ → ℕ × ℕ := setTo yL 2 ∘ setTo xL 1

/-- The program's specification, derived with explicit frames. -/
theorem prog_ftriple :
    FTriple (RelCmd (ℕ × ℕ)) ((xL ↦ₐ 0) * (yL ↦ₐ 0)) (RelCmd.graph prog)
      ((xL ↦ₐ 1) * (yL ↦ₐ 2)) := by
  rw [prog, RelCmd.graph_comp]
  exact ((ftriple_set xL 0 1).frame (F := yL ↦ₐ 0)).seq
    ((ftriple_set yL 0 2).frame_left (F := xL ↦ₐ 1))

/-- On states: from `x = 0, y = 0`, the program ends with `x = 1, y = 2`. -/
theorem prog_correct (s : ℕ × ℕ) (hs : s.1 = 0 ∧ s.2 = 0) : prog s = (1, 2) := by
  have h := RelCmd.htriple_graph_iff.mp prog_ftriple.htriple s
    (by rw [embed_pt_sep xL_yL_independent]; exact hs)
  rw [embed_pt_sep xL_yL_independent] at h
  exact Prod.ext h.1 h.2

end Example

end SepRG
