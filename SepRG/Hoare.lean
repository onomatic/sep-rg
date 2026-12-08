import SepRG.TestEmbedding
import SepAlg.Tactic

/-!
# Separation logic as an assertion language for Hoare logic

The embedding of separation logic into ordinary, test-based Hoare logic:

    {P} c {Q}  :⟺  τ ⟦P⟧ ⨾ c ≤ c ⨾ τ ⟦Q⟧

(`STriple`). Nothing about frames is built in: a program may write anything its precondition
does not pin down.

Specifications of commands are given in *weakest-precondition form* (`WPSpec`):

    ∀ R,  {P ∗ (Q -∗ R)} c {R}

The postcondition is arbitrary, and whatever the program does not touch is carried through the
wand. A command has such a specification only if it really leaves everything outside `P`
alone, so not every triple has one; but every such specification gives the plain triple
(`WPSpec.triple`), and is closed under framing (`WPSpec.frame`).

Primitive commands are atomic steps (`RGAlgebra.Steps`), whose specifications follow from the
step axioms alone (`wpspec_step`). Verification is then purely algebraic, in any algebra with
steps: instantiate the wand forms of the components, compose them (`WPSpec.seq`), and close the
remaining entailment between assertions with `sep_solve`. See `SepRGTest.Examples` for
examples.
-/

namespace SepRG

open SepAlg SepAlg.LensRes Optics PointedResource RGAlgebra SeqAlgebra SeqTests

section Generic

-- All rules share one set of hypotheses, for uniform use downstream.
set_option linter.unusedSectionVars false

variable {ρ α C : Type} [partial_semigroup ρ] [partial_monoid ρ]
  [commutative_partial_semigroup ρ] [StateResource ρ α] [SeqAlgebra C] [SeqTests C (Set α)]

variable (C) in
/-- The Hoare triple with separation logic assertions: the test-based triple of their state
embeddings. -/
def STriple (P : Assertion ρ) (c : C) (Q : Assertion ρ) : Prop :=
  HTriple (embed P : Set α) c (embed Q)

namespace STriple

variable {P P' Q Q' R : Assertion ρ} {c d : C}

/-- The rule of consequence, with entailments between assertions. -/
theorem conseq (hP : P' ≤ P) (hQ : Q ≤ Q') (h : STriple C P c Q) : STriple C P' c Q' :=
  HTriple.conseq (embed_mono hP) (embed_mono hQ) h

/-- Sequencing. -/
theorem seq (h₁ : STriple C P c Q) (h₂ : STriple C Q d R) : STriple C P (c ⨾ d) R :=
  HTriple.seq h₁ h₂

/-- Choice of preconditions. -/
theorem exists_pre {ι : Sort*} {P : ι → Assertion ρ} (h : ∀ i, STriple C (P i) c Q) :
    STriple C (⨆ i, P i) c Q := by
  unfold STriple
  rw [embed_gc.l_iSup]
  exact HTriple.pre_iSup h

end STriple

variable (C) in
/-- A specification in weakest-precondition form: for every postcondition `R`, the program
establishes `R` from `P ∗ (Q -∗ R)`. -/
def WPSpec (P : Assertion ρ) (c : C) (Q : Assertion ρ) : Prop :=
  ∀ R, STriple C (P * (Q -∗ R)) c R

namespace WPSpec

variable {P P' Q Q' R S F : Assertion ρ} {c d : C}

/-- A specification in weakest-precondition form gives the plain triple. -/
theorem triple (h : WPSpec C P c Q) : STriple C P c Q :=
  (h Q).conseq ((sep_emp P).ge.trans (sep_mono_right (emp_le_wand_self Q))) le_rfl

/-- Using a specification in any context: prove an entailment. -/
theorem apply (h : WPSpec C P c Q) (hS : S ≤ P * (Q -∗ R)) : STriple C S c R :=
  (h R).conseq hS le_rfl

/-- Composing two specifications: the wand forms nest. -/
theorem seq (h₁ : WPSpec C P c Q) (h₂ : WPSpec C P' d Q') (R : Assertion ρ) :
    STriple C (P * (Q -∗ P' * (Q' -∗ R))) (c ⨾ d) R :=
  (h₁ _).seq (h₂ R)

/-- Specifications in weakest-precondition form are closed under framing. -/
theorem frame (h : WPSpec C P c Q) : WPSpec C (P * F) c (Q * F) := fun R =>
  h.apply (by
    rw [sep_assoc]
    refine sep_mono_right (wand_intro ?_)
    calc Q * (F * (Q * F -∗ R)) = Q * F * (Q * F -∗ R) := (sep_assoc _ _ _).symm
      _ ≤ R := wand_elim)

end WPSpec

end Generic

/-! ### Specifications of atomic steps -/

section Steps

variable (C : Type) {α : Type} [SeqAlgebra C] [SeqTests C (Set α)] [Steps C α]

/-- In any algebra with atomic steps, an internal triple for a function gives a specification
in weakest-precondition form for its atomic step. -/
theorem wpspec_step {P Q : Assertion (closedResource α)} {f : α → α}
    (h : SepAlg.Triple P f Q) : WPSpec C P (π (fnRel f)) Q :=
  fun R => htriple_fn fun _ hs => (h.wand R).sound hs

/-- Setting through a lens, as an atomic step. -/
theorem wpspec_set {a : Type} (l : LawfulLens α a) (v w : a) :
    WPSpec C (l ↦ₐ v) (π (fnRel (setTo l w))) (l ↦ₐ w) :=
  wpspec_step C (triple_set l v w)

end Steps

end SepRG
