import SepRG.Lang
import SepAlg.Septraction

/-!
# Forward reasoning with septraction

Following Bannister, Höfner and Klein, *Backwards and Forwards with Separation Logic*
(ITP 2018): a specification `{P} c {Q}` in weakest-precondition form also gives a forward
specification

    {X} c {Q ∗ (P -⊛ X)}

whose postcondition is computed from the precondition: remove `P` from `X` (septraction) and
add `Q`. No frame is computed; it stays symbolic as `P -⊛ X`.

One difference from the paper: there, executing a command without its resource fails, which
partial correctness absorbs, so the forward specification holds for every `X`. Our triples are
tests on total states and nothing fails, so `X` must contain `P`: the rule has the side
condition `X ≤ P ∗ ⊤` (`WPSpec.fwd`). It is an entailment with nothing to infer, since `⊤`
absorbs the rest.

## Main results

* `WPSpec.fwd` : the forward specification, for a precondition containing `P`.
* `assign_fwd`, `read_fwd` : assignment and reading, forwards.
-/

namespace SepRG

open SepAlg SepAlg.LensRes Optics PointedResource RGAlgebra SeqAlgebra SeqTests Steps

section Generic

-- All rules share one set of hypotheses, for uniform use downstream.
set_option linter.unusedSectionVars false

variable {ρ α C : Type} [partial_semigroup ρ] [partial_monoid ρ]
  [commutative_partial_semigroup ρ] [StateResource ρ α] [SeqAlgebra C] [SeqTests C (Set α)]
  {P Q X : Assertion ρ} {c : C}

/-- The forward specification: from any `X` containing `P`, the command establishes `Q`
together with what is left of `X` without `P`. -/
theorem WPSpec.fwd (h : WPSpec C P c Q) (hX : X ≤ P * ⊤) : STriple C X c (Q * (P -⊛ X)) :=
  h.apply ((le_sep_sept hX).trans (sep_mono_right (le_wand_sep Q _)))

end Generic

section Ops

-- All rules share one set of hypotheses, for uniform use downstream.
set_option linter.unusedSectionVars false

variable {α C a β : Type} [SeqAlgebra C] [SeqTests C (Set α)] [Steps C α]
  {X : Assertion (closedResource α)}

/-- Assignment, forwards: from `X` containing `l ↦ v`, the cell now holds `w`. -/
theorem assign_fwd (l : LawfulLens α a) (v w : a) (hX : X ≤ (l ↦ₐ v) * ⊤) :
    CTriple X (l ::= w : Prog C Unit) fun _ => (l ↦ₐ w) * ((l ↦ₐ v) -⊛ X) :=
  fun _ _ hk => ((wpspec_set C l v w).fwd hX).seq (hk ())

/-- Reading, forwards: from `X` containing `l ↦ v`, the rest of the program continues from `X`
with the value `v`. -/
theorem read_fwd (l : LawfulLens α a) (v : a) {f : a → Prog C β}
    {Q : β → Assertion (closedResource α)} (hX : X ≤ (l ↦ₐ v) * ⊤)
    (h : CTriple X (f v) Q) : CTriple X (#l >>= f) Q := by
  intro S k hk
  unfold STriple
  change HTriple _ (Prog.read l.get fun b => f b k) _
  unfold Prog.read
  rw [iSup]
  refine HTriple.choice ?_
  rintro _ ⟨b, rfl⟩
  refine HTriple.seq (HTriple.test _ _) ?_
  by_cases hb : b = v
  · subst hb
    exact HTriple.conseq inf_le_left le_rfl (h S k hk)
  · -- the precondition fixes the value read to be `v`
    have hbot : embed X ⊓ {s | l.get s = b} ≤ (⊥ : Set α) := by
      rintro s ⟨hs, hsb⟩
      have := embed_mul_subset _ _ (embed_mono hX hs)
      rw [embed_pt] at this
      exact hb ((hsb : l.get s = b).symm.trans this.1)
    refine HTriple.conseq hbot le_rfl ?_
    unfold HTriple
    rw [test_bot, magic_seq]
    exact bot_le

end Ops

end SepRG
