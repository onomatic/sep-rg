import SepRG.Forward
import SepAlg.RelResource

/-!
# The program logic over relational resources

Relational resources (`SepAlg.RelResource`) describe the range of their point, so assertions
over them embed into state predicates, and test-based triples apply unchanged. Assignment
through a lens has the specification `{l ↦ᵣ v} l := w {l ↦ᵣ w}`, in weakest-precondition form
(`rel_wpspec_set`).

Points-to is precise here, so forward reasoning also works: the forward specification
`WPSpec.fwd` combines with septraction cancellation `sept_sep_le` (see
`SepRGTest.Relational`).
-/

namespace SepRG

open SepAlg SepAlg.RelLens Optics PointedResource RGAlgebra SeqAlgebra SeqTests Steps
open SepAlg.LensRes (setTo)

variable (C : Type) {σ a : Type} [SeqAlgebra C] [SeqTests C (Set σ)] [Steps C σ]

/-- Setting through a lens, as an atomic step, specified with relational points-to. -/
theorem rel_wpspec_set (l : LawfulLens σ a) (v w : a) :
    WPSpec C (l ↦ᵣ v) (π (fnRel (setTo l w))) (l ↦ᵣ w) := by
  intro R
  refine htriple_fn fun s hs => ?_
  obtain ⟨x, hx, hsx⟩ := hs
  obtain ⟨m, g, hD, rfl, rfl, hg⟩ := (Assertion.mul_apply _ _ _).mp hx
  obtain ⟨u, y, rfl, hy⟩ := hsx
  -- the frame is compatible with the new cell too: the cell's basis has not changed
  have hD' : mapsTo l w ## g := hD
  have hR : R (partial_semigroup.mul (mapsTo l w) g) :=
    ConvolutionAlgebra.le_def.mp wand_elim _
      ((Assertion.mul_apply (l ↦ᵣ w) (l ↦ᵣ w -∗ R) _).mpr ⟨_, _, hD', rfl, rfl, hg⟩)
  refine ⟨_, hR, u, l.set u w, rfl, ?_⟩
  have := (ignores_point_of_D l hD).set w hy
  rwa [l.set_set] at this

end SepRG
