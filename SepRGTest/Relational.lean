import SepRG

/-!
# Examples: forward reasoning over relational resources

With relational resources, points-to is precise, so the forward specification of each
assignment simplifies by septraction cancellation: `(l ↦ v) -⊛ ((l ↦ v) ∗ F) ≤ F`.
-/

namespace SepRGTest.Relational

open SepAlg SepAlg.RelLens Optics PointedResource RGAlgebra SeqAlgebra SeqTests Steps SepRG
open SepAlg.LensRes (setTo)

variable (C : Type) [SeqAlgebra C] [SeqTests C (Set (ℕ × ℕ))] [Steps C (ℕ × ℕ)]

/-- `x := 1; y := 2`, forwards. Each step removes the old cell by septraction and adds the
new one, and precision cancels the removal. -/
theorem two_updates_fwd :
    STriple C ((xL ↦ᵣ 0) * (yL ↦ᵣ 0))
      (π (fnRel (setTo xL 1)) ⨾ π (fnRel (setTo yL 2))) ((xL ↦ᵣ 1) * (yL ↦ᵣ 2)) := by
  -- x := 1, from a state containing `x ↦ 0`
  have h₁ := ((rel_wpspec_set C xL 0 1).fwd (X := (xL ↦ᵣ 0) * (yL ↦ᵣ 0))
    (sep_mono_right le_top)).conseq le_rfl (sep_mono_right sept_sep_le)
  -- y := 2, from a state containing `y ↦ 0`
  have h₂ := ((rel_wpspec_set C yL 0 2).fwd (X := (yL ↦ᵣ 0) * (xL ↦ᵣ 1))
    (sep_mono_right le_top)).conseq le_rfl (sep_mono_right sept_sep_le)
  rw [sep_comm (yL ↦ᵣ 2)] at h₂
  exact h₁.seq (h₂.conseq (sep_comm _ _).le le_rfl)

end SepRGTest.Relational
