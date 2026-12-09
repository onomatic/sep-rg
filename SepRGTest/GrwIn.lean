import SepRG

/-!
# Rewriting at a pattern, in separation logic

`grw_in` (`RGAlgebra.GrwIn`) on assertions, with the monotonicity of separating conjunction and
of the wand registered for `gcongr` (`SepAlg.sep_mono`, `SepAlg.bres_iso`, `SepAlg.bres_anti`).
Left of a wand the position is antitone, so the inequality a replacement asks for is reversed.
-/

namespace GrwInSepTest

open SepAlg

variable {ρ : Type} [partial_semigroup ρ] [partial_monoid ρ] [commutative_partial_semigroup ρ]
  (P Q R S : Assertion ρ)

/-- A conjunct, chosen by a pattern, weakened. -/
example (h : P ≤ Q) (k : R * Q ≤ S) : R * P ≤ S := by
  grw_in (R * _) => R * Q
  · exact k
  · exact sep_mono_right h

/-- The whole wand replaced: the inequality asked for is between wands. -/
example (h : P ≤ Q) (k : R ≤ (Q -∗ S)) : R ≤ (P -∗ S) := by
  grw_in (P -∗ _) => Q -∗ S
  · exact k
  · exact bres_anti h

/-- Left of a wand, inside a conjunction: replacing `P` by `Q` asks for `P ≤ Q`. -/
example (h : P ≤ Q) (k : R ≤ (Q -∗ S) * R) : R ≤ (P -∗ S) * R := by
  grw_in P => Q
  · exact k
  · exact h

/-- A theorem at a chosen place: the wand's elimination, inside a conjunction. -/
example (k : S * R ≤ Q) : (P * (P -∗ S)) * R ≤ Q := by
  grw_in (P * _) with wand_elim
  exact k

/-- A named factor, chosen by its name. -/
example (h : B ≤ S) (k : R * S ≤ Q) : R * B ≤ Q := by
  sep_name x y
  grw_in (y ∷ _) => S
  · exact k
  · exact h

end GrwInSepTest
