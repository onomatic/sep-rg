import SepRGTest.Examples

/-!
# Examples: verifying programs in the algebra

The programs of `SepRGTest.Examples`, verified by compiling them into the command algebra and
rewriting with the specifications of their commands, as inequalities (`SepRG.Algebraic`).

* `prog3_spec` : three assignments; the postcondition test is moved to the front one step at a
  time.
* `reads_spec` : reads, whose values are determined by the final entailment.
* `compute_spec'` : arithmetic and a decided conditional.
* `maxXY_spec'` : a conditional on symbolic values; the facts about `max` are left as goals.
* `incr_then_double` : a command given by the user, with its own specification.
-/

namespace SepRGTest.Algebraic

open SepAlg SepAlg.LensRes Optics PointedResource RGAlgebra SeqAlgebra SeqTests Steps SepRG
open SepRGTest.Examples

section Pairs

variable (C : Type) [SeqAlgebra C] [SeqTests C (Set (ℕ × ℕ))] [Steps C (ℕ × ℕ)]

/-- Three assignments. After compiling, the goal is

    τ⟦x ↦ 0 ∗ y ↦ 0⟧ ⨾ (π₁ ⨾ (π₂ ⨾ π₃)) ≤ π₁ ⨾ (π₂ ⨾ (π₃ ⨾ τ⟦x ↦ 3 ∗ y ↦ 2⟧))

and rewriting with `set_push` three times turns its right side into `τ⟦W⟧ ⨾ (π₁ ⨾ (π₂ ⨾ π₃))`,
with `W` the nested weakest-precondition form. -/
theorem prog3_spec : STriple C ((xL ↦ₐ 0) * (yL ↦ₐ 0))
    (Prog.run (do xL ::= 1; yL ::= 2; xL ::= 3 : Prog C Unit)) ((xL ↦ₐ 3) * (yL ↦ₐ 2)) := by
  alg_wp

/-- Reads: each read leaves its value as a metavariable, fixed by cancellation in the final
entailment. -/
theorem reads_spec : STriple C ((xL ↦ₐ 1) * (yL ↦ₐ 5))
    (Prog.run (do xL ::= (← #yL) + 1; yL ::= (← #xL) * 2 : Prog C Unit))
    ((xL ↦ₐ 6) * (yL ↦ₐ 12)) := by
  alg_wp

end Pairs

section Regs

variable (C : Type) [SeqAlgebra C] [SeqTests C (Set Regs)] [Steps C Regs]

/-- Arithmetic and a conditional: the test before the conditional is a conditional assertion,
decided once the value read is known. -/
theorem compute_spec' : STriple C ((X ↦ₐ 2) * (Y ↦ₐ 3) * (Z ↦ₐ 1)) (Prog.run (compute C))
    ((X ↦ₐ 4) * (Y ↦ₐ 8) * (Z ↦ₐ 7)) := by
  unfold compute
  alg_wp

/-- With symbolic values the condition is split, and what is left is the fact about `max` in
each branch. -/
theorem maxXY_spec' (a b c : ℕ) : STriple C ((X ↦ₐ a) * (Y ↦ₐ b) * (Z ↦ₐ c))
    (Prog.run (maxXY C)) ((X ↦ₐ a) * (Y ↦ₐ b) * (Z ↦ₐ max a b)) := by
  unfold maxXY
  alg_wp
  next h => rw [max_eq_right h.le]
  next h => rw [max_eq_left (not_lt.mp h)]

/-- An atomic increment of `x`: a command of the algebra, not of the language. -/
def incr : C := π (fnRel (X.over (· + 1)))

/-- Its specification, from the internal triple for updating through a lens. -/
theorem incr_spec (v : ℕ) : WPSpec C (X ↦ₐ v) (incr C) (X ↦ₐ (v + 1)) :=
  wpspec_step C (triple_over X _ v)

/-- Using the specification of a command given by the user. -/
theorem incr_then_double : STriple C ((X ↦ₐ 2) * (Y ↦ₐ 3) * (Z ↦ₐ 1))
    (Prog.run (do Prog.cmd (incr C); Y ::= (← #X) * 2 : Prog C Unit))
    ((X ↦ₐ 3) * (Y ↦ₐ 6) * (Z ↦ₐ 1)) := by
  alg_wp [incr_spec C _]

end Regs

end SepRGTest.Algebraic
