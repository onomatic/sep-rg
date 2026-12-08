import SepRG

/-!
# Examples: separation logic for rely-guarantee algebra programs

All proofs are algebraic, in any sequential algebra with tests and atomic steps: the
specifications of the components are composed in weakest-precondition form, and the remaining
entailment between assertions is closed with `sep_solve`.

* `prog_spec` : `x := 1; y := 2` as two atomic steps, with `prog_correct` instantiating the
  proof in the relational model.
* `swap_spec` : swapping two fields, written in `do`-notation.
* `addXY_spec` : `x := x + y`, evaluating both sides before writing.
* `compute_spec` : arithmetic and a conditional on three variables, by symbolic execution.
* `maxXY_spec` : a conditional on symbolic values, verifying both branches.
-/

namespace SepRGTest.Examples

open SepAlg SepAlg.LensRes Optics PointedResource RGAlgebra SeqAlgebra SeqTests Steps SepRG

/-! ### Two field updates, as atomic steps -/

section TwoUpdates

variable (C : Type) [SeqAlgebra C] [SeqTests C (Set (ℕ × ℕ))] [Steps C (ℕ × ℕ)]

/-- The program `x := 1; y := 2`, as two atomic steps in any algebra with steps. -/
def prog : C := π (fnRel (setTo xL 1)) ⨾ π (fnRel (setTo yL 2))

/-- The specification, in any algebra with steps: compose the weakest-precondition forms of the
two steps, then solve the remaining entailment

    x ↦ 0 ∗ y ↦ 0  ⊢  x ↦ 0 ∗ (x ↦ 1 -∗ y ↦ 0 ∗ (y ↦ 2 -∗ x ↦ 1 ∗ y ↦ 2))

by cancellation and wand introduction. -/
theorem prog_spec :
    STriple C ((xL ↦ₐ 0) * (yL ↦ₐ 0)) (prog C) ((xL ↦ₐ 1) * (yL ↦ₐ 2)) := by
  refine ((wpspec_set C xL 0 1).seq (wpspec_set C yL 0 2) _).conseq ?_ le_rfl
  sep_solve

/-- Instantiating the algebraic proof in the relational model: every run from `(0, 0)` ends in
`(1, 2)`. -/
theorem prog_correct (t : ℕ × ℕ) (ht : ((0, 0), t) ∈ prog (RelCmd (ℕ × ℕ))) : t = (1, 2) := by
  have h := RelCmd.htriple_iff_mem.mp (prog_spec (RelCmd (ℕ × ℕ))) _ _ ht
    (by rw [embed_pt_sep xL_yL_independent]; exact ⟨rfl, rfl⟩)
  rw [embed_pt_sep xL_yL_independent] at h
  exact Prod.ext h.1 h.2

end TwoUpdates

/-! ### Programs in the imperative language -/

section Programs

variable (C : Type) [SeqAlgebra C] [SeqTests C (Set (ℕ × ℕ))] [Steps C (ℕ × ℕ)]

/-- Swap the two fields of the record. -/
def swap : Prog C Unit := do
  let a ← #xL
  let b ← #yL
  xL ::= b
  yL ::= a

/-- The specification: chain the weakest-precondition forms of the four operations, then
solve the remaining entailment with `sep_solve`. -/
theorem swap_spec :
    CTriple ((xL ↦ₐ 1) * (yL ↦ₐ 2)) (swap C) fun _ => (xL ↦ₐ 2) * (yL ↦ₐ 1) := by
  refine CTriple.conseq ?_ (fun _ => le_rfl)
    ((read_wp xL 1 _).bind fun a =>
      (read_wp yL 2 _).bind fun b =>
        (assign_wp xL 1 b _).bind fun _ =>
          assign_wp yL 2 a _)
  sep_solve

/-- As an ordinary triple for the command the program denotes. -/
theorem swap_triple :
    STriple C ((xL ↦ₐ 1) * (yL ↦ₐ 2)) (Prog.run (swap C)) ((xL ↦ₐ 2) * (yL ↦ₐ 1)) :=
  (swap_spec C).run

/-- `x := x + y`: the reads are hoisted before the write. -/
def addXY : Prog C Unit := do
  xL ::= (← #xL) + (← #yL)

/-- By symbolic execution: two reads, then the assignment. -/
theorem addXY_spec (a b : ℕ) :
    CTriple ((xL ↦ₐ a) * (yL ↦ₐ b)) (addXY C) fun _ => (xL ↦ₐ (a + b)) * (yL ↦ₐ b) := by
  unfold addXY
  sep_exec

end Programs

/-! ### Symbolic execution -/

section Outline

/-- Three variables. -/
structure Regs where
  x : ℕ
  y : ℕ
  z : ℕ

/-- The variable `x`. -/
def X : LawfulLens Regs ℕ where
  get := Regs.x
  set s v := { s with x := v }
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

/-- The variable `y`. -/
def Y : LawfulLens Regs ℕ where
  get := Regs.y
  set s v := { s with y := v }
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

/-- The variable `z`. -/
def Z : LawfulLens Regs ℕ where
  get := Regs.z
  set s v := { s with z := v }
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

open SepRG.Tactic

variable (C : Type) [SeqAlgebra C] [SeqTests C (Set Regs)] [Steps C Regs]

/-- Arithmetic and a conditional. -/
def compute : Prog C Unit := do
  Z ::= (← #X) * (← #Y) + (← #Z)
  if (← #Z) < 10 then
    X ::= (← #Z) - (← #Y)
  else
    X ::= 0
  Y ::= (← #X) + (← #X)

/-- Symbolic execution: no intermediate assertions are needed. The arithmetic is checked by
unification, and the `else` branch is discarded since `¬ 7 < 10` is decidably false. -/
theorem compute_spec :
    CTriple ((X ↦ₐ 2) * (Y ↦ₐ 3) * (Z ↦ₐ 1)) (compute C)
      fun _ => (X ↦ₐ 4) * (Y ↦ₐ 8) * (Z ↦ₐ 7) := by
  unfold compute
  sep_exec

/-- The maximum of `x` and `y`, stored in `z`. -/
def maxXY : Prog C Unit := do
  if (← #X) < (← #Y) then Z ::= (← #Y) else Z ::= (← #X)

/-- With symbolic values both branches are executed, and each leaves an entailment that
needs a fact about `max`, with the outcome of the condition in context. -/
theorem maxXY_spec (a b c : ℕ) :
    CTriple ((X ↦ₐ a) * (Y ↦ₐ b) * (Z ↦ₐ c)) (maxXY C)
      fun _ => (X ↦ₐ a) * (Y ↦ₐ b) * (Z ↦ₐ max a b) := by
  unfold maxXY
  sep_exec
  next h => rw [max_eq_right h.le]; sep_solve
  next h => rw [max_eq_left (not_lt.mp h)]; sep_solve

end Outline

end SepRGTest.Examples
