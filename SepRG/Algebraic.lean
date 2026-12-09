import SepRG.Lang
import Mathlib.Tactic.GRewrite

/-!
# Verifying programs in the algebra

An alternative to reasoning with continuation triples: compile the program into the command
algebra, turn the specifications of its parts into inequalities there, and prove the triple by
rewriting.

1. **Compile.** `Prog.run m` unfolds (`simp`) into a term of the algebra: assignments become
   atomic steps `π (fnRel (setTo l w))`, reads become `Prog.read l.get k`, a choice over the
   value read, with the rest of the program as the continuation `k`, and conditionals stay
   `if`. Composition is normalised to the right.
2. **Specifications are inequalities.** A specification in weakest-precondition form is, for
   each postcondition `R`, the inequality

       τ⟦P ∗ (Q -∗ R)⟧ ⨾ c ≤ c ⨾ τ⟦R⟧

   (`WPSpec.push`): a test after `c` can be traded for a test before it.
3. **Prove by rewriting.** The goal `τ⟦P⟧ ⨾ c ≤ c ⨾ τ⟦Q⟧` is proved by rewriting its right
   side with these inequalities (`grw`), moving the postcondition test to the front, one
   command at a time. What remains is `τ⟦P⟧ ⨾ c ≤ τ⟦W⟧ ⨾ c`, and so the entailment `P ⊢ W`,
   which `sep_solve` closes.

Reads and conditionals contain the rest of the program, so their rules are conditional
inequalities (`read_push`, `ite_push`): the test is first moved through the continuation,
which is a side goal of the same form. The value read is left as a metavariable, determined
by the final entailment.

No frame is ever computed: the wands in `P ∗ (Q -∗ R)` carry the rest of the state.

The tactic `alg_wp [h₁, …]` carries this out, using the specifications `hᵢ` of any other
commands in the program.
-/

namespace SepRG

open SepAlg SepAlg.LensRes Optics PointedResource RGAlgebra SeqAlgebra SeqTests Steps

attribute [gcongr] seq_mono_left seq_mono_right

namespace Compile

-- All lemmas share one set of hypotheses, for uniform use downstream.
set_option linter.unusedSectionVars false

variable {α C a β : Type} [SeqAlgebra C] [SeqTests C (Set α)] [Steps C α]

/-! ### Compiling programs -/

theorem run_def (m : Prog C Unit) : Prog.run m = m fun _ => nil := rfl

theorem cmd_apply (c : C) (k : Unit → C) : (Prog.cmd c : Prog C Unit) k = c ⨾ k () := rfl

theorem assign_apply (l : LawfulLens α a) (w : a) (k : Unit → C) :
    (l ::= w : Prog C Unit) k = π (fnRel (setTo l w)) ⨾ k () := rfl

theorem read_apply (l : LawfulLens α a) (k : a → C) :
    (#l : Prog C a) k = Prog.read l.get k := rfl

theorem ite_apply {b : Prop} [Decidable b] (m m' : Prog C β) (k : β → C) :
    (if b then m else m') k = if b then m k else m' k := by
  split <;> rfl

/-! ### Specifications as inequalities -/

/-- Moving a test past a command in front of more code. -/
theorem push_cons {p q : Set α} {c : C} (h : HTriple p c q) (d : C) :
    (τ p : C) ⨾ (c ⨾ d) ≤ c ⨾ (τ q ⨾ d) := by
  rw [← SeqAlgebra.seq_assoc, ← SeqAlgebra.seq_assoc]
  exact seq_mono_left h d

variable {P Q W W₁ W₂ R : Assertion (closedResource α)} {c : C}

/-- A specification in weakest-precondition form, as an inequality. -/
theorem _root_.SepRG.WPSpec.push (h : WPSpec C P c Q) (R : Assertion (closedResource α)) :
    (τ (embed (P * (Q -∗ R))) : C) ⨾ c ≤ c ⨾ τ (embed R) :=
  h R

theorem _root_.SepRG.WPSpec.push_cons (h : WPSpec C P c Q) (R : Assertion (closedResource α))
    (d : C) :
    (τ (embed (P * (Q -∗ R))) : C) ⨾ (c ⨾ d) ≤ c ⨾ (τ (embed R) ⨾ d) :=
  Compile.push_cons (h R) d

/-- Assignment, as an inequality. -/
theorem set_push (l : LawfulLens α a) (v w : a) (R : Assertion (closedResource α)) :
    (τ (embed ((l ↦ₐ v) * ((l ↦ₐ w) -∗ R))) : C) ⨾ π (fnRel (setTo l w)) ≤
      π (fnRel (setTo l w)) ⨾ τ (embed R) :=
  WPSpec.push (wpspec_set C l v w) R

theorem set_push_cons (l : LawfulLens α a) (v w : a) (R : Assertion (closedResource α))
    (d : C) :
    (τ (embed ((l ↦ₐ v) * ((l ↦ₐ w) -∗ R))) : C) ⨾ (π (fnRel (setTo l w)) ⨾ d) ≤
      π (fnRel (setTo l w)) ⨾ (τ (embed R) ⨾ d) :=
  WPSpec.push_cons (wpspec_set C l v w) R d

/-- Reading, as a conditional inequality: if the test `W` can be moved to the front of the
rest of the program at the value `v` read, the read's weakest-precondition form can be moved to
the front of the read. -/
theorem read_push (l : LawfulLens α a) (v : a) {k : a → C}
    (h : (τ (embed W) : C) ⨾ k v ≤ k v ⨾ τ (embed R)) :
    (τ (embed ((l ↦ₐ v) * ((l ↦ₐ v) -∗ W))) : C) ⨾ Prog.read l.get k ≤
      Prog.read l.get k ⨾ τ (embed R) := by
  have := read_wp (C := C) l v (fun b => ⨆ (_ : b = v), W) R k fun b =>
    STriple.exists_pre fun hb => by subst hb; exact h
  exact STriple.conseq (sep_mono_right (wand_intro (wand_elim.trans
    (le_iSup_of_le rfl le_rfl)))) le_rfl this

/-- A conditional, as a conditional inequality: the test before it is itself conditional. -/
theorem ite_push {b : Prop} [Decidable b] {x y : C}
    (h₁ : (τ (embed W₁) : C) ⨾ x ≤ x ⨾ τ (embed R))
    (h₂ : (τ (embed W₂) : C) ⨾ y ≤ y ⨾ τ (embed R)) :
    (τ (embed (if b then W₁ else W₂)) : C) ⨾ (if b then x else y) ≤
      (if b then x else y) ⨾ τ (embed R) := by
  by_cases hb : b <;> simp only [hb, ↓reduceIte] <;> assumption

end Compile

/-! ### The tactic -/

namespace Tactic

open Lean Meta Elab Tactic

/-- Run `tac` on the goal tagged `tag`, if there is one, leaving the other goals as they
were. -/
private def onTagged (tag : Name) (tac : TacticM Unit) : TacticM Unit := do
  let gs ← getGoals
  let some g ← gs.findM? fun g => return (← g.getTag) == tag | return
  setGoals [g]
  tac
  let rest ← getGoals
  setGoals (gs.filter (· != g) ++ rest)

/-- Put the goals for data (values read, computed preconditions) after the proof goals. -/
private def dataGoalsLast : TacticM Unit := do
  let gs ← getUnsolvedGoals
  let (props, data) ← gs.partitionM fun g => do isProp (← g.getType)
  setGoals (props ++ data)

/-- `grw [← r]`, keeping the proof goals first. -/
private def grwBack (r : Term) : TacticM Bool :=
  tryTactic do
    evalTactic (← `(tactic| grw +useKAbstract [← $r:term]))
    dataGoalsLast

/-- Move the postcondition test of a goal `X ≤ c ⨾ τ⟦Q⟧` to the front of `c`, rewriting with
the specifications of the commands of `c`, last first. Reads and conditionals are handled by
moving the test through their continuations first, as side goals ending in `τ⟦?W⟧ ⨾ k`, whose
precondition `?W` is computed. -/
partial def algPush (specs : Array Term) : TacticM Unit := do
  discard <| tryTactic (evalTactic (← `(tactic| simp only [SeqAlgebra.seq_assoc])))
  -- A side goal ends as `τ⟦?W⟧ ⨾ k ≤ τ⟦W⟧ ⨾ k`, closed by reflexivity, which computes `?W`.
  -- `grw` tries reflexivity itself, so the goal may already be closed.
  let finishSide : TacticM Unit := do
    algPush specs
    let gs ← getUnsolvedGoals
    if let some g := gs.head? then
      if ← isProp (← g.getType) then
        evalTactic (← `(tactic| exact le_rfl))
  let mut rules : Array Term := #[← `(SepRG.Compile.set_push), ← `(SepRG.Compile.set_push_cons)]
  for h in specs do
    rules := rules.push (← `(SepRG.WPSpec.push $h))
    rules := rules.push (← `(SepRG.WPSpec.push_cons $h))
  for r in rules do
    if ← grwBack r then
      algPush specs
      return
  if ← grwBack (← `(SepRG.Compile.read_push)) then
    onTagged `h finishSide
    algPush specs
    return
  if ← grwBack (← `(SepRG.Compile.ite_push)) then
    onTagged `h₁ finishSide
    onTagged `h₂ finishSide
    algPush specs
    return

/-- Move the postcondition test to the front of the compiled program (the middle phase of
`alg_wp`). -/
syntax "alg_push" (" [" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| alg_push $[[$hs,*]]?) => do
    algPush (match hs with | some hs => hs.getElems | none => #[])

/-- Compile the program in a triple `STriple C P (Prog.run m) Q` into the algebra, move the
postcondition test to the front by rewriting with the specifications of its commands (those
of assignment and reading built in, others given as `hᵢ`), and close the resulting entailment
with `sep_solve`, deciding conditions on the values read. Entailments it cannot close are left
as goals. -/
syntax "alg_wp" (" [" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| alg_wp $[[$hs,*]]?) => do
    let specs : Array Term := match hs with
      | some hs => hs.getElems
      | none => #[]
    evalTactic (← `(tactic| unfold SepRG.STriple RGAlgebra.HTriple))
    evalTactic (← `(tactic| simp only [SepRG.Compile.run_def, Prog.bind_apply,
      Prog.pure_apply, SepRG.Compile.cmd_apply, SepRG.Compile.assign_apply,
      SepRG.Compile.read_apply, SepRG.Compile.ite_apply, SeqAlgebra.seq_nil]))
    algPush specs
    evalTactic (← `(tactic| refine seq_mono_left (test_mono (embed_mono ?_)) _))
    -- Conditions on values read are decided when the values are known, and split otherwise.
    evalTactic (← `(tactic| repeat' (first | exact le_rfl | ac_cancel | residuate |
      simp (config := { decide := true }) only [↓reduceIte] | split)))
    -- Values in a branch that is not taken are unconstrained: any will do.
    let gs ← getUnsolvedGoals
    let (props, data) ← gs.partitionM fun g => do isProp (← g.getType)
    let mut needed : Std.HashSet MVarId := {}
    for g in props do
      for m in (← getMVars (← instantiateMVars (← g.getType))) do
        needed := needed.insert m
    for g in data do
      unless needed.contains g do
        setGoals [g]
        discard <| tryTactic (evalTactic (← `(tactic| exact default)))
    setGoals (props ++ (← data.filterM fun g => return !(← g.isAssigned)))

end Tactic

end SepRG
