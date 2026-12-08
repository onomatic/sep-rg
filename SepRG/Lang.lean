import SepRG.Hoare
import RGAlgebra.Prog

/-!
# A small imperative language with separation logic specifications

Programs are continuations into the command algebra (`RGAlgebra.Prog`), written in
`do`-notation. Their specifications are continuation triples:

    {P} m {Q}  :⟺  ∀ R k, (∀ b, {Q b} k b {R}) → {P} m k {R}

(`CTriple`): whatever the rest of the program does from `Q b`, running `m` first from `P`
does too. Sequencing is then just bind (`CTriple.bind`), and a complete program gives an
ordinary triple (`CTriple.run`).

Primitive operations have specifications in weakest-precondition form, with a generic
postcondition: assignment `l ::= w` (`assign_wp`) and reading `#l` (`read_wp`).

There is no separate expression language. Expressions are ordinary Lean terms, and reads
inside them are written as nested actions `(← #l)`, which `do`-notation hoists, left to right,
to just before the enclosing statement:

    Z ::= (← #X) * (← #Y)    ~>    let a ← #X; let b ← #Y; Z ::= a * b

So every pure operation is available, all reads happen before the write, and conditionals
are Lean's own `if`.

Verifying a program can compose the specifications backwards from its postcondition and close
the remaining entailment with `sep_solve`. Or it can be automatic: `sep_exec` executes the
program symbolically from its precondition, one rule per construct (`EvalSpec.bind`,
`assign_bind`, `assign_last`, `pure_last`, `ite_rule`), and closes the final entailments with
`sep_solve`. It is extended to a new construct by adding its rule as a case of
`sep_exec_step`. See `SepRGTest.Examples`.
-/

namespace SepRG

open SepAlg SepAlg.LensRes Optics PointedResource RGAlgebra SeqAlgebra SeqTests Steps

section Generic

-- All rules share one set of hypotheses, for uniform use downstream.
set_option linter.unusedSectionVars false

variable {ρ α C : Type} [partial_semigroup ρ] [partial_monoid ρ]
  [commutative_partial_semigroup ρ] [StateResource ρ α] [SeqAlgebra C] [SeqTests C (Set α)]

/-- The continuation triple: from `P`, the program hands each result `b` to its continuation
in a state satisfying `Q b`. -/
def CTriple {β : Type} (P : Assertion ρ) (m : Prog C β) (Q : β → Assertion ρ) : Prop :=
  ∀ (R : Assertion ρ) (k : β → C), (∀ b, STriple C (Q b) (k b) R) → STriple C P (m k) R

namespace CTriple

variable {β γ : Type} {P P' : Assertion ρ} {Q Q' : β → Assertion ρ} {S : γ → Assertion ρ}
  {m : Prog C β} {f : β → Prog C γ}

/-- The rule of consequence. -/
theorem conseq (hP : P' ≤ P) (hQ : ∀ b, Q b ≤ Q' b) (h : CTriple P m Q) :
    CTriple P' m Q' := fun R k hk =>
  (h R k fun b => (hk b).conseq (hQ b) le_rfl).conseq hP le_rfl

/-- Returning a value. -/
theorem pure (b : β) (Q : β → Assertion ρ) : CTriple (Q b) (Pure.pure b : Prog C β) Q :=
  fun _ _ hk => hk b

/-- Sequencing is bind. -/
theorem bind (h₁ : CTriple P m Q) (h₂ : ∀ b, CTriple (Q b) (f b) S) :
    CTriple P (m >>= f) S := fun R k hk =>
  h₁ R (fun b => f b k) fun b => h₂ b R k hk

/-- A complete program gives an ordinary triple. -/
theorem run {m : Prog C Unit} {Q : Assertion ρ} (h : CTriple P m fun _ => Q) :
    STriple C P (Prog.run m) Q :=
  h Q _ fun _ => HTriple.nil _

end CTriple

end Generic

/-! ### Assignment and reading through lenses -/

section Ops

-- All rules share one set of hypotheses, for uniform use downstream.
set_option linter.unusedSectionVars false

variable {α C a : Type} [SeqAlgebra C] [SeqTests C (Set α)] [Steps C α]

/-- Assignment through a lens: one atomic step. -/
def assign (l : LawfulLens α a) (w : a) : Prog C Unit := Prog.step (fnRel (setTo l w))

/-- Reading through a lens. -/
def read (l : LawfulLens α a) : Prog C a := Prog.read l.get

@[inherit_doc] scoped infix:40 " ::= " => assign

@[inherit_doc read] scoped prefix:max "#" => read

/-- Assignment, in weakest-precondition form. -/
theorem assign_wp (l : LawfulLens α a) (v w : a) (R : Assertion (closedResource α)) :
    CTriple ((l ↦ₐ v) * ((l ↦ₐ w) -∗ R)) (assign (C := C) l w) fun _ => R :=
  fun _ _ hk => (wpspec_set C l v w R).seq (hk ())

/-- Reading, in weakest-precondition form: the result is the value pointed to. -/
theorem read_wp (l : LawfulLens α a) (v : a) (R : a → Assertion (closedResource α)) :
    CTriple ((l ↦ₐ v) * ((l ↦ₐ v) -∗ R v)) (read (C := C) l) R := by
  intro S k hk
  unfold STriple read Prog.read
  rw [iSup]
  refine HTriple.choice ?_
  rintro _ ⟨b, rfl⟩
  -- the test fixes the value read, and the precondition fixes it to be `v`
  refine HTriple.seq (HTriple.test _ _) (HTriple.conseq ?_ le_rfl (hk b))
  rintro s ⟨hs, hb⟩
  have hv : l.get s = v := by
    have := embed_mul_subset _ _ hs
    rw [embed_pt] at this
    exact this.1
  obtain rfl : b = v := (hb : l.get s = b).symm.trans hv
  exact embed_mono wand_elim hs

end Ops

/-! ### Resolving reads -/

section Eval

-- All rules share one set of hypotheses, for uniform use downstream.
set_option linter.unusedSectionVars false

variable {α C a : Type} [SeqAlgebra C] [SeqTests C (Set α)] [Steps C α]
  {β γ : Type} {P F : Assertion (closedResource α)}

/-- `e` evaluates to `v` from `P`, leaving `P` as it was. In weakest-precondition form: for every
postcondition `R`, running `e` from `P ∗ (P -∗ R v)` establishes `R` of its result. -/
def EvalSpec (P : Assertion (closedResource α)) (e : Prog C β) (v : β) : Prop :=
  ∀ R : β → Assertion (closedResource α), CTriple (P * (P -∗ R v)) e R

/-- A literal evaluates to itself, from anything. -/
theorem eval_pure (P : Assertion (closedResource α)) (v : β) :
    EvalSpec (C := C) P (pure v) v :=
  fun R => (CTriple.pure v R).conseq wand_elim fun _ => le_rfl

/-- Reading through a lens evaluates to the value pointed to. -/
theorem eval_read (l : LawfulLens α a) (v : a) : EvalSpec (C := C) (l ↦ₐ v) (read l) v :=
  read_wp l v

/-- Evaluation is unaffected by a frame. -/
theorem EvalSpec.frame {e : Prog C β} {v : β} (h : EvalSpec P e v) : EvalSpec (P * F) e v :=
  fun R => (h R).conseq (by
    rw [sep_assoc]
    refine sep_mono_right (wand_intro ?_)
    calc P * (F * (P * F -∗ R v)) = P * F * (P * F -∗ R v) := (sep_assoc _ _ _).symm
      _ ≤ R v := wand_elim) fun _ => le_rfl

theorem EvalSpec.frame_left {e : Prog C β} {v : β} (h : EvalSpec P e v) :
    EvalSpec (F * P) e v := by
  rw [sep_comm]
  exact h.frame

theorem CTriple.exists_pre {ι : Sort*} {P : ι → Assertion (closedResource α)} {m : Prog C β}
    {Q : β → Assertion (closedResource α)} (h : ∀ i, CTriple (P i) m Q) :
    CTriple (⨆ i, P i) m Q :=
  fun R k hk => STriple.exists_pre fun i => h i R k hk

/-- From `P`, it suffices to establish `X` after evaluating an expression from `P`. -/
theorem le_sep_wand_self {X : Assertion (closedResource α)} (h : P ≤ X) : P ≤ P * (P -∗ X) :=
  calc P = P * emp := (sep_emp P).symm
    _ ≤ P * (P -∗ X) := sep_mono_right (wand_intro (by rwa [sep_emp]))

/-- Binding the value of an expression: if `e` evaluates to `v` from `P`, the rest of the
program continues from `P` with `v`. This is how hoisted reads `(← #l)` are resolved. -/
theorem EvalSpec.bind {e : Prog C β} {v : β} {f : β → Prog C γ}
    {Q : γ → Assertion (closedResource α)} (he : EvalSpec P e v) (h : CTriple P (f v) Q) :
    CTriple P (e >>= f) Q :=
  ((he fun b => ⨆ (_ : b = v), P).bind fun _ => CTriple.exists_pre fun hb => by
      subst hb
      exact h).conseq
    (le_sep_wand_self (le_iSup_of_le rfl le_rfl)) fun _ => le_rfl

/-! ### Rules for symbolic execution

Each construct has a rule that executes it forwards: from `P`, find what the construct needs
in `P`, and continue from the resulting assertion. The tactic `sep_exec` applies them. -/

/-! Finding a cell in an assertion: `P ≤ (l ↦ v) ∗ F`, with the frame `F` computed. -/

theorem focus_swap {l : LawfulLens α a} {v : a} : F * (l ↦ₐ v) ≤ (l ↦ₐ v) * F :=
  (sep_comm _ _).le

theorem focus_one {l : LawfulLens α a} {v : a} : (l ↦ₐ v) ≤ (l ↦ₐ v) * emp :=
  (sep_emp _).ge

theorem focus_left {A B : Assertion (closedResource α)} {l : LawfulLens α a} {v : a}
    (h : A ≤ (l ↦ₐ v) * F) : A * B ≤ (l ↦ₐ v) * (F * B) :=
  (sep_mono_left h).trans (sep_assoc _ _ _).le

theorem focus_right {A B : Assertion (closedResource α)} {l : LawfulLens α a} {v : a}
    (h : B ≤ (l ↦ₐ v) * F) : A * B ≤ (l ↦ₐ v) * (A * F) :=
  calc A * B ≤ A * ((l ↦ₐ v) * F) := sep_mono_right h
    _ = (l ↦ₐ v) * (A * F) := by rw [← sep_assoc, sep_comm A, sep_assoc]

/-- Assignment followed by more code: take `l ↦ v` out of `P` and continue from `l ↦ w`. -/
theorem assign_bind {l : LawfulLens α a} {v w : a} {k : Unit → Prog C β}
    {Q : β → Assertion (closedResource α)} (hP : P ≤ (l ↦ₐ v) * F)
    (h : CTriple ((l ↦ₐ w) * F) (k ()) Q) : CTriple P ((l ::= w) >>= k) Q :=
  ((assign_wp l v w ((l ↦ₐ w) * F)).bind fun _ => h).conseq
    (hP.trans (sep_mono_right (le_wand_sep _ _))) fun _ => le_rfl

/-- Assignment at the end of the program. -/
theorem assign_last {l : LawfulLens α a} {v w : a} {Q : Unit → Assertion (closedResource α)}
    (hP : P ≤ (l ↦ₐ v) * F) (hQ : (l ↦ₐ w) * F ≤ Q ()) : CTriple P (l ::= w : Prog C Unit) Q :=
  (assign_wp l v w (Q ())).conseq (hP.trans (sep_mono_right (wand_intro hQ))) fun _ => le_rfl

/-- Returning a value. -/
theorem pure_last {b : β} {Q : β → Assertion (closedResource α)} (h : P ≤ Q b) :
    CTriple (C := C) P (pure b) Q :=
  (CTriple.pure b Q).conseq h fun _ => le_rfl

/-- A conditional: execute each branch knowing the outcome of the condition. -/
theorem ite_rule {c : Prop} [Decidable c] {s₁ s₂ : Prog C β}
    {Q : β → Assertion (closedResource α)} (h₁ : c → CTriple P s₁ Q)
    (h₂ : ¬c → CTriple P s₂ Q) : CTriple P (if c then s₁ else s₂) Q := by
  split
  exacts [h₁ ‹_›, h₂ ‹_›]

end Eval

end SepRG

/-! ### Tactics for proof outlines -/

namespace SepRG.Tactic

/-- Prove `EvalSpec P e v` for a read or a literal, finding the read cell in `P` by framing. -/
syntax "eval_spec" : tactic

macro_rules
  | `(tactic| eval_spec) => `(tactic| first
      | with_reducible exact SepRG.eval_read _ _
      | with_reducible exact SepRG.eval_pure _ _
      | (with_reducible apply SepRG.EvalSpec.frame); eval_spec
      | (with_reducible apply SepRG.EvalSpec.frame_left); eval_spec)

/-- Prove `P ≤ (l ↦ v) ∗ F`, finding the cell `l` in `P` and computing the frame `F`. -/
syntax "sep_focus" : tactic

macro_rules
  | `(tactic| sep_focus) => `(tactic| first
      | with_reducible exact le_rfl
      | with_reducible exact SepRG.focus_swap
      | (with_reducible apply SepRG.focus_left); sep_focus
      | (with_reducible apply SepRG.focus_right); sep_focus
      | with_reducible exact SepRG.focus_one)

/-- One step of symbolic execution, at the head of the program. Extensible: a new construct
adds a `macro_rules` case applying its rule. -/
syntax "sep_exec_step" : tactic

-- Reading: substitute the value pointed to.
macro_rules
  | `(tactic| sep_exec_step) =>
    `(tactic| focus
        with_reducible apply SepRG.EvalSpec.bind
        · eval_spec
        all_goals try dsimp only)

-- Returning a value.
macro_rules
  | `(tactic| sep_exec_step) => `(tactic| with_reducible apply SepRG.pure_last)

-- Assignment at the end of the program.
macro_rules
  | `(tactic| sep_exec_step) =>
    `(tactic| focus
        with_reducible apply SepRG.assign_last
        · sep_focus)

-- Assignment followed by more code.
macro_rules
  | `(tactic| sep_exec_step) =>
    `(tactic| focus
        with_reducible apply SepRG.assign_bind
        · sep_focus)

-- A conditional: execute both branches, discarding one whose condition is decidably false.
macro_rules
  | `(tactic| sep_exec_step) =>
    `(tactic| (with_reducible refine SepRG.ite_rule (fun h => ?_) (fun h => ?_)) <;>
      try (exact absurd h (by decide)))

/-- Verify a program by executing it symbolically from its precondition, then close the
remaining entailments with `sep_solve`. Entailments it cannot close are left as goals, with
the outcomes of the conditions taken in context. -/
macro "sep_exec" : tactic =>
  `(tactic| ((try dsimp only) <;> repeat' sep_exec_step) <;> try sep_solve)

end SepRG.Tactic
