import SepRGTest.World

/-!
# Generalising programs written in a concrete monad

A program written in `WorldIO`, the monad that runs, is generalised over its monad by
`rg_generalize`, which proves by `rfl` that the generic program at `WorldIO` is the original. The
generic program is then proved at programs, and the original runs. Ordinary code in
`StateT ℕ IO` is generalised over `MonadStateOf` in the same way and proved at
`StateT ℕ (Comp C)`. Code that does more than the classes given, here printing, is refused, and
the error names what is missing.
-/

open RGAlgebra SeqAlgebra RelyGuaranteeAlgebra
open WorldExample (W G R mem_G mem_R)

namespace GeneralizeExample

/-- Thread `j` bumps its counter: written in the concrete monad that runs. -/
def bumpIO (j : Bool) : WorldIO W Unit :=
  MonadWorld.atomic fun s => ((), Function.update s j (s j + 1))

/-- Both threads. -/
def bothIO : WorldIO W Unit := do
  let _ ← MonadWorld.par (bumpIO false) (bumpIO true)
  pure ()

rg_generalize bothIO over {m : Type → Type u} [Monad m] [MonadWorld W m]

/-- The program that runs is the generic one at `WorldIO`, by definition. -/
example : bothIO = bothIO.gen := bothIO.gen_eq

variable {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set W)] [SyncSteps C W]
  [InfiniteSync C W]

omit [InfiniteSync C W] in
/-- At programs, a thread bumps its own counter, whatever the other does. -/
@[rg_spec]
theorem bumpIO_le (j : Bool) :
    (bumpIO.gen j : Comp C Unit) ≤ Comp.spec fun _ => rgt (R j) (G j) {x | x.2 j = x.1 j + 1} :=
  WorldExample.bump_le j

/-- At programs, both counters go up by one. -/
theorem bothIO_le :
    (bothIO.gen : Comp C Unit) ≤ Comp.spec fun _ => atspec
      {x | x.2 false = x.1 false + 1 ∧ x.2 true = x.1 true + 1} := by
  rg_vcgen

-- And the original runs.
/-- info: 1 1 -/
#guard_msgs in
#eval show IO Unit from do
  let ((), s) ← bothIO.run fun _ => 0
  IO.println s!"{s false} {s true}"

/-! ### Ordinary code in `StateT ℕ IO` -/

/-- Count with the state of a `StateT`, written as usual. -/
def tally : StateT ℕ IO ℕ := do
  modify (· + 1)
  let n ← get
  set (n * 2)
  return n

rg_generalize tally over {m : Type → Type u} [Monad m] [MonadStateOf ℕ m]

example : tally = tally.gen := tally.gen_eq

variable [Tests C (Set Unit)] [SyncSteps C Unit] in
/-- At programs, with the counter as local state: from 3, it returns 4 and leaves 8. -/
example : ((tally.gen : StateT ℕ (Comp C) ℕ).run 3) ≤
    Comp.spec fun r => atspec {_x | r = (4, 8)} := by
  rg_vcgen

/-! ### What the classes do not provide -/

/-- Printing is not a method of `MonadStateOf`. -/
def chatty : StateT ℕ IO Unit := do
  modify (· + 1)
  IO.println "bumped"

/--
error: rg_generalize: no instance
  MonadLiftT (EIO IO.Error) m
The program uses this at the concrete monad, and the classes given do not provide it.
-/
#guard_msgs in
rg_generalize chatty over {m : Type → Type u} [Monad m] [MonadStateOf ℕ m]

end GeneralizeExample
