import SepRG
import SepObs
import SepRGTest.Examples
import SepRGTest.Algebraic
import SepRGTest.Relational
import SepRGTest.Sieve
import SepRGTest.FindP
import SepRGTest.World
import SepRGTest.Generalize
import SepRGTest.Heap
import SepRGTest.HeapSL
import SepRGTest.PartialSL
import SepRGTest.PrismSL
import SepRGTest.Cases
import SepRGTest.GrwIn
import SepRGTest.ClearZp
import SepRGTest.Arrays
import SepRGTest.DataRefCounter

/-!
# What the library rests on

Every declaration of `SepRG`, `SepObs` and the tests uses no axioms beyond Lean's own three: `propext`, `Classical.choice`
and `Quot.sound`. No `sorry` (which would show as `sorryAx`) and no `native_decide`
(`Lean.ofReduceBool`).
-/

namespace SepRGTest

open Lean Elab Command in
/-- Check that every declaration in modules under the given roots uses only Lean's standard
axioms. -/
scoped elab "#check_axioms" roots:ident+ : command => do
  let env ← getEnv
  let roots := roots.map (·.getId)
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut n : Nat := 0
  let mut ok := true
  for (name, _) in env.constants.toList do
    if name.isInternal then continue
    let some idx := env.getModuleIdxFor? name | continue
    unless roots.contains env.header.moduleNames[idx.toNat]!.getRoot do continue
    n := n + 1
    for ax in ← liftCoreM <| collectAxioms name do
      unless allowed.contains ax do
        logError m!"{name} depends on {ax}"
        ok := false
  if ok then logInfo m!"{n} declarations, using only propext, Classical.choice and Quot.sound"

end SepRGTest

open SepRGTest in
#check_axioms SepRG SepObs SepRGTest
