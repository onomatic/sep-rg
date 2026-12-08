import RGAlgebra
import Obs
import SepRG.LensRG

/-!
# A program proved at `Comp` and run in `IO`

Two threads each bump their own counter, written once against `MonadWorld`. At programs, each
thread owns its counter (`SepRG.lensMoves`), and `rg_vcgen` proves that both counters go up by
one. In `IO`, the same term runs with the world in a reference cell and the threads as tasks.
-/

open RGAlgebra SeqAlgebra RelyGuaranteeAlgebra
open SepRG (lensMoves funLens mem_lensMoves_funLens)

namespace WorldExample

/-- The world: a counter for each thread. -/
abbrev W := Bool → ℕ

/-- Thread `j` bumps its counter, in one atomic step. -/
def bump {m : Type → Type u} [Monad m] [MonadWorld W m] (j : Bool) : m Unit :=
  MonadWorld.atomic fun s => ((), Function.update s j (s j + 1))

/-- Both threads, in parallel. -/
def both {m : Type → Type u} [Monad m] [MonadWorld W m] : m Unit := do
  let _ ← MonadWorld.par (bump false) (bump true)
  pure ()

/-! ### Proved at programs -/

/-- Thread `j` owns its counter and only increases it. -/
abbrev G (j : Bool) : Set (W × W) := lensMoves (funLens j) (· ≤ ·)

/-- Thread `j` relies on the other owning its counter. -/
abbrev R (j : Bool) : Set (W × W) := G (!j)

/-- The other coordinate of a pair. -/
theorem forall_ne_bool {p : Bool → Prop} {j : Bool} : (∀ k, k ≠ j → p k) ↔ p (!j) := by
  cases j <;> simp

/-- A move of thread `j`: its counter goes up, and the other's stays. -/
theorem mem_G {j : Bool} {x : W × W} : x ∈ G j ↔ x.1 j ≤ x.2 j ∧ x.2 (!j) = x.1 (!j) := by
  rw [G, mem_lensMoves_funLens, forall_ne_bool]

/-- A move in thread `j`'s rely: its counter stays. -/
theorem mem_R {j : Bool} {x : W × W} : x ∈ R j ↔ x.1 (!j) ≤ x.2 (!j) ∧ x.2 j = x.1 j := by
  rw [R, mem_G, Bool.not_not]

variable {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set W)] [SyncSteps C W]
  [InfiniteSync C W]

omit [InfiniteSync C W] in
/-- A thread bumps its own counter, whatever the other does. -/
@[rg_spec]
theorem bump_le (j : Bool) :
    (bump j : Comp C Unit) ≤ Comp.spec fun _ => rgt (R j) (G j) {x | x.2 j = x.1 j + 1} := by
  rg_vcgen
  case guar =>
    rintro ⟨a, b⟩ (h | h) <;> rw [mem_G]
    · obtain rfl : a = b := h
      simp
    · obtain rfl : b = Function.update a j (a j + 1) := h
      cases j <;> simp
  case vc =>
    rintro s a y ⟨-, y₂, ⟨y₁, h₁, h⟩, h₂⟩
    obtain rfl : Function.update y₁ j (y₁ j + 1) = y₂ := (Prod.mk.inj h).2
    simp only [mem_R] at h₁ h₂
    rw [h₂.2, Function.update_self, h₁.2]

/-- Both counters go up by one. -/
theorem both_le :
    (both : Comp C Unit) ≤ Comp.spec fun _ => atspec
      {x | x.2 false = x.1 false + 1 ∧ x.2 true = x.1 true + 1} := by
  rg_vcgen

/-! ### Run in `IO` -/

/-- info: 1 1 -/
#guard_msgs in
#eval show IO Unit from do
  let ((), s) ← (both : WorldIO W Unit).run fun _ => 0
  IO.println s!"{s false} {s true}"

end WorldExample
