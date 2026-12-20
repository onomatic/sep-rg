import RGAlgebra
import Obs
import SepRG.Cells

/-!
# Code using `IO.Ref` directly

Plain `IO` code reading, writing and allocating reference cells, and running threads by
`ioPar`, is generalised over `MonadHeap`, `MonadAlloc` and `MonadPar` by `rg_generalize`, which
rewrites the cell operations into the methods (`@[rg_prim]`) and checks the result by `rfl`. At
programs the world reaches each type's cells through lenses (`SepRG.Cells`), a cell being a
lens onto its contents: writes are writes through it, and threads own cells as they own lenses.
Each example is proved there, and the original code runs.
-/

-- References have no decidable equality, nor sets decidable membership: reasoning is classical.
set_option linter.style.openClassical false

open RGAlgebra SeqAlgebra RelyGuaranteeAlgebra SepRG Classical

namespace HeapExample

/-! ### Cells given -/

/-- Move what is in `r` into `s`: plain `IO`, using the cells directly. -/
def moveInto (r s : IO.Ref ℕ) : IO ℕ := do
  let a ← r.get
  s.modify (· + a)
  r.set 0
  s.get

rg_generalize moveInto over {m : Type → Type u} [Monad m] [MonadHeap ℕ m]

example : moveInto = moveInto.gen := moveInto.gen_eq

/-- The heap of cells holding naturals. -/
abbrev H := IO.Ref ℕ → ℕ

variable {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set H)] [SyncSteps C H]

example (r s : IO.Ref ℕ) (hrs : r ≠ s) : (moveInto.gen r s : Comp C ℕ) ≤
    Comp.spec fun n => atspec
      {x | n = x.1 r + x.1 s ∧ x.2 r = 0 ∧ x.2 s = n} := by
  rg_vcgen
  -- Each write substituted; the cells are distinct, so writing one leaves the other.
  intro h₀
  simp [HasHeap.heap, Function.update_of_ne hrs.symm, Nat.add_comm]

/-! ### Threads owning cells -/

/-- Bump two cells in parallel: plain `IO`, threads by `ioPar`. -/
def bumpBoth (r s : IO.Ref ℕ) : IO Unit := do
  let _ ← ioPar (r.modify (· + 1)) (s.modify (· + 1))

rg_generalize bumpBoth over {m : Type → Type u} [Monad m] [MonadHeap ℕ m] [MonadPar m]

example : bumpBoth = bumpBoth.gen := bumpBoth.gen_eq

/-- A thread owning a cell bumps it: it moves only that cell, and relies on it staying. -/
@[rg_spec]
theorem bump_le (r : IO.Ref ℕ) : (MonadHeap.modify r (· + 1) : Comp C Unit) ≤
    Comp.spec fun _ => rgt (lensFixed (cellLens r)) (lensMoves (cellLens r) (· ≤ ·))
      {x : H × H | x.2 r = x.1 r + 1} := by
  rg_vcgen
  -- The cell stays, is bumped, and stays.
  intro h₀ _ h₁ _ h₃
  simp only [lensFixed, Set.mem_ofPred_eq, cellLens_get, cellLens_set, heap_get_fun,
    heap_set_fun] at h₁ h₃
  rw [h₃, Function.update_self, h₁]

variable [InfiniteSync C H]

/-- Both cells go up by one, if they are distinct: the rely conditions, that each thread's moves
fix the other's cell, close by their distinctness. -/
example (r s : IO.Ref ℕ) (hrs : r ≠ s) : (bumpBoth.gen r s : Comp C Unit) ≤
    Comp.spec fun _ => atspec
      {x | x.2 r = x.1 r + 1 ∧ x.2 s = x.1 s + 1} := by
  rg_vcgen

/-! ### Allocation -/

/-- Allocate two cells, change one, and add them up: plain `IO`. -/
def twoCells : IO ℕ := do
  let r ← IO.mkRef 1
  let s ← IO.mkRef 2
  r.modify (· + 10)
  let a ← r.get
  let b ← s.get
  return a + b

rg_generalize twoCells over {m : Type → Type u} [Monad m] [MonadHeap ℕ m] [MonadAlloc ℕ m]

example : twoCells = twoCells.gen := twoCells.gen_eq

/-- Cells of two types, allocated in a world with a heap for each. -/
def mixed : IO ℕ := do
  let r ← IO.mkRef 5
  let b ← IO.mkRef false
  b.set true
  if (← b.get) then r.modify (· + 1)
  r.get

rg_generalize mixed over {m : Type → Type u} [Monad m] [MonadHeap ℕ m] [MonadAlloc ℕ m]
  [MonadHeap Bool m] [MonadAlloc Bool m]

example : mixed = mixed.gen := mixed.gen_eq

section Alloc

variable {D : Type*} [RelyGuaranteeAlgebra D] [Tests D (Set (Cells ℕ))] [SyncSteps D (Cells ℕ)]

/-- It returns 13, from finitely many cells allocated, with infinitely many: each allocation
finds a free cell, and the second is fresh after the first, so changing the first leaves it. -/
example [Infinite (IO.Ref ℕ)] :
    Comp.RGTriple (Set.diagonal (Cells ℕ)) Set.univ {h | h.alloc.Finite} (twoCells.gen : Comp D ℕ)
      fun n => {_x | n = 13} := by
  rg_vcgen
  intro h hfin
  refine ⟨?_, fun a y ⟨_, hy⟩ => ⟨?_, fun b z ⟨hb, hz⟩ => ?_⟩⟩
  · -- Finitely many allocated: a free cell.
    rintro _ (e : _ = _)
    dsimp only at e
    subst e
    simpa using exists_free_of_finite hfin
  · -- After the first allocation, still finitely many.
    rintro _ (e : _ = _)
    dsimp only at e
    subst e
    subst hy
    simpa using exists_free_of_finite (hfin.insert a)
  · -- The second cell was free after the first was allocated: they are distinct.
    subst hy hz
    have hab : b ≠ a := fun e => hb (by simp [e])
    simp [Function.update_of_ne hab, Function.update_of_ne hab.symm]

variable {E : Type*} [RelyGuaranteeAlgebra E] [Tests E (Set (Cells ℕ × Cells Bool))]
  [SyncSteps E (Cells ℕ × Cells Bool)]

/-- It returns 6: the cells are in different heaps, so cannot alias. -/
example [Infinite (IO.Ref ℕ)] [Infinite (IO.Ref Bool)] :
    Comp.RGTriple (Set.diagonal (Cells ℕ × Cells Bool)) Set.univ
      {h | h.1.alloc.Finite ∧ h.2.alloc.Finite} (mixed.gen : Comp E ℕ) fun n => {_x | n = 6} := by
  rg_vcgen
  intro h ⟨hfin₁, hfin₂⟩
  refine ⟨?_, fun a y ⟨_, hy⟩ => ⟨?_, fun b z ⟨_, hz⟩ => ?_⟩⟩
  · rintro _ (e : _ = _)
    dsimp only at e
    subst e
    simpa using exists_free_of_finite hfin₁
  · -- Allocating a number leaves the flags' cells.
    rintro _ (e : _ = _)
    dsimp only at e
    subst e
    subst hy
    simpa using exists_free_of_finite hfin₂
  · -- The flag was set, and the cells are in different heaps: no distinctness to show.
    subst hy hz
    simp

end Alloc

/-! ### And they run -/

/-- info: 0 7 -/
#guard_msgs in
#eval show IO Unit from do
  let r ← IO.mkRef 3
  let s ← IO.mkRef 4
  let n ← moveInto r s
  IO.println s!"{← r.get} {n}"

/-- info: 4 5 -/
#guard_msgs in
#eval show IO Unit from do
  let r ← IO.mkRef 3
  let s ← IO.mkRef 4
  bumpBoth r s
  IO.println s!"{← r.get} {← s.get}"

/-- info: 13 6 -/
#guard_msgs in
#eval show IO Unit from do IO.println s!"{← twoCells} {← mixed}"

end HeapExample
