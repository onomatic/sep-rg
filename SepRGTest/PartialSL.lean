import SepRGTest.HeapSL

/-!
# Separation logic, partially

`rg_vcgen` over partial specifications: families of partial triples over frames,
`∀ R, Comp.RGPTriple …`, which hold of the runs that end, and keep to the rely and guarantee on
the runs that do not. A `while` loop is annotated by an invariant and what it exits with, and no
variant (`SepRG.PWhileInv`); each iteration that continues must take a step, so that looping
forever is a run. An iteration that continues without one leaves a condition `False`, named
`progress` (`spinOn`).

A program called with a partial specification is used by it (`@[rg_spec]`), and one with a
total specification too, since a total triple is a partial one (`Comp.FTriple.of_rgTriple`).
Threads in parallel are used by their partial specifications (`SepRG.fTriple_par_sep`). A
specification may say that the program steps (`Comp.FTripleS … (fun _ => true) …`): a loop
iteration whose only step is in threads specified so steps (`bumpWhile`).
-/

-- References have no decidable equality, nor sets decidable membership: reasoning is classical.
set_option linter.style.openClassical false

open RGAlgebra SeqAlgebra RelyGuaranteeAlgebra SepRG SepAlg PointedResource Classical

namespace PartialSLExample

variable {Addr V : Type} [RefLayout ℕ Addr V]
variable {D : Type*} [RelyGuaranteeAlgebra D] [Tests D (Set (Mem Addr V))]
  [SyncSteps D (Mem Addr V)]

/-- Run the Collatz map on a cell until it is at most one: whether it always gets there is not
known. -/
def collatz (r : IO.Ref ℕ) : IO Unit := do
  while (← r.get) > 1 do
    r.modify fun n => if n % 2 = 0 then n / 2 else 3 * n + 1

rg_generalize collatz over {m : Type → Type u} [Monad m] [MonadHeap ℕ m]

/-- If it ends, the cell is at most one, whatever the environment does to the rest of the state.
No variant: each iteration that continues writes the cell, a step. -/
@[rg_spec]
theorem collatz_sl (r : IO.Ref ℕ) (n : ℕ) :
    ∀ R, Comp.RGPTriple (frameRely (lensFixed (refLens r)) R) Set.univ
      (embed ((refLens r ↦ₐ n) * R)) (collatz.gen r : Comp D Unit)
      fun _ => embed ((⨆ v, ⌜v ≤ 1⌝ * (refLens r ↦ₐ v)) * R) := by
  rg_vcgen [⟨fun _ => ⨆ v, refLens r ↦ₐ v, fun _ => ⨆ v, ⌜v ≤ 1⌝ * (refLens r ↦ₐ v)⟩]

/-- Spinning on the cell without a pause: an iteration that continues takes no step. -/
def spinOn (r : IO.Ref ℕ) : IO Unit := do
  while (← r.get) > 1 do
    pure ()

rg_generalize spinOn over {m : Type → Type u} [Monad m] [MonadHeap ℕ m]

/--
error: unsolved goals
case progress
Addr V : Type
inst✝⁵ : RefLayout ℕ Addr V
D : Type u_1
inst✝⁴ : RelyGuaranteeAlgebra D
inst✝³ : Tests D (Set (Mem Addr V))
inst✝² : SyncSteps D (Mem Addr V)
r : IO.Ref ℕ
n : ℕ
R : Assertion (closedResource (Mem Addr V))
rely : Set (Mem Addr V × Mem Addr V)
inst✝¹ : SetRel.IsRefl rely
inst✝ : SetRel.IsTrans rely
hrely : rely ⊆ Set.diagonal (Mem Addr V)
hR : StableFrame rely R
acc : PUnit.{1}
⊢ False
-/
#guard_msgs in
/-- So spinning forever would be Zeno, and what is left is `False`. -/
example (r : IO.Ref ℕ) (n : ℕ) :
    ∀ R, Comp.RGPTriple (Set.diagonal (Mem Addr V)) Set.univ (embed ((refLens r ↦ₐ n) * R))
      (spinOn.gen r : Comp D Unit) fun _ => embed ((⨆ v, ⌜v ≤ 1⌝ * (refLens r ↦ₐ v)) * R) := by
  rg_vcgen [⟨fun _ => ⨆ v, refLens r ↦ₐ v, fun _ => ⨆ v, ⌜v ≤ 1⌝ * (refLens r ↦ₐ v)⟩]

/-- Bump a cell. -/
def incr (r : IO.Ref ℕ) : IO Unit := r.modify (· + 1)

rg_generalize incr over {m : Type → Type u} [Monad m] [MonadHeap ℕ m]

/-- Totally. -/
@[rg_spec]
theorem incr_sl (r : IO.Ref ℕ) (n : ℕ) :
    ∀ R, Comp.RGTriple (frameRely (lensFixed (refLens r)) R) Set.univ (embed ((refLens r ↦ₐ n) * R))
      (incr.gen r : Comp D Unit) fun _ => embed ((refLens r ↦ₐ (n + 1)) * R) := by
  rg_vcgen

/-- The Collatz map, then a bump. -/
def collatzIncr (r : IO.Ref ℕ) : IO Unit := do
  collatz r
  incr r

rg_generalize collatzIncr over {m : Type → Type u} [Monad m] [MonadHeap ℕ m]

/-- Each call by its specification: `collatz`'s partial one, and `incr`'s total one, which is a
partial one. Without interference, within both callees' relies. -/
example (r : IO.Ref ℕ) (n : ℕ) :
    ∀ R, Comp.RGPTriple (Set.diagonal (Mem Addr V)) Set.univ (embed ((refLens r ↦ₐ n) * R))
      (collatzIncr.gen r : Comp D Unit) fun _ => embed ((⨆ v, ⌜v ≤ 2⌝ * (refLens r ↦ₐ v)) * R) := by
  rg_vcgen

/-- As a partial triple on states. -/
example (r : IO.Ref ℕ) (n : ℕ) :
    Comp.RGPTriple (lensFixed (refLens r)) Set.univ (PointedResource.embed (refLens r ↦ₐ n))
      (collatzIncr.gen r : Comp D Unit)
      fun _ => PointedResource.embed (⨆ v, ⌜v ≤ 2⌝ * (refLens r ↦ₐ v)) := by
  rg_vcgen

/-! ### In parallel

Two threads, each running the Collatz map on its own cell, by their partial specifications.
Each thread relies on its cell being fixed, which the other's moves do when the cells differ;
when they do not, the precondition describes no state. -/

section Par

open HeapExample (H)

variable {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set H)] [SyncSteps C H]

/-- Any change. -/
def Any (_ _ : ℕ) : Prop := True

instance : Std.Refl Any := ⟨fun _ => trivial⟩

@[simp] theorem any_iff (a b : ℕ) : Any a b := trivial

/-- Changing only its cell, in any way. -/
@[rg_spec]
theorem collatz_cell (r : IO.Ref ℕ) (n : ℕ) :
    ∀ R, Comp.RGPTriple (frameRely (lensFixed (cellLens r)) R) (lensMoves (cellLens r) Any)
      (embed ((cellLens r ↦ₐ n) * R)) (collatz.gen r : Comp C Unit)
      fun _ => embed ((⨆ v, ⌜v ≤ 1⌝ * (cellLens r ↦ₐ v)) * R) := by
  rg_vcgen [⟨fun _ => ⨆ v, cellLens r ↦ₐ v, fun _ => ⨆ v, ⌜v ≤ 1⌝ * (cellLens r ↦ₐ v)⟩]

/-- Two Collatz runs in parallel. -/
def collatzPar (r s : IO.Ref ℕ) : IO Unit := do
  let _ ← ioPar (collatz r) (collatz s)

rg_generalize collatzPar over {m : Type → Type u} [Monad m] [MonadHeap ℕ m] [MonadPar m]

variable [InfiniteSync C H]

example (r s : IO.Ref ℕ) (n m : ℕ) :
    ∀ R, Comp.RGPTriple (Set.diagonal H) Set.univ
      (embed ((cellLens r ↦ₐ n) * (cellLens s ↦ₐ m) * R)) (collatzPar.gen r s : Comp C Unit)
      fun _ => embed ((⨆ v, ⌜v ≤ 1⌝ * (cellLens r ↦ₐ v)) * (⨆ v, ⌜v ≤ 1⌝ * (cellLens s ↦ₐ v)) *
        R) := by
  rg_vcgen

omit [InfiniteSync C H] in
/-- Bumping a cell takes a step, its write. -/
@[rg_spec]
theorem incr_cell (r : IO.Ref ℕ) (n : ℕ) :
    ∀ R, Comp.FTripleS rgpFamily false (frameRely (lensFixed (cellLens r)) R)
      (lensMoves (cellLens r) Any) (embed ((cellLens r ↦ₐ n) * R)) (incr.gen r : Comp C Unit)
      (fun _ => true) fun _ => embed ((cellLens r ↦ₐ (n + 1)) * R) := by
  rg_vcgen

/-- Wait for a cell to be at most one, bumping two others in parallel at each round. -/
def bumpWhile (c a b : IO.Ref ℕ) : IO Unit := do
  while (← c.get) > 1 do
    let _ ← ioPar (incr a) (incr b)

rg_generalize bumpWhile over {m : Type → Type u} [Monad m] [MonadHeap ℕ m] [MonadPar m]

/-- Each iteration that continues steps only in the threads, whose specifications say they
step: so does the composition (`SepRG.fTripleS_par_sep`). -/
example (c a b : IO.Ref ℕ) (hab : a ≠ b) (n x y : ℕ) :
    ∀ R, Comp.RGPTriple (Set.diagonal H) Set.univ
      (embed ((cellLens c ↦ₐ n) * (cellLens a ↦ₐ x) * (cellLens b ↦ₐ y) * R))
      (bumpWhile.gen c a b : Comp C Unit)
      fun _ => embed ((⨆ v, ⌜v ≤ 1⌝ * (cellLens c ↦ₐ v)) * (⨆ v, cellLens a ↦ₐ v) *
        (⨆ v, cellLens b ↦ₐ v) * R) := by
  rg_vcgen [⟨fun _ => (⨆ v, cellLens c ↦ₐ v) * (⨆ v, cellLens a ↦ₐ v) * (⨆ v, cellLens b ↦ₐ v),
    fun _ => (⨆ v, ⌜v ≤ 1⌝ * (cellLens c ↦ₐ v)) * (⨆ v, cellLens a ↦ₐ v) *
      (⨆ v, cellLens b ↦ₐ v)⟩]

end Par

end PartialSLExample
