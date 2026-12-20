import SepRGTest.Heap
import SepRG.SLWp
import SepRG.SLAlloc

/-!
# Separation-logic specifications, backwards

`moveInto r s` from `Heap.lean`, specified in separation logic: from `r ↦ n ∗ s ↦ m`, it ends in
`r ↦ 0 ∗ s ↦ n + m` returning `n + m`, for every frame. The specification is a family of
ordinary triples, one for each frame `R` (the module `SepRG.SLTriple`), and `rg_vcgen` computes
the precondition backwards from the postcondition (`SepRG.SLWp`): a write
`l ↦ v ∗ (l ↦ f v -∗ Y)`, a read `l ↦ v ∗ (l ↦ v -∗ W)`, a call `P ∗ (∀ b, Q b -∗ Y b)`, the
frame always a wand (under interference, the stable wand, `SepRG.stableWand`). What is left is
one entailment from the specification's precondition, closed by cancelling points-to and
introducing wands. The separating conjunction says the cells are distinct, so no hypothesis
does.

A program calling `moveInto` uses its specification (`@[rg_spec]`), the rest of its state
the wand's: the frame rule of a call is the specification's being a family.

Under interference the member at a frame relies on the environment keeping it
(`SepRG.frameRely`; `bump`, `bumpTwo`), and two threads with specifications run in parallel
from their preconditions separated (`SepRG.fTripleS_par_sep`, `bumpPar`). The frames of steps
are then stable wands: the largest stable frame below the wand, entailed by a local part beside
the given frame.
-/

-- References have no decidable equality, nor sets decidable membership: reasoning is classical.
set_option linter.style.openClassical false

open RGAlgebra SeqAlgebra RelyGuaranteeAlgebra SepRG SepAlg PointedResource Classical
open HeapExample (moveInto twoCells mixed H)

namespace HeapSLExample

variable {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set H)] [SyncSteps C H]

/-- No interference, any changes. -/
abbrev Seq : Set (H × H) × Set (H × H) := (Set.diagonal H, Set.univ)

@[rg_spec]
theorem moveInto_sl (r s : IO.Ref ℕ) (n m : ℕ) :
    ∀ R, Comp.RGTriple Seq.1 Seq.2 (embed ((cellLens r ↦ₐ n) * (cellLens s ↦ₐ m) * R))
      (moveInto.gen r s : Comp C ℕ)
      fun k => embed (⌜k = n + m⌝ * ((cellLens r ↦ₐ 0) * (cellLens s ↦ₐ (n + m))) * R) := by
  rg_vcgen

/-- Swap two cells. -/
def swap (r s : IO.Ref ℕ) : IO Unit := do
  let a ← r.get
  let b ← s.get
  r.set b
  s.set a

rg_generalize swap over {m : Type → Type u} [Monad m] [MonadHeap ℕ m]

example (r s : IO.Ref ℕ) (a b : ℕ) :
    ∀ R, Comp.RGTriple Seq.1 Seq.2 (embed ((cellLens r ↦ₐ a) * (cellLens s ↦ₐ b) * R))
      (swap.gen r s : Comp C Unit) fun _ => embed ((cellLens r ↦ₐ b) * (cellLens s ↦ₐ a) * R) := by
  rg_vcgen

/-- Not every entailment is closed: here the postcondition forgets a value, which the tactic
leaves. -/
example (r s : IO.Ref ℕ) (a b : ℕ) :
    ∀ R, Comp.RGTriple Seq.1 Seq.2 (embed ((cellLens r ↦ₐ a) * (cellLens s ↦ₐ b) * R))
      (swap.gen r s : Comp C Unit)
      fun _ => embed (((cellLens r ↦ₐ b) * ⨆ v, (cellLens s ↦ₐ v)) * R) := by
  rg_vcgen

/-- Move `r` into `s`, then `s` into `t`. -/
def moveTwice (r s t : IO.Ref ℕ) : IO ℕ := do
  let a ← moveInto r s
  let b ← moveInto s t
  return a + b

rg_generalize moveTwice over {m : Type → Type u} [Monad m] [MonadHeap ℕ m]

/-- Each call by `moveInto`'s specification, the third cell its frame, then the second's. -/
example (r s t : IO.Ref ℕ) (n m k : ℕ) :
    ∀ R, Comp.RGTriple Seq.1 Seq.2
      (embed ((cellLens r ↦ₐ n) * (cellLens s ↦ₐ m) * (cellLens t ↦ₐ k) * R))
      (moveTwice.gen r s t : Comp C ℕ) fun x => embed (⌜x = (n + m) + (n + m + k)⌝ *
        ((cellLens r ↦ₐ 0) * (cellLens s ↦ₐ 0) * (cellLens t ↦ₐ (n + m + k))) * R) := by
  rg_vcgen

/-! ### Under interference

A thread owning a cell relies on the environment fixing it, and may change anything else. The
specification's member at a frame relies on the environment also keeping the frame
(`SepRG.frameRely r R`): the parts of the state the environment does not touch. -/

/-- Bump a cell. -/
def bump (r : IO.Ref ℕ) : IO Unit := r.modify (· + 1)

rg_generalize bump over {m : Type → Type u} [Monad m] [MonadHeap ℕ m]

/-- Bumping a cell the environment fixes, and only increasing it. -/
@[rg_spec]
theorem bump_sl (r : IO.Ref ℕ) (n : ℕ) :
    ∀ R, Comp.RGTriple (frameRely (lensFixed (cellLens r)) R) (lensMoves (cellLens r) (· ≤ ·))
      (embed ((cellLens r ↦ₐ n) * R)) (bump.gen r : Comp C Unit)
      fun _ => embed ((cellLens r ↦ₐ (n + 1)) * R) := by
  rg_vcgen

/-- A relational specification of `bump`, from its separation-logic one: `rg_vcgen` takes the
family over the value and the frame (`SepRG.le_wp_of_frames`), which are chosen per state;
here the value is the cell's, and the frame `⊤`. -/
example (r : IO.Ref ℕ) : (bump.gen r : Comp C Unit) ≤
    Comp.spec fun _ => rgt (lensFixed (cellLens r)) (lensMoves (cellLens r) (· ≤ ·))
      {x : H × H | x.2 r = x.1 r + 1} := by
  rg_vcgen
  exact fun s => ⟨s r, ⊤, stableFrame_top, mem_embed_pt_sep_top.mpr rfl,
    fun _ hy => mem_embed_pt_sep_top.mp hy⟩

/-- Bump two cells. -/
def bumpTwo (r t : IO.Ref ℕ) : IO Unit := do
  bump r
  bump t

rg_generalize bumpTwo over {m : Type → Type u} [Monad m] [MonadHeap ℕ m]

/-- Each call by `bump`'s specification: the environment fixes both cells, so within the
callee's rely, and the other cell, which it fixes, is a stable frame. -/
example (r t : IO.Ref ℕ) (n k : ℕ) :
    ∀ R, Comp.RGTriple (frameRely (lensFixed (cellLens r) ∩ lensFixed (cellLens t)) R)
      (lensMoves (cellLens r) (· ≤ ·) ∪ lensMoves (cellLens t) (· ≤ ·))
      (embed ((cellLens r ↦ₐ n) * (cellLens t ↦ₐ k) * R)) (bumpTwo.gen r t : Comp C Unit)
      fun _ => embed ((cellLens r ↦ₐ (n + 1)) * (cellLens t ↦ₐ (k + 1)) * R) := by
  rg_vcgen

/-! ### In parallel

Two threads, each bumping its own cell, from the cells separated. Each thread's specification
relies on its cell being fixed, which the other's moves do when the cells differ; when they do
not, the precondition describes no state. -/

/-- Bump two cells in parallel. -/
def bumpPar (r s : IO.Ref ℕ) : IO Unit := do
  let _ ← ioPar (bump r) (bump s)

rg_generalize bumpPar over {m : Type → Type u} [Monad m] [MonadHeap ℕ m] [MonadPar m]

section Par

variable [InfiniteSync C H]

example (r s : IO.Ref ℕ) (n m : ℕ) :
    ∀ R, Comp.RGTriple Seq.1 Seq.2 (embed ((cellLens r ↦ₐ n) * (cellLens s ↦ₐ m) * R))
      (bumpPar.gen r s : Comp C Unit)
      fun _ => embed ((cellLens r ↦ₐ (n + 1)) * (cellLens s ↦ₐ (m + 1)) * R) := by
  rg_vcgen

end Par

/-! ### Creating objects

There is one memory, and each type is laid out in it (`SepRG.RefLayout`), how is not said.
Creating an object splits a free region off the one pool (`SepRG.create_sl`), which owns every
free address, so no frame can claim the region taken, and objects of every type come from it. -/

section Alloc

variable {Addr V : Type} [RefLayout ℕ Addr V] [RefLayout Bool Addr V]
variable {D : Type*} [RelyGuaranteeAlgebra D] [Tests D (Set (Mem Addr V))]
  [SyncSteps D (Mem Addr V)]

/-- Two objects, each from the pool, then a write and two reads: it returns 13. -/
example (A : Set Addr) :
    ∀ R, Comp.RGTriple (Set.diagonal (Mem Addr V)) Set.univ (embed (Pool A * R))
      (twoCells.gen : Comp D ℕ) fun n => embed (⌜n = 13⌝ * ⊤ * R) := by
  rg_vcgen

/-- Copy a cell into a new one. -/
def copy (r : IO.Ref ℕ) : IO ℕ := do
  let s ← IO.mkRef 0
  s.set (← r.get)
  s.get

rg_generalize copy over {m : Type → Type u} [Monad m] [MonadHeap ℕ m] [MonadAlloc ℕ m]

/-- The object given is beside the pool, so it is not where the new one goes: no hypothesis
says so. -/
example (A : Set Addr) (r : IO.Ref ℕ) (n : ℕ) :
    ∀ R, Comp.RGTriple (Set.diagonal (Mem Addr V)) Set.univ (embed (Pool A * (refLens r ↦ₐ n) * R))
      (copy.gen r : Comp D ℕ) fun k => embed (⌜k = n⌝ * ((refLens r ↦ₐ n) * ⊤) * R) := by
  rg_vcgen

/-- Objects of two types, from the one pool. -/
example (A : Set Addr) :
    ∀ R, Comp.RGTriple (Set.diagonal (Mem Addr V)) Set.univ (embed (Pool A * R))
      (mixed.gen : Comp D ℕ) fun n => embed (⌜n = 6⌝ * ⊤ * R) := by
  rg_vcgen

end Alloc

/-! ### Loops

A loop's invariant describes what the loop touches; the rest of the precondition is a frame for
every iteration. For a `for` loop over a list it is indexed by what is left of the list and the
accumulator (`rg_vcgen [I]`); a `while` loop's annotation gives an invariant, what the loop
exits with, and a variant on the accumulator (`SepRG.WhileInv`), or, when its progress is in
the state, an invariant indexed by a bound that each iteration lowers (`SepRG.WhileBound`).
What is left is arithmetic, cell by cell. -/

section Loops

variable {Addr V : Type} [RefLayout ℕ Addr V]
variable {D : Type*} [RelyGuaranteeAlgebra D] [Tests D (Set (Mem Addr V))]
  [SyncSteps D (Mem Addr V)]

/-- Add up a list into a cell. -/
def sumInto (r : IO.Ref ℕ) (L : List ℕ) : IO Unit := do
  for x in L do
    r.modify (· + x)

rg_generalize sumInto over {m : Type → Type u} [Monad m] [MonadHeap ℕ m]

/-- The cell holds what it held, and the sum of the list so far. -/
example (r : IO.Ref ℕ) (L : List ℕ) (n : ℕ) :
    ∀ R, Comp.RGTriple (Set.diagonal (Mem Addr V)) Set.univ (embed ((refLens r ↦ₐ n) * R))
      (sumInto.gen r L : Comp D Unit) fun _ => embed ((refLens r ↦ₐ (n + L.sum)) * R) := by
  rg_vcgen [fun rest _ => refLens r ↦ₐ (n + L.sum - rest.sum)]
  -- What each iteration adds: the list is what is done, the element, and the rest.
  subst hsplit
  simp [List.sum_append]
  omega

/-- Bump a cell `k` times. -/
def bumpN (r : IO.Ref ℕ) (k : ℕ) : IO Unit := do
  let mut i := k
  while i > 0 do
    r.modify (· + 1)
    i := i - 1

rg_generalize bumpN over {m : Type → Type u} [Monad m] [MonadHeap ℕ m]

/-- With the count left as the variant, and the invariant that the cell has gone up by the
count done. -/
example (r : IO.Ref ℕ) (k n : ℕ) :
    ∀ R, Comp.RGTriple (Set.diagonal (Mem Addr V)) Set.univ (embed ((refLens r ↦ₐ n) * R))
      (bumpN.gen r k : Comp D Unit) fun _ => embed ((refLens r ↦ₐ (n + k)) * R) := by
  rg_vcgen [⟨fun i => ⌜i ≤ k⌝ * (refLens r ↦ₐ (n + k - i)), fun _ => refLens r ↦ₐ (n + k),
    fun i => i⟩]

/-- Count a cell down to zero: the loop's progress is in the cell, not in a local. -/
def drain (r : IO.Ref ℕ) : IO Unit := do
  while (← r.get) > 0 do
    r.modify (· - 1)

rg_generalize drain over {m : Type → Type u} [Monad m] [MonadHeap ℕ m]

/-- The invariant indexed by a bound, the cell's value (`SepRG.WhileBound`): each iteration that
continues lands at a smaller one. -/
example (r : IO.Ref ℕ) (n : ℕ) :
    ∀ R, Comp.RGTriple (Set.diagonal (Mem Addr V)) Set.univ (embed ((refLens r ↦ₐ n) * R))
      (drain.gen r : Comp D Unit) fun _ => embed ((refLens r ↦ₐ 0) * R) := by
  rg_vcgen [⟨fun k _ => refLens r ↦ₐ k, fun _ => refLens r ↦ₐ 0⟩]

/-- Under interference: the environment fixes the cell and may change anything else, and the
loop only lowers it. -/
example (r : IO.Ref ℕ) (n : ℕ) :
    ∀ R, Comp.RGTriple (frameRely (lensFixed (refLens r)) R) (lensMoves (refLens r) (· ≥ ·))
      (embed ((refLens r ↦ₐ n) * R)) (drain.gen r : Comp D Unit)
      fun _ => embed ((refLens r ↦ₐ 0) * R) := by
  rg_vcgen [⟨fun k _ => refLens r ↦ₐ k, fun _ => refLens r ↦ₐ 0⟩]

/-! ### Without a separation-logic rule

Where there is no separation-logic rule, the precondition is the exact relational one, pulled
back to an assertion; the entailment turns it back by the adjunction and leaves it to the
relational engine, and the rest of the program has already been done in separation logic. -/

/-- Fetch and add, atomically. -/
def fetchAdd (r : IO.Ref ℕ) : IO ℕ := r.modifyGet fun x => (x, x + 1)

rg_generalize fetchAdd over {m : Type → Type u} [Monad m] [MonadHeap ℕ m]

/-- An atomic update has no separation-logic rule here: its residual, proved by the small axiom
on states. -/
example (r : IO.Ref ℕ) (n : ℕ) :
    ∀ R, Comp.RGTriple (Set.diagonal (Mem Addr V)) Set.univ (embed ((refLens r ↦ₐ n) * R))
      (fetchAdd.gen r : Comp D ℕ) fun k => embed (⌜k = n⌝ * (refLens r ↦ₐ (n + 1)) * R) := by
  rg_vcgen
  rintro _ rfl a y hy y₁ hy₁ z hz
  have e₁ : _ = y := hrely hy
  have e₂ : y₁ = z := hrely hz
  dsimp only at e₁
  subst e₁ e₂
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hy₁
  rw [get_of_mem_embed_pt hs, pureA_sep_of rfl]
  exact mem_embed_set hs _

/-- A procedure known only by its relational specification: it doubles the cell, and changes
nothing else. -/
noncomputable def double (r : IO.Ref ℕ) : Comp D Unit :=
  Comp.spec fun _ => rgt (Set.diagonal (Mem Addr V)) Set.univ
    {x | x.2 = (refLens r).set x.1 (2 * (refLens r).get x.1)}

/-- Calling it, then reading: the relational specification's residual. -/
example (r : IO.Ref ℕ) (n : ℕ) :
    ∀ R, Comp.RGTriple (Set.diagonal (Mem Addr V)) Set.univ (embed ((refLens r ↦ₐ n) * R))
      (do double (D := D) r; Comp.read (refLens (W := Mem Addr V) r).get)
      fun k => embed (⌜k = 2 * n⌝ * (refLens r ↦ₐ (2 * n)) * R) := by
  rg_vcgen
  -- After the call, the value read is the cell's, chosen per state.
  rintro _ rfl _ rfl
  rw [get_of_mem_embed_pt hs, PointedResource.embed_gc.l_iSup]
  refine Set.mem_iUnion.mpr
    ⟨2 * n, PointedResource.embed_mono (sep_mono_right ?_) (mem_embed_set hs _)⟩
  exact wand_intro (by rw [pureA_sep_of rfl])

end Loops

/-- The relational form gives the family. -/
example (r s : IO.Ref ℕ) (n m : ℕ)
    (h : (moveInto.gen r s : Comp C ℕ) ≤ Comp.spec fun k => atspec
      (slRel ((cellLens r ↦ₐ n) * (cellLens s ↦ₐ m))
        (⌜k = n + m⌝ * ((cellLens r ↦ₐ 0) * (cellLens s ↦ₐ (n + m)))))) :
    ∀ R, Comp.RGTriple (Set.diagonal H) Set.univ (embed ((cellLens r ↦ₐ n) * (cellLens s ↦ₐ m) * R))
      (moveInto.gen r s : Comp C ℕ)
      fun k => embed (⌜k = n + m⌝ * ((cellLens r ↦ₐ 0) * (cellLens s ↦ₐ (n + m))) * R) :=
  fun R => by
    simpa only [frameRely_of_subset_diagonal subset_rfl] using rgTriple_frames_of_le_spec h R

end HeapSLExample
