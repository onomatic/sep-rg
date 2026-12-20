import Mathlib.Data.Set.Finite.Basic
import SepRG.LensRG
import SepAlg.Ghost
import RGAlgebra.Heap

/-!
# Reference cells reached through lenses

A world reaches the cells of each type through lenses: their contents (`HasHeap`), and which are
allocated (`HasAlloc`). A world holding cells has a lens onto them (`HasCells`), and both come
through it: how the world lays them out is not said, so any data structure holding cells is a
world, by giving the lens. Products of worlds have one through either projection. A cell `r` is then
itself a lens, onto its contents (`cellLens r`), so the ownership of cells is the ownership of
lenses (`lensMoves`), and writing one is a write through its lens (`lensWrite`): guarantees follow
from `rg_guar`, and preconditions by substitution. Cells of different types are in different heaps,
so they cannot alias.

The operations of `MonadHeap` and `MonadAlloc` at programs: reading a cell reads the world;
writing or changing it is a padded step writing through its lens; changing it and returning a
value is one atomic step; and allocating is one step choosing a free cell, allocating it, and
initialising it. `IO.mkRef` is not modelled as an allocator, only as giving a free cell, and
aborting where none is free (`Comp.atomicRelAssert`: the check and the step are one, so the
environment cannot take the last free cell between them). Nothing about the runtime is
assumed, so a specification must show a free cell exists at each allocation. `IO.Ref α` is
opaque, so the logic cannot show there are infinitely many cells; that is a hypothesis
(`Infinite (IO.Ref α)`), under which a finite allocated set leaves a free cell
(`exists_free_of_finite`). An allocator proper would be a program over the heap, verified like
any other.
-/

namespace SepRG

-- References have no decidable equality, nor sets decidable membership: reasoning is classical.
set_option linter.style.openClassical false

open Optics SepAlg RGAlgebra Classical

/-! ### Lenses -/

/-- The whole state. -/
def idLens (σ : Type) : LawfulLens σ σ where
  get s := s
  set _ v := v
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

/-- The first component. -/
def fstLens (σ T : Type) : LawfulLens (σ × T) σ where
  get s := s.1
  set s v := (v, s.2)
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

/-- The second component. -/
def sndLens (σ T : Type) : LawfulLens (σ × T) T where
  get s := s.2
  set s v := (s.1, v)
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

@[simp] theorem idLens_get {σ : Type} (s : σ) : (idLens σ).get s = s := rfl
@[simp] theorem idLens_set {σ : Type} (s v : σ) : (idLens σ).set s v = v := rfl
@[simp] theorem fstLens_get {σ T : Type} (s : σ × T) : (fstLens σ T).get s = s.1 := rfl
@[simp] theorem fstLens_set {σ T : Type} (s : σ × T) (v : σ) : (fstLens σ T).set s v = (v, s.2) :=
  rfl
@[simp] theorem sndLens_get {σ T : Type} (s : σ × T) : (sndLens σ T).get s = s.2 := rfl
@[simp] theorem sndLens_set {σ T : Type} (s : σ × T) (v : T) : (sndLens σ T).set s v = (s.1, v) :=
  rfl
@[simp] theorem lensComp_get {σ T U : Type} (l : LawfulLens σ T) (m : LawfulLens T U) (s : σ) :
    (lensComp l m).get s = m.get (l.get s) := rfl
@[simp] theorem lensComp_set {σ T U : Type} (l : LawfulLens σ T) (m : LawfulLens T U) (s : σ)
    (v : U) : (lensComp l m).set s v = l.set s (m.set (l.get s) v) := rfl

/-! ### Worlds with cells -/

/-- Cells holding `α`: their contents, and which are allocated. -/
structure Cells (α : Type) where
  /-- What each cell holds. -/
  val : IO.Ref α → α
  /-- The cells allocated. -/
  alloc : Set (IO.Ref α)

/-- The contents of the cells. -/
def Cells.valLens (α : Type) : LawfulLens (Cells α) (IO.Ref α → α) where
  get h := h.val
  set h v := ⟨v, h.alloc⟩
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

/-- Which cells are allocated. -/
def Cells.allocLens (α : Type) : LawfulLens (Cells α) (Set (IO.Ref α)) where
  get h := h.alloc
  set h a := ⟨h.val, a⟩
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

@[simp] theorem Cells.valLens_get {α : Type} (h : Cells α) : (Cells.valLens α).get h = h.val :=
  rfl
@[simp] theorem Cells.valLens_set {α : Type} (h : Cells α) (v : IO.Ref α → α) :
    (Cells.valLens α).set h v = ⟨v, h.alloc⟩ := rfl
@[simp] theorem Cells.allocLens_get {α : Type} (h : Cells α) :
    (Cells.allocLens α).get h = h.alloc := rfl
@[simp] theorem Cells.allocLens_set {α : Type} (h : Cells α) (a : Set (IO.Ref α)) :
    (Cells.allocLens α).set h a = ⟨h.val, a⟩ := rfl

/-- A world reaching the contents of the cells holding `α`. -/
class HasHeap (W α : Type) where
  /-- The contents of the cells. -/
  heap : LawfulLens W (IO.Ref α → α)

/-- A world reaching which cells holding `α` are allocated, too, independently. -/
class HasAlloc (W α : Type) extends HasHeap W α where
  /-- Which cells are allocated. -/
  alloc : LawfulLens W (Set (IO.Ref α))
  /-- Writing contents leaves which cells are allocated. -/
  alloc_get_heap_set : ∀ w v, alloc.get (heap.set w v) = alloc.get w

/-- Cells are their own heap. -/
instance {α : Type} : HasHeap (IO.Ref α → α) α := ⟨idLens _⟩

/-- A world holding cells of `α`: a lens onto them, their contents and which are allocated. How
the world holds them is not said; a world is anything with such a lens. -/
class HasCells (W α : Type) where
  /-- The cells. -/
  cells : LawfulLens W (Cells α)

/-- Cells are their own world. -/
instance {α : Type} : HasCells (Cells α) α := ⟨idLens _⟩

/-- Worlds compose: the cells of a component, through the first projection. -/
instance {W₁ W₂ α : Type} [HasCells W₁ α] : HasCells (W₁ × W₂) α :=
  ⟨lensComp (fstLens W₁ W₂) HasCells.cells⟩

/-- Or through the second. -/
instance {W₁ W₂ α : Type} [HasCells W₂ α] : HasCells (W₁ × W₂) α :=
  ⟨lensComp (sndLens W₁ W₂) HasCells.cells⟩

/-- A world holding cells reaches their contents and which are allocated, through them. -/
instance {W α : Type} [HasCells W α] : HasAlloc W α where
  heap := lensComp HasCells.cells (Cells.valLens α)
  alloc := lensComp HasCells.cells (Cells.allocLens α)
  alloc_get_heap_set w v := by
    simp only [lensComp_get, lensComp_set, LawfulLens.get_set, Cells.valLens_set,
      Cells.allocLens_get]

/-! The worlds' lenses, computed. -/

section Worlds

variable {α W₁ W₂ : Type}

@[simp] theorem heap_get_fun (w : IO.Ref α → α) : (HasHeap.heap.get w : IO.Ref α → α) = w := rfl
@[simp] theorem heap_set_fun (w v : IO.Ref α → α) : (HasHeap.heap.set w v : IO.Ref α → α) = v :=
  rfl
@[simp] theorem heap_get_cells (h : Cells α) : (HasHeap.heap.get h : IO.Ref α → α) = h.val := rfl
@[simp] theorem heap_set_cells (h : Cells α) (v : IO.Ref α → α) :
    (HasHeap.heap.set h v : Cells α) = ⟨v, h.alloc⟩ := rfl
@[simp] theorem alloc_get_cells (h : Cells α) : (HasAlloc.alloc.get h : Set (IO.Ref α)) = h.alloc :=
  rfl
@[simp] theorem alloc_set_cells (h : Cells α) (a : Set (IO.Ref α)) :
    (HasAlloc.alloc.set h a : Cells α) = ⟨h.val, a⟩ := rfl

section Fst

variable [HasCells W₁ α]

@[simp] theorem heap_get_fst (w : W₁ × W₂) :
    (HasHeap.heap.get w : IO.Ref α → α) = HasHeap.heap.get w.1 := rfl
@[simp] theorem heap_set_fst (w : W₁ × W₂) (v : IO.Ref α → α) :
    (HasHeap.heap.set w v : W₁ × W₂) = (HasHeap.heap.set w.1 v, w.2) := rfl
@[simp] theorem alloc_get_fst (w : W₁ × W₂) :
    (HasAlloc.alloc.get w : Set (IO.Ref α)) = HasAlloc.alloc.get w.1 := rfl
@[simp] theorem alloc_set_fst (w : W₁ × W₂) (a : Set (IO.Ref α)) :
    (HasAlloc.alloc.set w a : W₁ × W₂) = (HasAlloc.alloc.set w.1 a, w.2) := rfl

end Fst

section Snd

variable [HasCells W₂ α]

@[simp] theorem heap_get_snd (w : W₁ × W₂) :
    (HasHeap.heap.get w : IO.Ref α → α) = HasHeap.heap.get w.2 := rfl
@[simp] theorem heap_set_snd (w : W₁ × W₂) (v : IO.Ref α → α) :
    (HasHeap.heap.set w v : W₁ × W₂) = (w.1, HasHeap.heap.set w.2 v) := rfl
@[simp] theorem alloc_get_snd (w : W₁ × W₂) :
    (HasAlloc.alloc.get w : Set (IO.Ref α)) = HasAlloc.alloc.get w.2 := rfl
@[simp] theorem alloc_set_snd (w : W₁ × W₂) (a : Set (IO.Ref α)) :
    (HasAlloc.alloc.set w a : W₁ × W₂) = (w.1, HasAlloc.alloc.set w.2 a) := rfl

end Snd

end Worlds

/-- The lens onto cell `r`. -/
noncomputable def cellLens {W α : Type} [HasHeap W α] (r : IO.Ref α) : LawfulLens W α :=
  lensComp HasHeap.heap (funLens r)

@[simp] theorem cellLens_get {W α : Type} [HasHeap W α] (r : IO.Ref α) (w : W) :
    (cellLens r).get w = (HasHeap.heap.get w : IO.Ref α → α) r := rfl

@[simp] theorem cellLens_set {W α : Type} [HasHeap W α] (r : IO.Ref α) (w : W) (v : α) :
    (cellLens r).set w v = HasHeap.heap.set w (Function.update (HasHeap.heap.get w) r v) := rfl

/-! ### Owning cells -/

/-- The focus of `l` stays: what a thread relies on to keep what it owns. -/
def lensFixed {σ a : Type} (l : LawfulLens σ a) : Set (σ × σ) := {x | l.get x.2 = l.get x.1}

instance {σ a : Type} (l : LawfulLens σ a) : SetRel.IsRefl (lensFixed l) := ⟨fun _ => rfl⟩

instance {σ a : Type} (l : LawfulLens σ a) : SetRel.IsTrans (lensFixed l) :=
  ⟨fun _ _ _ (h : _ = _) (h' : _ = _) => show _ = _ from h'.trans h⟩

/-! ### Through any setter

A write through any setter (`SepAlg.Setter`: a lens, a prism, a lens followed by a prism)
applies a function to its focus (`setterWrite`); through a lens it is `lensWrite`. The
environment that keeps a setter's focus leaves every fact "the focus is `v`" it finds
(`setterFixed`); for a lens, fixing the focus does (`lensFixed_subset_setterFixed`). Writes
through a setter independent of `o` keep `o`'s focus (`setterWrite_subset_setterFixed`):
through the two cases of a sum, say, each a no-op in the other case. -/

section Setter

variable {σ a b O O' : Type} [ToSetter O σ a] [ToSetter O' σ b]

/-- Writing a function of the focus, through a setter. -/
def setterWrite (o : O) (f : a → a) : Set (σ × σ) := {x | x.2 = (toSetter o).over f x.1}

/-- The environment keeping the focus of `o`: where the focus is `v`, it stays `v`. -/
def setterFixed (o : O) : Set (σ × σ) :=
  {x | ∀ v, LensRes.setTo o v x.1 = x.1 → LensRes.setTo o v x.2 = x.2}

instance (o : O) : SetRel.IsRefl (setterFixed o) := ⟨fun _ _ h => h⟩

instance (o : O) : SetRel.IsTrans (setterFixed o) := ⟨fun _ _ _ h₁ h₂ v h => h₂ v (h₁ v h)⟩

/-- Through a lens, a write is a write through its setter. -/
theorem lensWrite_eq_setterWrite (l : LawfulLens σ a) (f : a → a) :
    lensWrite l f = setterWrite l f := rfl

/-- Fixing a lens's focus keeps it. -/
theorem lensFixed_subset_setterFixed (l : LawfulLens σ a) : lensFixed l ⊆ setterFixed l :=
  fun x hx v h => by
    change l.set x.1 v = x.1 at h
    change l.set x.2 v = x.2
    have hv : l.get x.1 = v := by rw [← h, l.get_set]
    rw [← hv, ← (show l.get x.2 = l.get x.1 from hx), l.set_get]

/-- Writes through a setter independent of `o` keep `o`'s focus. -/
theorem setterWrite_subset_setterFixed {o : O} {o' : O'} (h : LensRes.Independent o o')
    {f : b → b} : setterWrite o' f ⊆ setterFixed o := fun x hx v hv => by
  change x.2 = (toSetter o').over f x.1 at hx
  rw [hx]
  change (toSetter o).over (fun _ => v) ((toSetter o').over f x.1) = _
  rw [(h (fun _ => v) f).eq]
  exact congrArg _ hv

/-- Not moving keeps any focus. -/
theorem diagonal_subset_setterFixed (o : O) : Set.diagonal σ ⊆ setterFixed o := by
  rintro ⟨s, t⟩ (rfl : s = t) v h
  exact h

end Setter

/-- Moving one cell leaves another fixed: distinct cells are independent lenses. -/
theorem cell_moves_fixes {W α : Type} [HasHeap W α] {r s : IO.Ref α} (h : r ≠ s)
    {ρ : α → α → Prop} :
    Set.diagonal W ∪ lensMoves (cellLens s) ρ ⊆ lensFixed (cellLens r) := by
  rintro ⟨a, b⟩ (hd | ⟨v, -, hv⟩)
  · obtain rfl : a = b := hd
    rfl
  · change b = (cellLens s).set a v at hv
    change (cellLens r).get b = (cellLens r).get a
    rw [hv]
    simp [Function.update_of_ne h]

/-- Moving the focus of a lens fixes the focus of any lens independent of it. -/
theorem lensMoves_subset_lensFixed {σ a b : Type} {l : LawfulLens σ a} {m : LawfulLens σ b}
    (h : LensRes.Independent l m) (ρ : b → b → Prop) : lensMoves m ρ ⊆ lensFixed l := by
  rintro ⟨s, t⟩ ⟨v, -, (ht : t = m.set s v)⟩
  have hc := h (fun _ => l.get s) (fun _ => v) s
  simp only [toSetter_lens_over, Lens.over, l.set_get] at hc
  change l.get t = l.get s
  rw [ht, ← hc, l.get_set]

/-- The rely conditions of threads owning distinct cells: one's moves fix the other's cell. -/
macro_rules
  | `(tactic| rg_side) =>
    `(tactic| first
      | exact SepRG.cell_moves_fixes ‹_›
      | exact SepRG.cell_moves_fixes (Ne.symm ‹_›))

/-- With infinitely many cells, a finite allocated set leaves a free one. -/
theorem exists_free_of_finite {α : Type} [Infinite (IO.Ref α)] {A : Set (IO.Ref α)}
    (h : A.Finite) : ∃ r, r ∉ A :=
  Set.Finite.exists_notMem h

/-! ### At programs -/

section Comp

variable {C : Type*} [RelyGuaranteeAlgebra C] {W α : Type} [Tests C (Set W)] [SyncSteps C W]

/-- The operations on cells, at programs: reads, writes through the cell's lens, and an atomic
step for changing and returning. -/
noncomputable instance Comp.instMonadHeap [HasHeap W α] : MonadHeap α (Comp C) where
  get r := Comp.read (cellLens r).get
  set r a := Comp.pstep (lensWrite (cellLens r) fun _ => a)
  modify r f := Comp.pstep (lensWrite (cellLens r) f)
  modifyGet r f := Comp.atomic fun w =>
    ((f ((cellLens r).get w)).1, (cellLens r).set w (f ((cellLens r).get w)).2)

/-- Allocation, at programs: a free cell chosen, allocated, and initialised, once the
environment has had its steps; abort if none is free. -/
noncomputable instance Comp.instMonadAlloc [HasAlloc W α] : MonadAlloc α (Comp C) where
  alloc a := Comp.atomicRelAssert {w | ∃ r : IO.Ref α, r ∉ HasAlloc.alloc.get w} fun r =>
    {x | r ∉ HasAlloc.alloc.get x.1 ∧
      x.2 = HasAlloc.alloc.set ((cellLens r).set x.1 a) (insert r (HasAlloc.alloc.get x.1))}

@[rg_unfold] theorem Comp.monadHeap_get [HasHeap W α] (r : IO.Ref α) :
    (MonadHeap.get r : Comp C α) = Comp.read (cellLens (W := W) r).get := rfl

@[rg_unfold] theorem Comp.monadHeap_set [HasHeap W α] (r : IO.Ref α) (a : α) :
    (MonadHeap.set r a : Comp C Unit) = Comp.pstep (lensWrite (cellLens (W := W) r) fun _ => a) :=
  rfl

@[rg_unfold] theorem Comp.monadHeap_modify [HasHeap W α] (r : IO.Ref α) (f : α → α) :
    (MonadHeap.modify r f : Comp C Unit) = Comp.pstep (lensWrite (cellLens (W := W) r) f) := rfl

@[rg_unfold] theorem Comp.monadHeap_modifyGet [HasHeap W α] {β : Type} (r : IO.Ref α)
    (f : α → β × α) : (MonadHeap.modifyGet r f : Comp C β) = Comp.atomic fun w : W =>
      ((f ((cellLens r).get w)).1, (cellLens r).set w (f ((cellLens r).get w)).2) := rfl

@[rg_unfold] theorem Comp.monadAlloc_alloc [HasAlloc W α] (a : α) :
    (MonadAlloc.alloc a : Comp C (IO.Ref α)) =
      Comp.atomicRelAssert {w | ∃ r : IO.Ref α, r ∉ HasAlloc.alloc.get w} fun r =>
      {x : W × W | r ∉ HasAlloc.alloc.get x.1 ∧
        x.2 = HasAlloc.alloc.set ((cellLens r).set x.1 a) (insert r (HasAlloc.alloc.get x.1))} :=
  rfl

end Comp

end SepRG
