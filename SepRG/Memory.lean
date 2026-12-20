import SepRG.Cells

/-!
# One memory, and data laid out in it

A program at a certain level of abstraction asks for a value of a type; compiled, the value is
laid out in memory. Here there is one memory: what each address holds, and which addresses are
allocated (`Mem`). A data type has a layout (`Layout`): for each base address, the addresses an
object there occupies, and the object as a lens on their contents. How the type is laid out is
not otherwise said: padding, encodings and so on are the layout's business, and nothing depends
on them. A layout also says there is room: beside finitely many allocated addresses, some base
address has its object clear of them.

Typed references are base addresses (`RefLayout`): for each type, references correspond to
addresses, and the type has a layout. That is an assumption about the runtime, as `IO.Ref α` is
opaque. A reference is then a lens onto its object (`refLens`), so reading and writing it are
reads and writes through a lens, as for cells, and creating one is one step choosing a base
address whose object is clear of the allocated addresses, allocating its addresses, and writing
the object; abort if there is none.

All types share the one memory, so there is one pool of free addresses (`SepRG.SLAlloc`).
Objects of different types are distinct by separation, as objects of one type are.
-/

namespace SepRG

open Optics RGAlgebra SepAlg

-- References have no decidable equality, nor sets decidable membership: reasoning is classical.
set_option linter.style.openClassical false

open Classical

variable {Addr V : Type}

/-- The contents of a set of addresses. -/
noncomputable def restrictLens (R : Set Addr) : LawfulLens (Addr → V) (R → V) where
  get f d := f d.1
  set f g d := if h : d ∈ R then g ⟨d, h⟩ else f d
  get_set f g := funext fun d => dite_eq_left_of_eq_true (eq_true d.2)
  set_get f := funext fun d => by by_cases h : d ∈ R <;> simp [h]
  set_set f g g' := funext fun d => by by_cases h : d ∈ R <;> simp [h]

@[simp] theorem restrictLens_get (R : Set Addr) (f : Addr → V) :
    (restrictLens R).get f = fun d => f d.1 := rfl

@[simp] theorem restrictLens_set (R : Set Addr) (f : Addr → V) (g : R → V) :
    (restrictLens R).set f g = fun d => if h : d ∈ R then g ⟨d, h⟩ else f d := rfl

/-- Memory: what each address holds, and which addresses are allocated. -/
structure Mem (Addr V : Type) where
  /-- What each address holds. -/
  val : Addr → V
  /-- The addresses allocated. -/
  alloc : Set Addr

/-- The contents of memory. -/
def Mem.valLens (Addr V : Type) : LawfulLens (Mem Addr V) (Addr → V) where
  get m := m.val
  set m v := ⟨v, m.alloc⟩
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

/-- Which addresses are allocated. -/
def Mem.allocLens (Addr V : Type) : LawfulLens (Mem Addr V) (Set Addr) where
  get m := m.alloc
  set m a := ⟨m.val, a⟩
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

@[simp] theorem Mem.valLens_get (m : Mem Addr V) : (Mem.valLens Addr V).get m = m.val := rfl
@[simp] theorem Mem.valLens_set (m : Mem Addr V) (v : Addr → V) :
    (Mem.valLens Addr V).set m v = ⟨v, m.alloc⟩ := rfl
@[simp] theorem Mem.allocLens_get (m : Mem Addr V) : (Mem.allocLens Addr V).get m = m.alloc :=
  rfl
@[simp] theorem Mem.allocLens_set (m : Mem Addr V) (a : Set Addr) :
    (Mem.allocLens Addr V).set m a = ⟨m.val, a⟩ := rfl

/-- The contents of a region of memory. -/
noncomputable def regionLens (R : Set Addr) : LawfulLens (Mem Addr V) (R → V) :=
  lensComp (Mem.valLens Addr V) (restrictLens R)

/-- A data type laid out in memory: the addresses an object at each base address occupies,
finitely many, and the object as a lens on their contents; and room, beside finitely many
allocated addresses, for an object clear of them. -/
structure Layout (Addr V T : Type) where
  /-- The addresses an object at `a` occupies. -/
  region : Addr → Set Addr
  region_finite : ∀ a, (region a).Finite
  /-- The object at `a`, from the contents of its region. -/
  view : (a : Addr) → LawfulLens (region a → V) T
  /-- Beside finitely many addresses, an object clear of them. -/
  fits : ∀ A : Set Addr, A.Finite → ∃ a, Disjoint (region a) A

/-- The object at `a`. -/
noncomputable def objLens {T : Type} (L : Layout Addr V T) (a : Addr) : LawfulLens (Mem Addr V) T :=
  lensComp (regionLens (L.region a)) (L.view a)

/-- A world holding a memory: a lens onto it, however the world holds it. -/
class HasMem (W : Type) (Addr V : outParam Type) where
  /-- The memory. -/
  mem : LawfulLens W (Mem Addr V)

instance : HasMem (Mem Addr V) Addr V := ⟨idLens _⟩

/-- References to `α` are base addresses, and `α` is laid out in memory. -/
class RefLayout (α : Type) (Addr V : outParam Type) where
  /-- The base address of each reference. -/
  addr : IO.Ref α ≃ Addr
  /-- How `α` is laid out. -/
  layout : Layout Addr V α

variable {W α : Type} [HasMem W Addr V] [RefLayout α Addr V]

/-- The region a reference's object occupies. -/
def refRegion (r : IO.Ref α) : Set Addr :=
  (RefLayout.layout (α := α)).region (RefLayout.addr r)

/-- A reference, as a lens onto its object. -/
noncomputable def refLens (r : IO.Ref α) : LawfulLens W α :=
  lensComp HasMem.mem (objLens (RefLayout.layout (α := α)) (RefLayout.addr r))

/-- Which addresses are allocated, in the world. -/
noncomputable def memAlloc (w : W) : Set Addr := (HasMem.mem.get w).alloc

/-- Allocating a region, in the world. -/
noncomputable def allocLensW : LawfulLens W (Set Addr) :=
  lensComp HasMem.mem (Mem.allocLens Addr V)

/-! ### At programs -/

section Comp

variable {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set W)] [SyncSteps C W]

/-- Reading and writing a reference, at programs: through its lens. -/
noncomputable instance Comp.instMonadHeapMem : MonadHeap α (Comp C) where
  get r := Comp.read (refLens (W := W) r).get
  set r a := Comp.pstep (lensWrite (refLens (W := W) r) fun _ => a)
  modify r f := Comp.pstep (lensWrite (refLens (W := W) r) f)
  modifyGet r f := Comp.atomic fun w : W =>
    ((f ((refLens r).get w)).1, (refLens r).set w (f ((refLens r).get w)).2)

/-- Creating an object, at programs: once the environment has had its steps, a reference whose
object is clear of the allocated addresses, its region allocated and the object written; abort
if there is none. -/
noncomputable instance Comp.instMonadAllocMem : MonadAlloc α (Comp C) where
  alloc v := Comp.atomicRelAssert {w : W | ∃ r : IO.Ref α, Disjoint (refRegion r) (memAlloc w)}
    fun r => {x | Disjoint (refRegion r) (memAlloc x.1) ∧
      x.2 = allocLensW.set ((refLens r).set x.1 v) (memAlloc x.1 ∪ refRegion r)}

@[rg_unfold] theorem Comp.monadHeapMem_get (r : IO.Ref α) :
    (MonadHeap.get r : Comp C α) = Comp.read (refLens (W := W) r).get := rfl

@[rg_unfold] theorem Comp.monadHeapMem_set (r : IO.Ref α) (a : α) :
    (MonadHeap.set r a : Comp C Unit) = Comp.pstep (lensWrite (refLens (W := W) r) fun _ => a) :=
  rfl

@[rg_unfold] theorem Comp.monadHeapMem_modify (r : IO.Ref α) (f : α → α) :
    (MonadHeap.modify r f : Comp C Unit) = Comp.pstep (lensWrite (refLens (W := W) r) f) := rfl

@[rg_unfold] theorem Comp.monadHeapMem_modifyGet {β : Type} (r : IO.Ref α) (f : α → β × α) :
    (MonadHeap.modifyGet r f : Comp C β) = Comp.atomic fun w : W =>
      ((f ((refLens r).get w)).1, (refLens r).set w (f ((refLens r).get w)).2) := rfl

@[rg_unfold] theorem Comp.monadAllocMem_alloc (v : α) :
    (MonadAlloc.alloc v : Comp C (IO.Ref α)) =
      Comp.atomicRelAssert {w : W | ∃ r : IO.Ref α, Disjoint (refRegion r) (memAlloc w)}
        fun r => {x | Disjoint (refRegion r) (memAlloc x.1) ∧
          x.2 = allocLensW.set ((refLens r).set x.1 v) (memAlloc x.1 ∪ refRegion r)} :=
  rfl

end Comp

end SepRG
