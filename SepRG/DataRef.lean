import SepRG.SLSplit

/-!
# Data refinement: linearisation points

A concrete program refines an abstract one under a coupling. Both run over one state `S`, with
a lens onto each view, and the coupling is a predicate on `S` relating the views. The concrete
program is written with the abstract steps it takes marked: each concrete step either leaves the
abstract view alone (a stutter, the default) or is a *linearisation point*, taking an abstract
step atomically with the concrete one (`linStep`). Erased, a linearisation point is its
concrete step.

The annotated program is proved over `S` by the vcgens, with the coupling an invariant: that is
the abstract view kept as ghost state (`docs/DataRefinement.md`, option B). Clients are proved
against the abstract view. Relating separately written programs over different state types,
with no ghost view, is `RGAlgebra.StateMaps` (route 2 of the design note).
-/

namespace SepRG

open SepAlg Optics RGAlgebra
open scoped SetRel

variable {S A : Type}

/-- A linearisation point: the concrete step `w`, and with it, atomically, the abstract step
`g` on the abstract view `aL`. Erased, it is `w`. -/
def linStep (w : Set (S × S)) (aL : LawfulLens S A) (g : A → A) : Set (S × S) :=
  w ○ lensWrite aL g

@[simp] theorem mem_linStep {w : Set (S × S)} {aL : LawfulLens S A} {g : A → A} {x : S × S} :
    x ∈ linStep w aL g ↔ ∃ y, (x.1, y) ∈ w ∧ x.2 = aL.set y (g (aL.get y)) := Iff.rfl

/-- A linearisation point is within a guarantee containing the concrete step followed by the
abstract one. -/
theorem linStep_subset {w : Set (S × S)} {aL : LawfulLens S A} {g : A → A} {G : Set (S × S)}
    (h : w ○ lensWrite aL g ⊆ G) : linStep w aL g ⊆ G := h

end SepRG
