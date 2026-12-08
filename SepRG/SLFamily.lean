import SepRG.SLTriple
import RGAlgebra.FamilyTriple

/-!
# Separation-logic specifications over a family

A separation-logic specification is a family of triples, one for each frame (the module
`SepRG.SLTriple`). Over any family of relational specifications (`RGAlgebra.RGFamily`) its
members are `Comp.FTriple Fm`: for partial correctness, `Comp.RGPTriple`, which is
`Comp.FTriple rgpFamily`. A total triple is one of every family (`Comp.FTriple.of_rgTriple`),
so a call of a program specified totally is a call in any.

A specification may also say that the program takes a step, on the results `b` with `S b`:
its members are `Comp.FTripleS Fm false … S …`. A loop iteration that calls it, or runs it as
a thread, then needs no other step. Every other kind of triple is one taking no step
(`fTripleS_of_rgTriple`, `fTripleS_of_fTriple`, `fTripleS_of_rgpTriple`).

The small axiom of a write is a step under any family, and asks for no step before it
(`fTripleS_pstep_lensWrite`). A loop that need not exit is annotated by an invariant and what
it exits with, and no variant (`PWhileInv`). Threads in parallel compose by any family
(`fTripleS_par_sep`, in `SepRG.SLPar`).
-/

namespace SepRG

open SepAlg Optics RGAlgebra PointedResource closedResource
open scoped SetRel

variable {σ a : Type} {X F P : Assertion (closedResource σ)} {l : LawfulLens σ a} {v : a}
variable {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set σ)] [SyncSteps C σ] {β : Type}
  {r g : Set (σ × σ)} {Fm : RGFamily C σ} {p : Set σ}

/-- A triple of the family taking no step. -/
theorem fTripleS_of_fTriple {m : Comp C β} {q : β → Set σ} (h : Comp.FTriple Fm r g p m q) :
    Comp.FTripleS Fm false r g p m (fun _ => false) q := h

/-- A total triple, as one of any family taking no step. -/
theorem fTripleS_of_rgTriple {m : Comp C β} {q : β → Set σ} (h : Comp.RGTriple r g p m q) :
    Comp.FTripleS Fm false r g p m (fun _ => false) q :=
  fTripleS_of_fTriple (Comp.FTriple.of_rgTriple h)

/-- A partial triple, as one of the partial family taking no step. -/
theorem fTripleS_of_rgpTriple {m : Comp C β} {q : β → Set σ} (h : Comp.RGPTriple r g p m q) :
    Comp.FTripleS rgpFamily false r g p m (fun _ => false) q :=
  fTripleS_of_fTriple (Comp.RGPTriple.iff_fTriple.mp h)

/-- Writing a cell described by a points-to: the small axiom, framed, a step. -/
theorem fTripleS_pstep_lensWrite [SetRel.IsRefl r] [SetRel.IsTrans r] {f : a → a}
    {S : Unit → Bool} (e : X = (l ↦ₐ v) * F) (hg : Set.diagonal σ ∪ lensWrite l f ⊆ g)
    (hp : Stable (embed X) r) (hq : Stable (embed ((l ↦ₐ f v) * F)) r) :
    Comp.FTripleS Fm false r g (embed X) (Comp.pstep (C := C) (lensWrite l f)) S
      fun _ => embed ((l ↦ₐ f v) * F) :=
  Comp.FTripleS.pstep hg hp hq fun _ hx hX => lensWrite_subset_slRel l f v hx F (e ▸ hX)

/-- Writing through any setter, of a focus the points-to describes: the small axiom, framed, a
step. -/
theorem fTripleS_pstep_setterWrite [SetRel.IsRefl r] [SetRel.IsTrans r] {O : Type}
    [ToSetter O σ a] {o : O} {f : a → a} {S : Unit → Bool} (e : X = (o ↦ₐ v) * F)
    (hg : Set.diagonal σ ∪ setterWrite o f ⊆ g)
    (hp : Stable (embed X) r) (hq : Stable (embed ((o ↦ₐ f v) * F)) r) :
    Comp.FTripleS Fm false r g (embed X) (Comp.pstep (C := C) (setterWrite o f)) S
      fun _ => embed ((o ↦ₐ f v) * F) :=
  Comp.FTripleS.pstep hg hp hq fun _ hx hX => setterWrite_subset_slRel o f v hx F (e ▸ hX)

/-- A `while` or `repeat` loop's annotation for partial correctness: an invariant on what the
loop touches, and what it exits with. No variant: the loop need not exit. -/
structure PWhileInv (γ σ : Type) where
  /-- Before each iteration. -/
  inv : γ → Assertion (closedResource σ)
  /-- On exit. -/
  exit : γ → Assertion (closedResource σ)

end SepRG
