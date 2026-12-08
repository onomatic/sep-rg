import RGAlgebra
import SepRG.SLWp

/-!
# Arrays, one element at a time

An array owned as a whole, `arr ↦ f`, worked on through its elements, `lensComp arr (funLens i)`.
`rg_vcgen` splits off each element as it is needed, the second from the rest left by the first,
given that they are distinct (`SepRG.sl_indep`), and joins them all back for the postcondition
(`SepAlg.pt_split`, `SepAlg.rest_split`, `SepAlg.rest_join`, `SepAlg.pt_join`). Nothing about
arrays is registered: the rest remembers the parts taken out, as one lens onto them all
(`SepAlg.LensRes.prodLens`).
-/

open RGAlgebra SeqAlgebra RelyGuaranteeAlgebra SepRG SepAlg Optics PointedResource

namespace ArraysExample

/-- The whole state is one array. -/
abbrev arr : LawfulLens (ℕ → ℕ) (ℕ → ℕ) := idLens (ℕ → ℕ)

variable {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set (ℕ → ℕ))] [SyncSteps C (ℕ → ℕ)]

/-- Swap two elements. -/
noncomputable def swap (i j : ℕ) : Comp C Unit := do
  let x ← load (lensComp arr (funLens i))
  let y ← load (lensComp arr (funLens j))
  store (lensComp arr (funLens i)) y
  store (lensComp arr (funLens j)) x

example (i j : ℕ) (hij : i ≠ j) (f : ℕ → ℕ) :
    ∀ R, Comp.RGTriple (Set.diagonal (ℕ → ℕ)) Set.univ (embed ((arr ↦ₐ f) * R))
      (swap i j : Comp C Unit)
      fun _ => embed ((arr ↦ₐ Function.update (Function.update f i (f j)) j (f i)) * R) := by
  unfold swap
  rg_vcgen
  -- The two stores, in either order.
  exact (Function.update_comm hij _ _ _).symm

/-! ### Slices

A slice of an array has a complement, the slice over the other indices, so the rest outside a
slice is a points-to on that slice (`SepAlg.rest_eq_pt_of_compl`), and an array is its two
slices (`SepRG.pt_split_slice`). -/

example (I : Set ℕ) (f : ℕ → ℕ) :
    (arr ↦ₐ f) = ((lensComp arr (sliceLens I)) ↦ₐ fun i : I => f i) *
      ((lensComp arr (sliceLens Iᶜ)) ↦ₐ fun i : ↥Iᶜ => f i) :=
  pt_split_slice arr I f

example (I : Set ℕ) (f : ℕ → ℕ) :
    rest arr (sliceLens I) f = ((lensComp arr (sliceLens Iᶜ)) ↦ₐ fun i : ↥Iᶜ => f i) :=
  rest_eq_pt_of_compl arr (isCompl_slice I) f

/-- Separating conjunction over a finite set of elements is the slice over them
(`SepRG.sep_cells_eq_slice`). -/
example (f : ℕ → ℕ) :
    (∏ i ∈ Finset.range 3, (lensComp arr (funLens i) ↦ₐ f i)) =
      (lensComp arr (sliceLens (Finset.range 3 : Set ℕ)) ↦ₐ fun j => f j) :=
  sep_cells_eq_slice arr _ f

/-- So an array is its first three elements, beside the rest (`SepRG.pt_eq_cells_sep_slice`). -/
example (f : ℕ → ℕ) :
    (arr ↦ₐ f) = (∏ i ∈ Finset.range 3, (lensComp arr (funLens i) ↦ₐ f i)) *
      (lensComp arr (sliceLens (Finset.range 3 : Set ℕ)ᶜ) ↦ₐ fun j => f j) :=
  pt_eq_cells_sep_slice arr _ f

end ArraysExample
