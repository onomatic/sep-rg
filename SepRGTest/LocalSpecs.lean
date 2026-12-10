import SepRG

/-!
# Separation-logic specifications from hypotheses

A program known only by its specification, a hypothesis that is a family of triples over
frames, is taken by it, as a registered one would be: an unknown part of a program, or a code
fetched from the state. A hypothesis with a premise before its frame, `∀ n, n < 5 → ∀ R, …`, is
used with the premise asserted in its precondition, `⌜n < 5⌝`, for the entailment to establish
(`SepRG.rgTriple_pure_imp`).
-/

open RGAlgebra SeqAlgebra RelyGuaranteeAlgebra SepRG SepAlg Optics PointedResource

namespace LocalSpecsExample

variable {σ : Type} {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set σ)] [SyncSteps C σ]

/-- An unknown program that bumps `x`, called twice. -/
example (x : LawfulLens σ ℕ) (m : Comp C Unit)
    (h : ∀ n, ∀ R, Comp.RGTriple (frameRely (lensFixed x) R) Set.univ (embed ((x ↦ₐ n) * R)) m
      fun _ => embed ((x ↦ₐ (n + 1)) * R)) :
    ∀ R, Comp.RGTriple (Set.diagonal σ) Set.univ (embed ((x ↦ₐ 0) * R)) (do m; m)
      fun _ => embed ((x ↦ₐ 2) * R) := by
  rg_vcgen

/-- The same, specified only below `5`: the premise is established where it is called. -/
example (x : LawfulLens σ ℕ) (m : Comp C Unit)
    (h : ∀ n, n < 5 → ∀ R, Comp.RGTriple (frameRely (lensFixed x) R) Set.univ
      (embed ((x ↦ₐ n) * R)) m fun _ => embed ((x ↦ₐ (n + 1)) * R)) :
    ∀ R, Comp.RGTriple (Set.diagonal σ) Set.univ (embed ((x ↦ₐ 0) * R)) (do m; m)
      fun _ => embed ((x ↦ₐ 2) * R) := by
  rg_vcgen

/-- A premise before other parameters of the specification. -/
example (x : LawfulLens σ ℕ) (m : ℕ → Comp C Unit)
    (h : ∀ i, i < 5 → ∀ n, ∀ R, Comp.RGTriple (frameRely (lensFixed x) R) Set.univ
      (embed ((x ↦ₐ n) * R)) (m i) fun _ => embed ((x ↦ₐ (n + 1)) * R)) :
    ∀ R, Comp.RGTriple (Set.diagonal σ) Set.univ (embed ((x ↦ₐ 0) * R)) (do m 1; m 2)
      fun _ => embed ((x ↦ₐ 2) * R) := by
  rg_vcgen

end LocalSpecsExample
