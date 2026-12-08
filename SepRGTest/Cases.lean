import SepRG.SLWp

/-!
# Case analysis on a value read

A cell holds a value of the user's own inductive type, with no instance of `Inhabited` or
`Nonempty`. A program reads it and matches on it. Backwards, the value is not yet known when the
rest's precondition is computed, so that precondition is the same case analysis on the value read,
one precondition for each case. The entailment then finds the value by matching the cell's
points-to, and the case analysis reduces.

A bind whose first part returns a type with no possible value cannot be reduced: a specification
with no possible result rules out running forever, so the rule for bind needs a result to exist.
`rg_vcgen` says so, rather than failing silently.
-/

open RGAlgebra SeqAlgebra RelyGuaranteeAlgebra SepRG SepAlg PointedResource Optics

namespace CasesExample

/-- A tagged value, with no instance of `Inhabited` or `Nonempty`. -/
inductive Tagged where
  | num (n : ℕ)
  | other (n : ℕ)

structure St where
  n : ℕ
  v : Tagged

abbrev nL : LawfulLens St ℕ :=
  { get := St.n, set := fun s v => { s with n := v },
    get_set := fun _ _ => rfl, set_get := fun _ => rfl, set_set := fun _ _ _ => rfl }

abbrev vL : LawfulLens St Tagged :=
  { get := St.v, set := fun s v => { s with v := v },
    get_set := fun _ _ => rfl, set_get := fun _ => rfl, set_set := fun _ _ _ => rfl }

variable {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set St)] [SyncSteps C St]

/-- A read whose value is not used. -/
example (N : ℕ) : ∀ R, Comp.RGTriple (Set.diagonal St) Set.univ
    (embed ((nL ↦ₐ N) * (vL ↦ₐ .num 7) * R))
    (do let _ ← load vL; store nL 7 : Comp C Unit)
    fun _ => embed ((nL ↦ₐ 7) * (vL ↦ₐ .num 7) * R) := by
  rg_vcgen

/-- A match on the value read. -/
example (N : ℕ) : ∀ R, Comp.RGTriple (Set.diagonal St) Set.univ
    (embed ((nL ↦ₐ N) * (vL ↦ₐ .num 7) * R))
    (do
      match ← load vL with
      | .num m => store nL m
      | .other _ => pure () : Comp C Unit)
    fun _ => embed ((nL ↦ₐ 7) * (vL ↦ₐ .num 7) * R) := by
  rg_vcgen

/-- Matches in turn, with a write between them: the second read finds what the write left. -/
example (k : ℕ) : ∀ R, Comp.RGTriple (Set.diagonal St) Set.univ
    (embed ((nL ↦ₐ 0) * (vL ↦ₐ .other k) * R))
    (do
      match ← load vL with
      | .num m => store nL m
      | .other m =>
        store vL (.num (m + 1))
        match ← load vL with
        | .num j => store nL j
        | .other _ => pure () : Comp C Unit)
    fun _ => embed ((nL ↦ₐ (k + 1)) * (vL ↦ₐ .num (k + 1)) * R) := by
  rg_vcgen

/-- Under interference: the environment keeps both cells, so the value read is the one owned. -/
example (N : ℕ) : ∀ R,
    Comp.RGTriple (frameRely (lensFixed nL ∩ lensFixed vL) R) (lensMoves nL anyMove)
    (embed ((nL ↦ₐ N) * (vL ↦ₐ .num 7) * R))
    (do
      match ← load vL with
      | .num m => store nL m
      | .other _ => pure () : Comp C Unit)
    fun _ => embed ((nL ↦ₐ 7) * (vL ↦ₐ .num 7) * R) := by
  rg_vcgen

/-- A type with no values. -/
inductive Void : Type

/-- A program with no result: it never returns. -/
noncomputable def never : Comp C Void := ⊥

/--
error: rg_vcgen: the result type `Void` needs a `Nonempty` instance (add `deriving Nonempty`), for the rule for bind at
  do
    let _ ← never
    store nL 1
-/
#guard_msgs in
example : ∀ R, Comp.RGTriple (Set.diagonal St) Set.univ (embed ((nL ↦ₐ 0) * R))
    (do let _ ← (never : Comp C Void); store nL 1 : Comp C Unit)
    fun _ => embed ((nL ↦ₐ 1) * R) := by
  rg_vcgen

end CasesExample
