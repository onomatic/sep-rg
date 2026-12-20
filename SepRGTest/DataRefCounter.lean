import RGAlgebra
import SepRG.DataRef

/-!
# Data refinement: a counter in two bytes

An abstract counter `n`, incremented atomically, implemented by two bytes `hi`, `lo`, coupled by
`n = 256·hi + lo`. The concrete increment bumps `lo`, and on a carry clears it and bumps `hi` in a
second step. The abstract increment is marked at the step completing the concrete one
(`SepRG.linStep`): on a carry the second, otherwise the only one. Between the two steps of a
carry the coupling does not hold, which, with no interference, nobody sees.

The annotated program is proved over the state of both views by `rg_vcgen`, the coupling an
invariant (`inc_spec`). A client then reasons with the abstract view alone (`incTwice_le`).
-/

open RGAlgebra SeqAlgebra RelyGuaranteeAlgebra SepRG SepAlg Optics

namespace CounterExample

/-- The two bytes, and the abstract count. -/
structure Ctr where
  hi : ℕ
  lo : ℕ
  n : ℕ

def hiL : LawfulLens Ctr ℕ where
  get s := s.hi
  set s v := { s with hi := v }
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

def loL : LawfulLens Ctr ℕ where
  get s := s.lo
  set s v := { s with lo := v }
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

/-- The abstract view. -/
def nL : LawfulLens Ctr ℕ where
  get s := s.n
  set s v := { s with n := v }
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

/-- The coupling: the abstract count is the two bytes. -/
def Coupled (s : Ctr) : Prop := s.lo < 256 ∧ s.n = 256 * s.hi + s.lo

variable {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set Ctr)] [SyncSteps C Ctr]

/-- The concrete increment, with the abstract increment marked where it completes. -/
noncomputable def inc : Comp C Unit := do
  if (← Comp.read loL.get) = 255 then
    Comp.pstep (lensWrite loL fun _ => 0)
    Comp.pstep (linStep (lensWrite hiL (· + 1)) nL (· + 1))
  else
    Comp.pstep (linStep (lensWrite loL (· + 1)) nL (· + 1))

/-- The coupling is kept, and the abstract count goes up by one. -/
theorem inc_spec (N : ℕ) :
    Comp.RGTriple (Set.diagonal Ctr) Set.univ {s | Coupled s ∧ s.n = N} (inc : Comp C Unit)
      fun _ => {s | Coupled s ∧ s.n = N + 1} := by
  unfold inc
  rg_vcgen
  rintro ⟨hi, lo, n⟩ ⟨⟨hlo, hn⟩, rfl⟩
  refine ⟨fun (h : lo = 255) y ⟨z, hz, hy⟩ => ?_, fun (h : ¬lo = 255) y ⟨z, hz, hy⟩ => ?_⟩ <;>
  · simp only [mem_lensWrite] at hz hy
    subst hz hy
    simp [Coupled, hiL, loL, nL] at hlo hn ⊢
    omega

/-- As a relational specification: the coupling kept, the count up by one. -/
@[rg_spec]
theorem inc_le : (inc : Comp C Unit) ≤ Comp.spec fun _ => atspec
    {p | Coupled p.1 → Coupled p.2 ∧ p.2.n = p.1.n + 1} := by
  unfold inc
  rg_vcgen
  rintro ⟨hi, lo, n⟩
  refine ⟨fun (h : lo = 255) y ⟨z, hz, hy⟩ ⟨hlo, hn⟩ => ?_,
    fun (h : ¬lo = 255) y ⟨z, hz, hy⟩ ⟨hlo, hn⟩ => ?_⟩ <;>
  · simp only [mem_lensWrite] at hz hy
    subst hz hy
    simp [Coupled, hiL, loL, nL] at hlo hn ⊢
    omega

/-- A client, by the abstract view alone: two increments add two. -/
noncomputable def incTwice : Comp C Unit := do
  inc
  inc

example : (incTwice : Comp C Unit) ≤ Comp.spec fun _ => atspec
    {p | Coupled p.1 → Coupled p.2 ∧ p.2.n = p.1.n + 2} := by
  unfold incTwice
  rg_vcgen
  -- The abstract steps chain: only the coupling and the count are used.
  intro s y h₁ z h₂ hs
  obtain ⟨hy, ey⟩ := h₁ hs
  obtain ⟨hz, ez⟩ := h₂ hy
  exact ⟨hz, by omega⟩

end CounterExample
