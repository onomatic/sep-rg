import RGAlgebra
import Obs
import SepRG.LensRG

/-!
# The sieve

A binary port of `Examples/SieveAtomic.thy` of the Isabelle rg-algebra development: removing
two sets of numbers from a shared set, in parallel, each thread tolerating the other's removals.

Membership of each number is a lens on the state (`SepRG.memLens`), and a thread owns the
membership of the numbers it removes, under the protocol that membership only decreases
(`Sieve.G`, `SepRG.famMoves`). The threads' sets overlap, at the common multiples: this is
sharing without fractions, safe because removals compose in either order
(`SepRG.famMoves_comp_subset`). Each thread relies on removals by anyone (`Sieve.R`, the moves
of an owner of every number).

The specification decomposes into two threads (`Sieve.sieve`), by parallel introduction, trading
and guarantee introduction. Each thread is a `for` loop removing the elements of a list one
padded step at a time (`Sieve.remAll`). It refines the specification as a program
(`Comp.spec`), with total correctness as in Isabelle, by `rg_vcgen` given the specification of
the rest of the loop at what is left of the list (`Sieve.remAll_le`): a padded step followed by
the rest is the specification, and an empty list removes nothing. No variant is needed, as the
list is finite. Two such
loops in parallel implement the decomposed specification (`Sieve.sieve_impl`), by `rg_vcgen`
again: each thread by its registered specification, and the side conditions of the parallel
rule (each rely admits the other's removals, and the guarantees combine) by `rg_guar`. Running
them meets it, for commands over runs (`Sieve.sieve_runs`).
-/

open RGAlgebra SeqAlgebra RelyGuaranteeAlgebra SyncSteps
open SepRG (famMoves memLens lensWrite mem_famMoves_memLens memLens_set_false famMoves_mono)
open scoped SetRel

set_option linter.unusedSectionVars false

namespace Sieve

/-- The state: a set of numbers. -/
abbrev S := Set ℕ

/-- Removing elements of `D`, and nothing else: owning the membership of the elements of `D`
under the protocol that it only decreases. Threads may own overlapping sets: removals compose in
either order (`SepRG.famMoves_comp_subset`). -/
noncomputable abbrev G (D : Set ℕ) : Set (S × S) := famMoves memLens D (· ≥ ·)

/-- Removing: the moves of an owner of every element, so what each thread relies on. -/
noncomputable abbrev R : Set (S × S) := G Set.univ

/-- Nothing of `D` is left. -/
def Q (D : Set ℕ) : Set (S × S) := {x | x.2 ∩ D = ∅}

/-- Nothing changes. -/
abbrev I : Set (S × S) := Set.diagonal S

theorem mem_G {D : Set ℕ} {x : S × S} : x ∈ G D ↔ x.2 ⊆ x.1 ∧ x.1 \ x.2 ⊆ D :=
  mem_famMoves_memLens

theorem mem_R {x : S × S} : x ∈ R ↔ x.2 ⊆ x.1 := by
  rw [R, mem_G]
  exact ⟨And.left, fun h => ⟨h, Set.subset_univ _⟩⟩

theorem G_subset_R (D : Set ℕ) : G D ⊆ R := famMoves_mono (Set.subset_univ _)

variable {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set S)] [SyncSteps C S]
  [InfiniteSync C S]

/-- Remove the elements of `D`, tolerating other removals. -/
noncomputable def RemMults (D : Set ℕ) : C := rgt R (G D) (Q D)

/-! ### Decomposing the specification -/

/-- Removing two sets in parallel removes their union. -/
theorem sieve (C₁ C₂ : Set ℕ) :
    (RemMults C₁ ∥ RemMults C₂ : C) ≤ rely I ⋒ tspec {x | x.2 = x.1 \ (C₁ ∪ C₂)} := by
  let Gc := G (C₁ ∪ C₂)
  -- Each thread meets its part of the introduction, under the joint guarantee.
  have hthread : ∀ D ⊆ C₁ ∪ C₂, (RemMults D : C) ≤ guar R ⋒ rely R ⋒ tspec (Q D) ⋒ guar Gc :=
    fun D hD => by
      have hG : (guar Gc : C) = guar R ⋒ guar Gc := by
        rw [guar_conj_guar, Set.inter_eq_right.mpr (G_subset_R _)]
      calc (RemMults D : C) ≤ guar Gc ⋒ rely R ⋒ tspec (Q D) :=
            conj_mono (conj_mono (rgSpec_mono subset_rfl (famMoves_mono hD)) le_rfl) le_rfl
        _ = guar R ⋒ rely R ⋒ tspec (Q D) ⋒ guar Gc := by rw [hG]; ac_rfl
  have hintro := tspec_introduce_par (C := C) R ∅ ∅ (Q C₁) (Q C₂)
  simp only [Set.union_empty] at hintro
  calc (RemMults C₁ ∥ RemMults C₂ : C)
      ≤ (guar R ⋒ rely R ⋒ tspec (Q C₁) ⋒ guar Gc) ∥ (guar R ⋒ rely R ⋒ tspec (Q C₂) ⋒ guar Gc) :=
        par_mono (hthread _ Set.subset_union_left) (hthread _ Set.subset_union_right)
    _ ≤ ((guar R ⋒ rely R ⋒ tspec (Q C₁)) ∥ (guar R ⋒ rely R ⋒ tspec (Q C₂))) ⋒
          (guar Gc ∥ guar Gc) := par_conj_le _ _ _
    _ ≤ rely I ⋒ tspec (Q C₁ ∩ Q C₂) ⋒ guar Gc := by
        rw [guar_par_guar]
        exact conj_mono
          (hintro.trans (conj_mono (rely_mono (diagonal_subset R)) le_rfl)) le_rfl
    _ = rely I ⋒ guar Gc ⋒ tspec (relRTC (I ∪ Gc) ∩ (Q C₁ ∩ Q C₂)) := by
        rw [tspec_trading]
        ac_rfl
    _ ≤ rely I ⋒ guar Gc ⋒ tspec {x | x.2 = x.1 \ (C₁ ∪ C₂)} := by
        refine conj_mono_right _ (tspec_mono fun x ⟨hG, hq₁, hq₂⟩ => ?_)
        have := relRTC_subset (Set.union_subset (diagonal_subset (G _)) subset_rfl) hG
        ext z
        rw [mem_G] at this
        rel_grind [Q]
    _ ≤ rely I ⋒ tspec {x | x.2 = x.1 \ (C₁ ∪ C₂)} := by
        rw [conj_comm (rely I), conj_assoc]
        exact guar_conj_le _ _

/-! ### Implementing a thread by a loop -/

/-- Remove `c`: set its membership to false. -/
noncomputable abbrev rm (c : ℕ) : Set (S × S) := lensWrite (memLens c) (fun _ => False)

/-- Remove every element of a list, one padded step at a time. -/
noncomputable def remAll (L : List ℕ) : Comp C Unit := do
  for c in L do
    Comp.pstep (rm c)

/-- A loop removing each element of a list removes the list's elements: what is left of the
list is what is left to remove. -/
@[rg_spec]
theorem remAll_le (L : List ℕ) :
    (remAll L : Comp C Unit) ≤ Comp.spec fun _ => RemMults {c | c ∈ L} := by
  rg_vcgen [fun suf _ _ => RemMults {c | c ∈ suf}]
  case step =>
    -- Removing the next element and then the rest removes all of them. The rest may assume it
    -- starts after rely steps and its own removals, which only remove.
    intro s y h₁ y₁ h₂ z hz
    rw [memLens_set_false] at h₂
    have := relRTC_subset (Set.union_subset subset_rfl (G_subset_R _)) hz.1
    rel_grind [mem_R, Q]
  case done =>
    -- Nothing left: nothing to remove.
    intro s
    exact Set.eq_empty_iff_forall_notMem.mpr fun z hz => by simpa using hz.2
  case vc => exact fun _ _ h => h.2

/-- Two such loops in parallel remove both lists. -/
theorem sieve_impl (L₁ L₂ : List ℕ) :
    (Comp.par (remAll L₁) (remAll L₂) : Comp C (Unit × Unit)) ≤
      Comp.spec fun _ => rely I ⋒ tspec {x | x.2 = x.1 \ ({c | c ∈ L₁} ∪ {c | c ∈ L₂})} := by
  refine le_trans ?_ (Comp.spec_mono fun _ =>
    rgt_le_rely_tspec _ (G ({c | c ∈ L₁} ∪ {c | c ∈ L₂})) _)
  rg_vcgen
  -- Both threads only removed elements of the union, and left none of either list.
  rintro s y ⟨hG, h₁, h₂⟩
  have := relRTC_subset (diagonal_union_subset_self _) hG
  rw [mem_G] at this
  ext z
  rel_grind [Q]

open Obs in
/-- And running them, for commands over runs. -/
theorem sieve_runs (L₁ L₂ : List ℕ) :
    (Comp.par (remAll L₁) (remAll L₂) :
        Comp (Cmd (Flagged.fails (Runs S Agent))) (Unit × Unit)).run ≤
      rely I ⋒ tspec {x | x.2 = x.1 \ ({c | c ∈ L₁} ∪ {c | c ∈ L₂})} :=
  (Comp.run_le_of_le_spec (sieve_impl L₁ L₂)).trans_eq iSup_const

end Sieve
