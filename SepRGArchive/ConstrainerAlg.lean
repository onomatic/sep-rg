import SepRG.RelyGuarantee
import SepRGArchive.Constrainer

/-!
# The constrainer reading, in the algebra

The results of `SepRG.Constrainer`, checked in any rely-guarantee algebra with synchronised
environment steps (`RGAlgebra.SyncSteps`) rather than in the trace model. The algebra has
relies and guarantees but no end-to-end specification command, so only that part is covered.

A resource in the constrainer reading specifies

    ⟦x⟧ = rgSpec (⋃ basis′) (⋃ basis ; ⋃ basis′):

while the environment leaves its part alone, its program steps move its part within its basis
and leave the rest free.

## Main results

* `RGAlgebra.rgSpec_conj` (in `RGAlgebra.Sync`) : weak conjunction of rely-guarantee
  specifications intersects relies and guarantees, with no side condition.
* `cspec_conj_le` : so `⟦y⟧ ⋒ ⟦z⟧ ≤ ⟦y ∗ z⟧` whenever the step commitments intersect into the
  merge's; for the focus of a lens and the rest they do (`cspec_conj_focus`).
* `mover_conj_stutter` : in the mover reading, the same weak conjunction only allows program
  steps that change nothing, since each side forbids the other's moves.
* `mover_par_le` : the mover reading's threads, in parallel, meet the constrainer
  specification of their merge, for any compatible resources. Interleaving is a special case
  of joint steps.
-/

namespace SepRG.ConstrainerAlg

open SepAlg SepAlg.RelLens RGAlgebra SeqAlgebra RelyGuaranteeAlgebra SyncSteps
  SepRG.Interference SepRG.Constrainer

variable (C : Type) {σ : Type} [RelyGuaranteeAlgebra C] [Tests C (Set σ)] [SyncSteps C σ]

/-- The constrainer reading of a resource, as a rely-guarantee specification. -/
def cspec (x : relResource σ) : C := rgSpec (relyRel x) (cylG x)

/-- The mover reading's rely-guarantee part. -/
def mspec (x : relResource σ) : C := rgSpec (relyRel x) (guarRel x)

variable {C}

/-- Weak conjunction maps into the merge, whenever the step commitments intersect into the
merge's. The relies need no condition: the merge relies on less. -/
theorem cspec_conj_le {y z : relResource σ}
    (hg : cylG y ∩ cylG z ⊆ cylG (partial_semigroup.mul y z)) :
    cspec C y ⋒ cspec C z ≤ cspec C (partial_semigroup.mul y z) :=
  (rgSpec_conj _ _ _ _).trans
    (rgSpec_mono (fun _ he => ⟨rely_mul_subset_left y z he, rely_mul_subset_right y z he⟩) hg)

/-- For the focus of a lens and the rest, weak conjunction maps into the merge. -/
theorem cspec_conj_focus {a : Type} {l : Optics.LawfulLens σ a} {y r : relResource σ}
    (hy : y.basis = basis l) (hr : r.basis = restBasis l) :
    cspec C y ⋒ cspec C r ≤ cspec C (partial_semigroup.mul y r) :=
  cspec_conj_le (cylG_inter hy hr).subset

/-- A resource's own steps are among its merge's constrained steps. -/
theorem guar_subset_cylG (y z : relResource σ) :
    guarRel y ⊆ cylG (partial_semigroup.mul y z) :=
  fun _ ⟨q, hq, he⟩ =>
    ⟨_, ⟨q, SymmRel.subset_polar_polar _ (Or.inl hq), he⟩, topRel_id _ _⟩

/-- Interleaving is a special case of joint steps: threads in the mover reading, in parallel,
meet the constrainer specification of their merge. -/
theorem mover_par_le {y z : relResource σ} (h : y ## z) :
    mspec C y ∥ mspec C z ≤ cspec C (partial_semigroup.mul y z) := by
  have hz : guarRel z ⊆ cylG (partial_semigroup.mul y z) := by
    rw [commutative_partial_semigroup.mul_commutative h]
    exact guar_subset_cylG z y
  exact rgSpec_par (rely_mul_subset_left y z) (rely_mul_subset_right y z) (guar_subset_rely h)
    (guar_subset_rely (ClosedSet.D_comm.mp h)) (guar_subset_cylG y z) hz


/-- By contrast, in the mover reading weak conjunction of the focus and the rest can only take
program steps that change nothing: each side forbids the other's moves. -/
theorem mover_conj_stutter {a : Type} {l : Optics.LawfulLens σ a} {y r : relResource σ}
    (hy : y.basis = basis l) (hr : r.basis = restBasis l) :
    mspec C y ⋒ mspec C r ≤ rgSpec (relyRel y ∩ relyRel r) {e | e.2 = e.1} := by
  refine (rgSpec_conj _ _ _ _).trans (rgSpec_mono subset_rfl ?_)
  rintro e ⟨⟨q, hq, hqe⟩, ⟨q', hq', hq'e⟩⟩
  rw [hy] at hq
  rw [hr, restBasis_carrier] at hq'
  have hrest : e.2 = l.set e.1 (l.get e.2) := havoc_of_mem_basis hq hqe
  have hget := (ignores_of_mem_polar_basis hq').get_eq hq'e
  show e.2 = e.1
  rw [hrest, hget, l.set_get]

end SepRG.ConstrainerAlg
