import SepRG.Interference
import RGAlgebra.Sync

/-!
# Resources as rely-guarantee specifications, in the algebra

The construction of `SepRG.Interference`, in any rely-guarantee algebra with synchronised
environment steps (`RGAlgebra.SyncSteps`) rather than in a particular trace model. A relational
resource `x` specifies

    ⟦x⟧ = assert (states x) ⨾ rgSpec (⋃ basis') (⋃ basis):

assume the initial state is one it describes, and while the environment's steps commute with
everything it owns, take only steps it owns.

## Main results

* `par_rspec` : `⟦·⟧` is a lax morphism of partial monoids into `(C, ∥)`. For compatible
  resources, `⟦y⟧ ∥ ⟦z⟧ ≤ ⟦y ∗ z⟧`: compatibility is the rely-guarantee side condition, and this
  is the parallel rule of `RGAlgebra.Sync` applied to resources.
* `par_rule` : programs meeting the specifications of compatible resources run in parallel
  within the specification of their merge.
* `lift_mul_le` : convolving lifted assertions with `∥` stays within the specification of the
  whole, `(P̂ ∗ Q̂) x ≤ ⟦x⟧`.
* `skip_le_rspec` : doing nothing meets every resource's specification.
* `assert_rely_guar_le` : a rely and a guarantee together meet it.
* `par_intro` : parallel introduction, the concurrent frame rule in Hayes's style:
  `(⟦y⟧ ⋒ c) ∥ (⟦z⟧ ⋒ d) ≤ ⟦y ∗ z⟧ ⋒ (c ∥ d)`.
* `exchange_split` : the exchange law for resource-indexed specifications, for a fixed split:
  `(F y ∥ G z) ⨾ (H y ∥ K z) ≤ ((F ⨾ H) ∗ (G ⨾ K)) (y ∗ z)`, where `⨾` is pointwise. Ownership
  stays with each thread across phases. The unrestricted law
  `(F ∗ G) ⨾ (H ∗ K) ≤ (F ⨾ H) ∗ (G ⨾ K)` fails in general: the left side also re-splits the
  resource between the phases, which is ownership transfer at the boundary.
-/

namespace SepRG.RG

open SepAlg RGAlgebra SeqAlgebra SeqTests RelyGuaranteeAlgebra SyncSteps

variable (C : Type) {σ : Type} [RelyGuaranteeAlgebra C] [Tests C (Set σ)] [SyncSteps C σ]

/-- The specification of a relational resource. -/
def rspec (x : relResource σ) : C :=
  RGAlgebra.spec (PointedResource.states x) (Interference.relyRel x) (Interference.guarRel x)

/-- Compatible resources run in parallel within the specification of their merge. -/
theorem par_rspec {y z : relResource σ} (h : y ## z) :
    rspec C y ∥ rspec C z ≤ rspec C (partial_semigroup.mul y z) :=
  spec_par (StateResource.states_mul_subset h) (Interference.rely_mul_subset_left y z)
    (Interference.rely_mul_subset_right y z) (Interference.guar_subset_rely h)
    (Interference.guar_subset_rely (ClosedSet.D_comm.mp h))
    (Interference.guar_subset_guar_mul_left y z) (Interference.guar_subset_guar_mul_right y z)

/-- The parallel rule for programs. -/
theorem par_rule {c d : C} {y z : relResource σ} (hc : c ≤ rspec C y) (hd : d ≤ rspec C z)
    (h : y ## z) : c ∥ d ≤ rspec C (partial_semigroup.mul y z) :=
  (par_mono hc hd).trans (par_rspec C h)

/-- Doing nothing meets every resource's specification. -/
theorem skip_le_rspec (x : relResource σ) : (skip : C) ≤ rspec C x :=
  skip_le_spec _ _ _

/-- A rely and a guarantee, under the precondition, meet the specification. -/
theorem assert_rely_guar_le (x : relResource σ) :
    (assert (PointedResource.states x) : C) ⨾
        (rely (Interference.relyRel x) ⋒ guar (Interference.guarRel x)) ≤ rspec C x :=
  seq_mono_right _ (rely_conj_guar _ _)

/-- Parallel introduction: threads constrained by compatible resources run in parallel under
the constraint of their merge. -/
theorem par_intro {y z : relResource σ} (h : y ## z) (c d : C) :
    (rspec C y ⋒ c) ∥ (rspec C z ⋒ d) ≤ rspec C (partial_semigroup.mul y z) ⋒ (c ∥ d) :=
  (par_conj_exchange _ _ _ _).trans (conj_mono (par_rspec C h) le_rfl)

/-! ### Convolving into commands -/

/-- Commands, with parallel composition as the product. -/
def ParCmd (C : Type) : Type := C

instance : CompleteLattice (ParCmd C) := inferInstanceAs (CompleteLattice C)

instance : Mul (ParCmd C) := ⟨fun a b => RelyGuaranteeAlgebra.par (C := C) a b⟩

/-- Lifting an assertion: each resource it holds of, to its specification. -/
def lift (P : Assertion (relResource σ)) : ConvolutionAlgebra (relResource σ) (ParCmd C) :=
  fun y => ⨆ (_ : P y), (rspec C y : ParCmd C)

/-- `P ∗ Q`, convolved with `∥`, stays within the specification of the whole. -/
theorem lift_mul_le (P Q : Assertion (relResource σ)) (x : relResource σ) :
    (lift C P * lift C Q) x ≤ (rspec C x : ParCmd C) := by
  rw [ConvolutionAlgebra.mul_apply]
  refine iSup_le fun y => iSup_le fun z => iSup_le fun ⟨hD, hx⟩ => ?_
  subst hx
  exact (par_mono (C := C) (iSup_le fun _ => le_rfl) (iSup_le fun _ => le_rfl)).trans
    (par_rspec C hD)

/-- Pointwise sequential composition of resource-indexed specifications: the same resource
throughout. -/
def pseq {ρ : Type} (F H : ConvolutionAlgebra ρ (ParCmd C)) : ConvolutionAlgebra ρ (ParCmd C) :=
  fun x => ((F x : C) ⨾ (H x : C) : C)

/-- The exchange law for a fixed split: each thread keeps its resource across both phases. -/
theorem exchange_split {ρ : Type} [partial_semigroup ρ] (F G H K : ConvolutionAlgebra ρ (ParCmd C))
    {y z : ρ} (h : y ## z) :
    (((F y : C) ∥ (G z : C)) ⨾ ((H y : C) ∥ (K z : C)) : C) ≤
      ((pseq C F H * pseq C G K) (partial_semigroup.mul y z) : C) := by
  refine (seq_par_exchange _ _ _ _).trans ?_
  rw [ConvolutionAlgebra.mul_apply]
  exact le_iSup₂_of_le y z (le_iSup_of_le ⟨h, rfl⟩ le_rfl)

end SepRG.RG
