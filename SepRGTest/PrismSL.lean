import SepRG.SLWp
import SepAlg.Prism

/-!
# Separation logic through prisms, in parallel

The state is one tagged value, a number or a boolean. Through a prism onto each case, the one
points-to of every setter (`SepAlg.Setter`) owns each case separately on the same state:
`asNum ↦ₐ n`, "if it is a number, it is `n`", and `asBool ↦ₐ b`. A write through a prism
updates its case and is a no-op in the other (`SepRG.setterWrite`), so the two cases'
writes commute: they are independent, and each keeps the other's focus
(`SepRG.setterWrite_subset_setterFixed`).

So two threads can each update one case, in parallel, each relying on the environment keeping
its own case's focus (`SepRG.setterFixed`), by `rg_vcgen` as for cells of a heap. At the end
the postcondition resolves which case it was (`post_resolves`).
-/

open RGAlgebra SeqAlgebra RelyGuaranteeAlgebra SepRG SepAlg PointedResource Optics

namespace PrismSLExample

abbrev Tag := ℕ ⊕ Bool

/-- The number, if it is one. -/
def numP : Prism Tag ℕ where
  matchS
    | .inl n => .inl n
    | .inr b => .inr (.inr b)
  build := .inl

/-- The boolean, if it is one. -/
def boolP : Prism Tag Bool where
  matchS
    | .inr b => .inl b
    | .inl n => .inr (.inl n)
  build := .inr

theorem numP_wf : numP.WellFormed :=
  ⟨fun _ => rfl, by rintro (_ | _) _ h <;> cases h; rfl, by rintro (_ | _) _ h <;> cases h; rfl⟩

theorem boolP_wf : boolP.WellFormed :=
  ⟨fun _ => rfl, by rintro (_ | _) _ h <;> cases h; rfl, by rintro (_ | _) _ h <;> cases h; rfl⟩

/-- Updates of the number, if it is one. -/
def asNum : Setter Tag ℕ := prismSetter numP_wf

/-- Updates of the boolean, if it is one. -/
def asBool : Setter Tag Bool := prismSetter boolP_wf

/-- Updating one case is a no-op in the other, so the updates commute. -/
theorem cases_independent : LensRes.Independent asNum asBool := fun _ _ s => by cases s <;> rfl

variable {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set Tag)] [SyncSteps C Tag]

/-- Set the number, if it is one. -/
noncomputable def setNum (n : ℕ) : Comp C Unit := Comp.pstep (setterWrite asNum fun _ => n)

/-- Set the boolean, if it is one. -/
noncomputable def setBool (b : Bool) : Comp C Unit := Comp.pstep (setterWrite asBool fun _ => b)

/-- Setting the number, where the environment keeps it: whatever else it does. -/
@[rg_spec]
theorem setNum_sl (n m : ℕ) :
    ∀ R, Comp.RGTriple (frameRely (setterFixed asNum) R)
      (Set.diagonal Tag ∪ setterWrite asNum fun _ => m) (embed ((asNum ↦ₐ n) * R))
      (setNum m : Comp C Unit) fun _ => embed ((asNum ↦ₐ m) * R) := by
  unfold setNum
  rg_vcgen

@[rg_spec]
theorem setBool_sl (b c : Bool) :
    ∀ R, Comp.RGTriple (frameRely (setterFixed asBool) R)
      (Set.diagonal Tag ∪ setterWrite asBool fun _ => c) (embed ((asBool ↦ₐ b) * R))
      (setBool c : Comp C Unit) fun _ => embed ((asBool ↦ₐ c) * R) := by
  unfold setBool
  rg_vcgen

/-- One after the other, with no test of which case holds. -/
example : ∀ R, Comp.RGTriple (Set.diagonal Tag) Set.univ
    (embed ((asNum ↦ₐ 0) * (asBool ↦ₐ false) * R)) (do setNum 5; setBool true : Comp C Unit)
    fun _ => embed ((asNum ↦ₐ 5) * (asBool ↦ₐ true) * R) := by
  rg_vcgen

section Par

variable [InfiniteSync C Tag]

/-- In parallel: each thread owns one case, and relies on the environment keeping its case's
focus. The other thread's writes do: they are within the other case's footprint, which the
precondition separates from this one's, so they commute with it. No independence is stated. -/
theorem par_sl : ∀ R, Comp.RGTriple (Set.diagonal Tag) Set.univ
    (embed ((asNum ↦ₐ 0) * (asBool ↦ₐ false) * R))
    (do let _ ← Comp.par (setNum 5) (setBool true); pure () : Comp C Unit)
    fun _ => embed ((asNum ↦ₐ 5) * (asBool ↦ₐ true) * R) := by
  rg_vcgen

/-- At the end the postcondition resolves the case: the value is the new number or the new
boolean, whichever it was. -/
theorem post_resolves {t : Tag} (ht : t ∈ embed ((asNum ↦ₐ 5) * (asBool ↦ₐ true))) :
    t = .inl 5 ∨ t = .inr true := by
  obtain ⟨hl, hr⟩ := embed_mul_subset _ _ ht
  rw [asNum, embed_pt_prism] at hl
  rw [asBool, embed_pt_prism] at hr
  cases t with
  | inl n => exact .inl (congrArg _ (hl n rfl))
  | inr b => exact .inr (congrArg _ (hr b rfl))

end Par

end PrismSLExample
