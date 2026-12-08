import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import SepRG.SLPar
import SepAlg.LensSplit

/-!
# Splitting structures in separation logic

A structure owned through a lens splits into a part and the rest (`SepAlg.pt_split`), and the
part put back joins it again (`SepAlg.pt_join`). Here, what the tactics need of the rest: it is
local where the environment fixes the structure (`local_rest`), idempotent (`idem_rest`), and
owns its footprint (`footprint_rest`); and a part of a structure the environment fixes is fixed
too (`fixes_lensComp`).

`rg_vcgen`'s entailment splits a structure when a part of it is asked for (`le_of_split`), and
joins it when the whole is asked for and a part beside the rest is held (`le_of_join`). So a
program works on one part of a structure at a time, through the composite lens, and its
specification speaks of the whole.
-/

namespace SepRG

open SepAlg Optics LensRes PointedResource closedResource

variable {σ a c : Type} {r : Set (σ × σ)}

/-- A part of a structure the environment fixes is fixed. -/
theorem fixes_lensComp {l : LawfulLens σ a} {m : LawfulLens a c}
    (h : ∀ x ∈ r, l.get x.2 = l.get x.1) :
    ∀ x ∈ r, (lensComp l m).get x.2 = (lensComp l m).get x.1 := fun x hx => by
  change m.get (l.get x.2) = m.get (l.get x.1)
  rw [h x hx]

/-- The rest of a structure the environment fixes is local. -/
theorem local_rest {l : LawfulLens σ a} {m : LawfulLens a c} {v : a}
    (h : ∀ x ∈ r, l.get x.2 = l.get x.1) : Local r (rest l m v) := by
  rintro x (rfl : x = restRes l m v)
  refine ⟨over_comp l _ _ |>.trans (by rw [restSet_idem]; rfl), fun y hy hfix => ?_⟩
  change l.set y.1 (restSet m v (l.get y.1)) = y.1 at hfix
  change l.set y.2 (restSet m v (l.get y.2)) = y.2
  have h1 : restSet m v (l.get y.1) = l.get y.1 := by
    have := congrArg l.get hfix
    rwa [l.get_set] at this
  rw [h y hy, h1, ← h y hy, l.set_get]

theorem idem_rest (l : LawfulLens σ a) (m : LawfulLens a c) (v : a) : Idem (rest l m v) := by
  rintro x (rfl : x = restRes l m v)
  exact over_comp l _ _ |>.trans (by rw [restSet_idem]; rfl)

theorem footprint_rest (l : LawfulLens σ a) (m : LawfulLens a c) (v : a) :
    Footprint (restBasis l m) (rest l m v) := by
  rintro x (rfl : x = restRes l m v)
  rfl

/-- Writing a part is writing the whole, with the part updated. -/
theorem lensWrite_lensComp (l : LawfulLens σ a) (m : LawfulLens a c) (f : c → c) :
    lensWrite (lensComp l m) f = lensWrite l (m.over f) := rfl

/-- A padded write of a part keeping to the protocol of the whole is guaranteed. -/
theorem diagonal_union_lensWrite_comp_subset {l : LawfulLens σ a} {m : LawfulLens a c}
    {ρ : a → a → Prop} [Std.Refl ρ] {f : c → c} (h : ∀ v, ρ v (m.over f v)) :
    Set.diagonal σ ∪ lensWrite (lensComp l m) f ⊆ lensMoves l ρ := by
  rw [lensWrite_lensComp]
  exact diagonal_union_lensWrite_subset h

macro_rules
  | `(tactic| rg_guar) => `(tactic| (apply SepRG.diagonal_union_lensWrite_comp_subset; intro; simp))

/-! ### Independence of parts -/

theorem Independent.symm' {b : Type} {m : LawfulLens a c} {m' : LawfulLens a b}
    (h : Independent m m') : Independent m' m := fun g k s => (h k g s).symm

/-- Distinct elements of an array are independent. -/
theorem independent_funLens {ι : Type} [DecidableEq ι] {i j : ι} (h : i ≠ j) :
    Independent (funLens (a := c) i) (funLens j) := fun g k s => by
  change Function.update (Function.update s j (k (s j))) i
      (g (Function.update s j (k (s j)) i)) =
    Function.update (Function.update s i (g (s i))) j (k (Function.update s i (g (s i)) j))
  rw [Function.update_of_ne h, Function.update_of_ne h.symm]
  exact (Function.update_comm h _ _ _).symm

/-- A part independent of two parts is independent of them taken together. -/
theorem Independent.prod {b d : Type} {m : LawfulLens a c} {m₁ : LawfulLens a b}
    {P : LawfulLens a d} {h : Independent m₁ P} (h₁ : Independent m m₁) (h₂ : Independent m P) :
    Independent m (prodLens m₁ P h) := fun g k s => by
  change m.set (m₁.set (P.set s (k (m₁.get s, P.get s)).2) (k (m₁.get s, P.get s)).1)
      (g (m.get (m₁.set (P.set s (k (m₁.get s, P.get s)).2) (k (m₁.get s, P.get s)).1))) =
    m₁.set (P.set (m.set s (g (m.get s)))
      (k (m₁.get (m.set s (g (m.get s))), P.get (m.set s (g (m.get s))))).2)
      (k (m₁.get (m.set s (g (m.get s))), P.get (m.set s (g (m.get s))))).1
  rw [h₁.get_set, h₂.get_set, h₁.get_set', h₂.get_set', h₁.set_comm, h₂.set_comm]

/-! ### Slices -/

open Classical in
/-- The slice of an array over the indices `I`. -/
noncomputable def sliceLens {ι : Type} (I : Set ι) : LawfulLens (ι → c) (I → c) where
  get s i := s i
  set s t i := if h : i ∈ I then t ⟨i, h⟩ else s i
  get_set s t := by
    funext i
    simp [i.2]
  set_get s := by
    funext i
    split <;> rfl
  set_set s t u := by
    funext i
    split <;> simp_all

/-- A slice and the slice over the other indices are complements: an array is its two
slices. -/
theorem isCompl_slice {ι : Type} (I : Set ι) :
    IsCompl (sliceLens (c := c) I) (sliceLens Iᶜ) := by
  classical
  refine ⟨independent_of_set_comm (fun y u w => ?_) (fun y w => ?_) (fun y u => ?_),
    fun x y hx hy => ?_⟩
  · funext i
    simp only [sliceLens]
    by_cases h : i ∈ I
    · simp [h]
    · simp [h]
  · funext i
    simp [sliceLens, i.2]
  · funext i
    have : (i : ι) ∉ I := i.2
    simp [sliceLens, this]
  · funext i
    by_cases h : i ∈ I
    · exact congrFun hx ⟨i, h⟩
    · exact congrFun hy ⟨i, h⟩

/-- An array is its slice over `I` beside its slice over the other indices. -/
theorem pt_split_slice {σ ι : Type} (l : LawfulLens σ (ι → c)) (I : Set ι) (v : ι → c) :
    (l ↦ₐ v) = ((lensComp l (sliceLens I)) ↦ₐ fun i : I => v i) *
      ((lensComp l (sliceLens Iᶜ)) ↦ₐ fun i : ↥Iᶜ => v i) :=
  pt_split_compl l (isCompl_slice I) v

/-! ### Separating conjunction over a finite set of elements -/

section BigSep

variable {ι : Type} [DecidableEq ι]

/-- An element outside a slice is independent of it. -/
theorem independent_funLens_slice {i : ι} {I : Set ι} (hi : i ∉ I) :
    Independent (funLens (a := c) i) (sliceLens I) := by
  classical
  refine independent_of_set_comm (fun y u w => ?_) (fun y w => ?_) (fun y u => ?_)
  · funext j
    simp only [funLens, sliceLens]
    by_cases hj : j = i
    · subst hj
      simp [hi]
    · by_cases hjI : j ∈ I <;> simp [Function.update_of_ne hj, hjI]
  · simp [funLens, sliceLens, hi]
  · funext j
    have : (j : ι) ≠ i := fun e => hi (e ▸ j.2)
    simp [funLens, sliceLens, Function.update_of_ne this]

variable {J I : Set ι} {i : ι}

/-- Setting a slice over `insert i I` is setting the element, then the slice over `I`. -/
theorem setTo_slice_insert (hJ : ∀ j, j ∈ J ↔ j = i ∨ j ∈ I) (v : ι → c) :
    setTo (sliceLens J) (fun j : J => v j) =
      setTo (funLens i) (v i) ∘ setTo (sliceLens I) (fun j : I => v j) := by
  classical
  funext t j
  simp only [setTo_lens, Function.comp_apply, funLens, sliceLens]
  by_cases hj : j = i
  · subst hj
    simp [(hJ j).2 (Or.inl rfl)]
  · rw [Function.update_of_ne hj]
    by_cases hjI : j ∈ I
    · simp [hjI, (hJ j).2 (Or.inr hjI)]
    · have : j ∉ J := fun h => ((hJ j).1 h).elim hj hjI
      simp [hjI, this]

theorem over_funLens_slice (hJ : ∀ j, j ∈ J ↔ j = i ∨ j ∈ I) (g : c → c) :
    ∃ g', (funLens i).over g = (sliceLens J).over g' := by
  classical
  have hiJ : i ∈ J := (hJ i).2 (Or.inl rfl)
  refine ⟨fun t j => if (j : ι) = i then g (t ⟨i, hiJ⟩) else t j, ?_⟩
  funext s j
  simp only [Lens.over, funLens, sliceLens]
  by_cases hj : j = i
  · subst hj
    simp [hiJ]
  · rw [Function.update_of_ne hj]
    by_cases hjJ : j ∈ J <;> simp [hjJ, hj]

omit [DecidableEq ι] in
theorem over_slice_slice (hJ : ∀ j, j ∈ J ↔ j = i ∨ j ∈ I) (g : (I → c) → (I → c)) :
    ∃ g', (sliceLens I).over g = (sliceLens J).over g' := by
  classical
  refine ⟨fun t j => if h : (j : ι) ∈ I then
    g (fun k => t ⟨k, (hJ k).2 (Or.inr k.2)⟩) ⟨j, h⟩ else t j, ?_⟩
  funext s j
  simp only [Lens.over, sliceLens]
  by_cases hjI : j ∈ I
  · simp [hjI, (hJ j).2 (Or.inr hjI)]
  · by_cases hjJ : j ∈ J <;> simp [hjI, hjJ]

/-- Updating a part through a lens updates the structure through it. -/
theorem exists_over_lensComp {σ e b : Type} (l : LawfulLens σ e) {m₁ : LawfulLens e c}
    {m : LawfulLens e b} (h : ∀ g, ∃ g', m₁.over g = m.over g') (g : c → c) :
    ∃ g', (lensComp l m₁).over g = (lensComp l m).over g' := by
  obtain ⟨g', e⟩ := h g
  exact ⟨g', by rw [over_lensComp, over_lensComp, e]⟩

theorem setTo_lensComp {σ e : Type} (l : LawfulLens σ e) (m : LawfulLens e c) (w : c) :
    setTo (lensComp l m) w = l.over (setTo m w) := by
  rw [setTo_eq_over, over_lensComp, ← setTo_eq_over]

/-- A slice over `insert i I` is the element beside the slice over `I`. -/
theorem pt_slice_insert {σ : Type} (l : LawfulLens σ (ι → c)) (hi : i ∉ I)
    (hJ : ∀ j, j ∈ J ↔ j = i ∨ j ∈ I) (v : ι → c) :
    (lensComp l (sliceLens J) ↦ₐ fun j => v j) =
      (lensComp l (funLens i) ↦ₐ v i) * (lensComp l (sliceLens I) ↦ₐ fun j => v j) := by
  refine pt_eq_mul_of_factor (SepAlg.Independent.lensComp (independent_funLens_slice hi) l)
    (fun (z : J → c) => z ⟨i, (hJ i).2 (Or.inl rfl)⟩)
    (fun (z : J → c) (j : I) => z ⟨j, (hJ j).2 (Or.inr j.2)⟩)
    (fun z => ?_) (exists_over_lensComp l (over_funLens_slice hJ))
    (exists_over_lensComp l (over_slice_slice hJ)) (fun j => v j)
  rw [setTo_lensComp, setTo_lensComp, setTo_lensComp, over_comp]
  congr 1
  classical
  funext t j
  simp only [setTo_lens, Function.comp_apply, funLens, sliceLens]
  by_cases hj : j = i
  · subst hj
    simp [(hJ j).2 (Or.inl rfl)]
  · rw [Function.update_of_ne hj]
    by_cases hjI : j ∈ I
    · simp [hjI, (hJ j).2 (Or.inr hjI)]
    · have : j ∉ J := fun h => ((hJ j).1 h).elim hj hjI
      simp [hjI, this]

omit [DecidableEq ι] in
/-- The slice over no indices is nothing. -/
theorem pt_slice_empty {σ : Type} (l : LawfulLens σ (ι → c)) (z : (∅ : Set ι) → c) :
    (lensComp l (sliceLens ∅) ↦ₐ z) = emp := by
  have hover : ∀ g, (lensComp l (sliceLens (c := c) (∅ : Set ι))).over g = id := fun g => by
    have h0 : (sliceLens (c := c) (∅ : Set ι)).over g = id := by
      funext t j
      simp [Lens.over, sliceLens]
    rw [over_lensComp, h0]
    funext s
    exact l.set_get s
  have hres : ((lensComp l (sliceLens (c := c) (∅ : Set ι))) ↦ z).1 = closedResource.empty := by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · change setTo (lensComp l (sliceLens (∅ : Set ι))) z = id
      rw [setTo_eq_over, hover]
    ext f
    change f ∈ (commuteRel σ).polar ((commuteRel σ).polar (footprint _)) ↔
      f ∈ (commuteRel σ).polar ((commuteRel σ).polar ∅)
    have : footprint (lensComp l (sliceLens (c := c) (∅ : Set ι))) = {id} := by
      ext f
      constructor
      · rintro ⟨g, rfl⟩
        exact hover g
      · rintro rfl
        exact ⟨id, hover id⟩
    rw [this]
    have h1 : (commuteRel σ).polar {id} = (commuteRel σ).polar ∅ := by
      ext f
      simp only [SymmRel.mem_polar, Set.mem_singleton_iff, forall_eq, Set.mem_empty_iff_false,
        false_imp_iff, implies_true, iff_true]
      exact fun _ => rfl
    rw [h1]
  ext r
  rw [emp_apply]
  change r = _ ↔ r ∈ ({closedResource.empty} : Set _)
  rw [hres, Set.mem_singleton_iff]

/-- Owning each element of a finite set of indices is owning the slice over them. -/
theorem sep_cells_eq_slice {σ : Type} (l : LawfulLens σ (ι → c)) (s : Finset ι) (v : ι → c) :
    (∏ i ∈ s, (lensComp l (funLens i) ↦ₐ v i)) =
      (lensComp l (sliceLens (s : Set ι)) ↦ₐ fun j => v j) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.coe_empty, pt_slice_empty]
    rfl
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, ih,
      pt_slice_insert l (J := ((insert i s : Finset ι) : Set ι)) (I := (s : Set ι))
        (by exact_mod_cast hi) (fun j => by simp) v]

/-- An array is its elements over a finite set of indices, beside the slice over the rest. -/
theorem pt_eq_cells_sep_slice {σ : Type} (l : LawfulLens σ (ι → c)) (s : Finset ι)
    (v : ι → c) :
    (l ↦ₐ v) = (∏ i ∈ s, (lensComp l (funLens i) ↦ₐ v i)) *
      (lensComp l (sliceLens (s : Set ι)ᶜ) ↦ₐ fun j => v j) := by
  rw [sep_cells_eq_slice, pt_split_slice]

end BigSep

/-- Close `Independent m P` for parts of a structure: distinct array elements, record fields
(by computation), and parts taken out together. Libraries extend it with `macro_rules`. -/
syntax "sl_indep" : tactic

macro_rules | `(tactic| sl_indep) => `(tactic| exact fun _ _ _ => rfl)
macro_rules | `(tactic| sl_indep) => `(tactic| (apply SepRG.Independent.prod <;> sl_indep))
macro_rules
  | `(tactic| sl_indep) => `(tactic| exact SepRG.independent_funLens
      (by first | assumption | exact Ne.symm ‹_› | omega | decide))

/-- A part asked for of a structure held: split the structure. -/
theorem le_of_split {l : LawfulLens σ a} (m : LawfulLens a c) {v : a}
    {X F Q : Assertion (closedResource σ)} (e : X = (l ↦ₐ v) * F)
    (h : ((lensComp l m) ↦ₐ m.get v) * (rest l m v * F) ≤ Q) : X ≤ Q := by
  rw [e, pt_split l m v, sep_assoc]
  exact h

/-- The whole asked for, a part held beside the rest: join them. -/
theorem le_of_join {l : LawfulLens σ a} {m : LawfulLens a c} {v : a} {w : c}
    {X F₁ F Q : Assertion (closedResource σ)} (e₁ : X = ((lensComp l m) ↦ₐ w) * F₁)
    (e₂ : F₁ = rest l m v * F) (h : (l ↦ₐ m.set v w) * F ≤ Q) : X ≤ Q := by
  rw [e₁, e₂, ← sep_assoc, pt_join]
  exact h

/-- A part asked for, the rest of the structure held: split the rest, along a part independent
of those taken out. -/
theorem le_of_rest_split {d : Type} {l : LawfulLens σ a} {P : LawfulLens a d}
    (m : LawfulLens a c) (h : Independent m P) {v : a} {X F Q : Assertion (closedResource σ)}
    (e : X = rest l P v * F)
    (hle : ((lensComp l m) ↦ₐ m.get v) * (rest l (prodLens m P h) v * F) ≤ Q) : X ≤ Q := by
  rw [e, rest_split l m P h, sep_assoc]
  exact hle

/-- A part held beside the rest outside it and others: join them, into the rest outside the
others. -/
theorem le_of_rest_join {d : Type} {l : LawfulLens σ a} {m : LawfulLens a c} {P : LawfulLens a d}
    {h : Independent m P} {v : a} {w : c} {X F₁ F Q : Assertion (closedResource σ)}
    (e₁ : X = ((lensComp l m) ↦ₐ w) * F₁) (e₂ : F₁ = rest l (prodLens m P h) v * F)
    (hle : rest l P (m.set v w) * F ≤ Q) : X ≤ Q := by
  rw [e₁, e₂, ← sep_assoc, rest_join]
  exact hle

end SepRG
