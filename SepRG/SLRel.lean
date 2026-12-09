import SepRG.Cells

/-!
# Separation logic as relations

A separation-logic specification is a relation between the states before and after: from a
state described by `P` with any frame `R`, to one described by `Q` with the same frame,

  `slRel P Q = {x | ∀ R, x.1 ∈ embed (P ∗ R) → x.2 ∈ embed (Q ∗ R)}`.

So separation-logic specifications are relational ones, and `rg_vcgen` takes them as they are:
`Comp.spec fun b => rgt r g (slRel P (Q b))`. The frame is quantified over assertions on
resources, so nothing needs `embed` to distribute over `∗` (it does not, in general).

Equivalently, by the wand, `∀ R, x.1 ∈ embed (P ∗ (Q -∗ R)) → x.2 ∈ embed R`
(`mem_slRel_iff_wand`). Such relations compose as triples do (`slRel_comp`), frame
(`slRel_frame`), and weaken (`slRel_mono`). An update with a triple is in its relation
(`graph_subset_slRel`), so the small axioms of lenses give those of cells: writing a cell
(`lensWrite_subset_slRel`), and reading one (`get_of_mem_embed_pt`).

Through a step, the precondition is again a family: each member's postcondition `Q ∗ R` pulled
back through the step (`relResid_slRel`), which is what `rg_vcgen` computes. Its members are
the weakest preconditions of `Q ∗ R`, not of `Q` framed: factoring one assertion out of the
family is sound but stronger (`slRel_wand_subset_relResid`, `factored_not_weakest`). And the
member-wise wand form of a write, `∃ v, l ↦ v ∗ (l ↦ f v -∗ X)`, is not always the weakest
precondition of `X` either: resources may carry partial permissions, which the small axiom's
full points-to cannot shrink into (`wand_ne_wlp`). For postconditions made of points-to it
should be; that is open. Proofs use a frame-indexed family of one-state triples instead, each
member's precondition computed backwards in the wand form (`SepRG.SLWp`); a relational
specification gives such a family (`rgTriple_frames_of_le_spec`).

Every frame is kept, which is right for a thread's own steps, and for a program run without
interference. Under interference the environment may change what a frame describes, so there
the frames are those stable under the rely, as in RGSep (`SepRG.SLStable`).
-/

namespace SepRG

open SepAlg Optics RGAlgebra PointedResource closedResource
open scoped SetRel

variable {σ : Type}

/-- From `P` to `Q`, keeping any frame. -/
def slRel (P Q : Assertion (closedResource σ)) : Set (σ × σ) :=
  {x | ∀ R, x.1 ∈ embed (P * R) → x.2 ∈ embed (Q * R)}

variable {P P' Q Q' U F : Assertion (closedResource σ)}

theorem mem_slRel {x : σ × σ} :
    x ∈ slRel P Q ↔ ∀ R, x.1 ∈ embed (P * R) → x.2 ∈ embed (Q * R) := Iff.rfl

/-- The same, by the wand: from `P` and what turns `Q` into `R`, to `R`. -/
theorem mem_slRel_iff_wand {x : σ × σ} :
    x ∈ slRel P Q ↔ ∀ R, x.1 ∈ embed (P * (Q -∗ R)) → x.2 ∈ embed R := by
  constructor
  · intro h R hR
    exact embed_mono wand_elim (h (Q -∗ R) hR)
  · intro h R hR
    exact h (Q * R) (embed_mono (sep_mono_right (le_wand_sep Q R)) hR)

/-- Without a frame: from `P` to `Q`. -/
theorem slRel_sound {x : σ × σ} (h : x ∈ slRel P Q) (hP : x.1 ∈ embed P) : x.2 ∈ embed Q := by
  simpa using h emp (by simpa using hP)

/-- Staying put keeps everything. -/
theorem diagonal_subset_slRel : Set.diagonal σ ⊆ slRel P P := by
  rintro ⟨a, b⟩ (h : a = b) R hR
  subst h
  exact hR

/-- Specifications compose: `P` to `Q`, then `Q` to `U`. -/
theorem slRel_comp : slRel P Q ○ slRel Q U ⊆ slRel P U := by
  rintro ⟨a, c⟩ ⟨b, h₁, h₂⟩ R hR
  exact h₂ R (h₁ R hR)

/-- The frame rule. -/
theorem slRel_frame : slRel P Q ⊆ slRel (P * F) (Q * F) := by
  intro x h R hR
  rw [sep_assoc] at hR ⊢
  exact h (F * R) hR

/-- The rule of consequence. -/
@[gcongr] theorem slRel_mono (hP : P' ≤ P) (hQ : Q ≤ Q') : slRel P Q ⊆ slRel P' Q' := by
  intro x h R hR
  exact embed_mono (sep_mono_left hQ) (h R (embed_mono (sep_mono_left hP) hR))

/-- An update with a triple is in its relation: the triple's frame rule keeps the frame. -/
theorem graph_subset_slRel {c : σ → σ} (h : Triple P c Q) : {x | x.2 = c x.1} ⊆ slRel P Q := by
  rintro ⟨a, b⟩ (hb : b = c a) R hR
  subst hb
  exact h.frame.sound hR

/-! ### Through a step: the family pulled back

A specification is a frame-indexed family of one-state triples, so the precondition of what
follows a step is the family with each member's postcondition pulled back through the step:
the weakest precondition of `Q ∗ R`, for each frame `R`, not of `Q` then framed. -/

/-- The states from which every step of `t` lands in `S`. -/
def wlpSet (t : Set (σ × σ)) (S : Set σ) : Set σ := {z | ∀ y, (z, y) ∈ t → y ∈ S}

/-- The relational residual of a separation-logic specification through a step is the family,
each postcondition pulled back. -/
theorem relResid_slRel (t : Set (σ × σ)) :
    relResid (slRel P Q) t = {x | ∀ R, x.1 ∈ embed (P * R) → x.2 ∈ wlpSet t (embed (Q * R))} := by
  ext x
  simp only [mem_relResid, mem_slRel, wlpSet, Set.mem_ofPred_eq]
  exact ⟨fun h R hR y hy => h y hy R hR, fun h y hy R hR => h R hR y hy⟩

/-! ### Through lenses, and cells -/

variable {a : Type}

/-- Writing through a lens: from the focus holding `v` to it holding `f v`. -/
theorem lensWrite_subset_slRel (l : LawfulLens σ a) (f : a → a) (v : a) :
    lensWrite l f ⊆ slRel (l ↦ₐ v) (l ↦ₐ f v) :=
  graph_subset_slRel (triple_over l f v)

/-- Writing through any setter: from the focus holding `v` to it holding `f v`. -/
theorem setterWrite_subset_slRel {O : Type} [ToSetter O σ a] (o : O) (f : a → a) (v : a) :
    setterWrite o f ⊆ slRel (o ↦ₐ v) (o ↦ₐ f v) :=
  graph_subset_slRel (triple_over o f v)

/-- Where `l ↦ₐ v` holds, with anything else, the focus is `v`. -/
theorem get_of_mem_embed_pt {l : LawfulLens σ a} {v : a} {R : Assertion (closedResource σ)}
    {s : σ} (h : s ∈ embed ((l ↦ₐ v) * R)) : l.get s = v := by
  have := (embed_mul_subset _ _ h).1
  rwa [embed_pt] at this

/-! ### Factoring the precondition out of the family

The precondition through a step is a family, one member for each frame (`relResid_slRel`), and
each member's weakest precondition is that of `Q ∗ R`. Factoring one assertion out of the
family, `M ∗ R` with `M` the wand form of `Q`, gives a precondition
(`slRel_wand_subset_relResid`) but a stronger one: `wp Q ∗ R ≤ wp (Q ∗ R)` is only an
inclusion. For a write changing nothing, from `emp` to `⊤`, the family holds of staying put,
but the factored form asks for the cell beside every frame, including frames claiming it
(`factored_not_weakest`; points-to on one lens cannot be separated, `pt_sep_pt_eq_bot`). -/

/-- The factored wand form is a precondition for a write: the small axiom, framed, then the
wand. -/
theorem slRel_wand_subset_relResid (l : LawfulLens σ a) (f : a → a) :
    slRel P (⨆ v, (l ↦ₐ v) * ((l ↦ₐ f v) -∗ Q)) ⊆ relResid (slRel P Q) (lensWrite l f) := by
  intro x hx y hy R hR
  have h := hx R hR
  rw [exists_sep, embed_gc.l_iSup] at h
  obtain ⟨v, hv⟩ := Set.mem_iUnion.mp h
  rw [sep_assoc] at hv
  have := lensWrite_subset_slRel l f v hy _ hv
  rw [← sep_assoc] at this
  exact embed_mono (sep_mono_left wand_elim) this

/-- Points-to on the same lens cannot be separated, unless the lens commutes with itself. -/
theorem pt_sep_pt_eq_bot {l : LawfulLens σ a} (hl : ¬ LensRes.Independent l l) (v u : a) :
    (l ↦ₐ v) * (l ↦ₐ u) = ⊥ := by
  refine le_bot_iff.mp fun r hr => ?_
  obtain ⟨y, z, hyz, -, hy, hz⟩ := (Assertion.mul_apply _ _ _).mp hr
  rw [pt_apply] at hy hz
  subst hy hz
  exact hl ((LensRes.mapsTo_D_iff l l v u).mp hyz)

/-- Nothing separates from what cannot be. -/
theorem sep_bot (P : Assertion (closedResource σ)) : P * ⊥ = ⊥ := by
  refine le_bot_iff.mp fun r hr => ?_
  obtain ⟨_, _, -, -, -, hz⟩ := (Assertion.mul_apply _ _ _).mp hr
  exact hz

/-- Factoring is not weakest: writing what is already there, from `emp` to `⊤`, holds of staying
put, but the factored wand form puts the cell beside every frame, which a frame claiming it
excludes. -/
theorem factored_not_weakest (l : LawfulLens σ a) (hl : ¬ LensRes.Independent l l) (s : σ) :
    (s, s) ∈ relResid (slRel (σ := σ) emp ⊤) (lensWrite l id) ∧
      (s, s) ∉ slRel (σ := σ) emp (⨆ v, (l ↦ₐ v) * ((l ↦ₐ id v) -∗ ⊤)) := by
  constructor
  · intro y hy R hR
    obtain rfl : y = s := by
      change y = l.set s (l.get s) at hy
      rwa [l.set_get] at hy
    exact embed_mono (sep_mono_left le_top) hR
  · intro h
    have hR : s ∈ embed (emp * (l ↦ₐ l.get s)) := by
      rw [emp_sep, embed_pt]
      rfl
    have h' := h _ hR
    rw [exists_sep, embed_gc.l_iSup] at h'
    obtain ⟨v, hv⟩ := Set.mem_iUnion.mp h'
    rw [sep_assoc, sep_comm, sep_assoc, sep_comm (l ↦ₐ l.get s), pt_sep_pt_eq_bot hl,
      sep_bot, embed_bot] at hv
    exact hv

/-! ### The one-state wand form is not always the weakest precondition either

Resources here are a point and a closed set of updates allowed, so there are partial
permissions: on a boolean state, `onlyFalse` says the state is `false` and allows setting it to
`false` and nothing else. Writing `false` lands in its states from anywhere, so the weakest
precondition of the write, for the postcondition that holds of exactly `onlyFalse`, is every
state. But the write's wand form asks for the full points-to, which allows setting `true`, and
no frame turns that into `onlyFalse`: it is no state (`wand_ne_wlp`). The small axiom's
points-to cannot shrink into a partial permission. -/

/-- The boolean state is `false`, and only setting it to `false` is allowed. -/
def onlyFalse : closedResource Bool :=
  ⟨(fun _ => false, ClosedSet.closure {fun _ => false}),
    SymmRel.subset_polar_polar _ (Set.mem_singleton _)⟩

/-- Holds of exactly `onlyFalse`. -/
def onlyFalseA : Assertion (closedResource Bool) :=
  ConvolutionAlgebra.ofFun fun r => r = onlyFalse

/-- Setting `true` is not allowed by `onlyFalse`. -/
theorem const_true_not_mem_onlyFalse :
    (fun _ => true : Bool → Bool) ∉ onlyFalse.basis.carrier := by
  intro h
  have hcf : (fun _ => false : Bool → Bool) ∈ (commuteRel Bool).polar {fun _ => false} :=
    fun a ha => by
      rw [Set.mem_singleton_iff] at ha
      subst ha
      exact Function.Commute.refl (fun _ : Bool => false)
  have := h hcf false
  simp at this

/-- For writing `false`, the weakest precondition of `onlyFalseA` is every state, but the
wand form of the write is no state. -/
theorem wand_ne_wlp :
    wlpSet (lensWrite (idLens Bool) fun _ => false) (embed onlyFalseA) = Set.univ ∧
      embed (⨆ v, (idLens Bool ↦ₐ v) * ((idLens Bool ↦ₐ false) -∗ onlyFalseA)) =
        (∅ : Set Bool) := by
  constructor
  · refine Set.eq_univ_of_forall fun z y hy => ?_
    change y = false at hy
    subst hy
    exact ⟨onlyFalse, rfl, z, rfl⟩
  · rw [embed_gc.l_iSup]
    refine Set.iUnion_eq_empty.mpr fun v => Set.eq_empty_of_forall_notMem fun s hs => ?_
    obtain ⟨r, hr, -⟩ := hs
    obtain ⟨y, z, hyz, -, hy, hz⟩ := (Assertion.mul_apply _ _ _).mp hr
    rw [pt_apply] at hy
    subst hy
    -- `l ↦ false` has the same basis as `l ↦ v`, so the wand applies to it.
    have hz' := (Assertion.wand_apply _ _ _).mp hz
      (LensRes.mapsTo (idLens Bool) false).1 hyz rfl
    change _ = onlyFalse at hz'
    -- But its merge allows setting `true`, which `onlyFalse` does not.
    apply const_true_not_mem_onlyFalse
    rw [← hz']
    change _ ∈ (commuteRel Bool).polar ((commuteRel Bool).polar _)
    exact SymmRel.subset_polar_polar _ (Or.inl (LensRes.setTo_mem_basis (idLens Bool) true))

end SepRG
