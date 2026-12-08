import SepRG.SLFamily

/-!
# Separation logic in parallel

Two threads run in parallel from the separating conjunction of their preconditions, end in that
of their postconditions, and keep any frame the environment keeps (`rgTriple_par_sep`): the
composition's specification is a family over frames (the module `SepRG.SLTriple`). The side
conditions are those of the rely-guarantee rule: each thread's rely admits the environment and
the other's guarantee.

Of each thread only one triple is used: its specification's member at the frame `⊤`, which
every environment keeps (`stableFrame_top`, `frameRely_top`). So the two triples combine by the
rely-guarantee rule for triples (`Comp.FTripleS.par`), for total and partial specifications
alike (`fTripleS_par_sep`), and threads need no stable frames. They say nothing of each other or
of the frame. That is what footprints do: each thread's assertions
own a fixed footprint, a closed set of updates (`Footprint`), and its steps move the state
within it (`MovesWithin`). Then the frame, beside
a resource owning both footprints and saying nothing of their contents (`Owns`), is an
invariant of both threads and the environment (`Comp.FTriple.inv`): updates within the
footprints commute with the frame's resources. At the end the postconditions, made of
idempotent resources (`Idem`), merge with the frame: their footprints are those owned beside it.

Points-to on a cell owns the lens's footprint whatever its value (`footprint_pt`), and the
moves of a thread owning a cell are within it (`movesWithin_lensMoves`).
-/

namespace SepRG

open SepAlg Optics RGAlgebra PointedResource closedResource LensRes

variable {σ a : Type}

/-- Every resource of `A` has basis `B`: `A` owns the footprint `B`. -/
def Footprint (B : ClosedSet (commuteRel σ)) (A : Assertion (closedResource σ)) : Prop :=
  ∀ x, A x → x.basis = B

/-- Every resource of `A` is idempotent, so describes its fixed points. -/
def Idem (A : Assertion (closedResource σ)) : Prop := ∀ x, A x → x.point ∘ x.point = x.point

/-- The steps of `g` are updates in the footprint `B`. -/
def MovesWithin (B : ClosedSet (commuteRel σ)) (g : Set (σ × σ)) : Prop :=
  ∀ y ∈ g, ∃ f ∈ B.carrier, y.2 = f y.1

/-- The resource owning the footprint `B` and saying nothing of its contents. -/
def ownsRes (B : ClosedSet (commuteRel σ)) : closedResource σ := ⟨(id, B), id_mem B⟩

/-- Owning the footprint `B`, saying nothing of its contents. -/
def Owns (B : ClosedSet (commuteRel σ)) : Assertion (closedResource σ) :=
  ConvolutionAlgebra.ofFun fun x => x = ownsRes B

variable {B B₁ B₂ : ClosedSet (commuteRel σ)} {A A' : Assertion (closedResource σ)}

theorem footprint_pt {O : Type} [ToSetter O σ a] (o : O) (v : a) :
    Footprint (basis o) (o ↦ₐ v) := by
  rintro x (rfl : x = (o ↦ v).1)
  rfl

theorem footprint_sep (h : Footprint B₁ A) (h' : Footprint B₂ A') :
    Footprint (partial_semigroup.mul B₁ B₂) (A * A') := by
  intro x hx
  obtain ⟨y, z, -, rfl, hy, hz⟩ := (Assertion.mul_apply _ _ _).mp hx
  change partial_semigroup.mul y.basis z.basis = _
  rw [h y hy, h' z hz]

theorem footprint_pureA_sep {φ : Prop} (h : Footprint B A) : Footprint B (⌜φ⌝ * A) := by
  intro x hx
  obtain ⟨y, z, -, rfl, hy, hz⟩ := (Assertion.mul_apply _ _ _).mp hx
  have hy' : y = closedResource.empty :=
    Set.mem_singleton_iff.mp ((pureA_apply φ y).mp hy).2
  subst hy'
  exact (ClosedSet.bot_mul z.basis).trans (h z hz)

theorem idem_pt {O : Type} [ToSetter O σ a] (o : O) (v : a) : Idem (o ↦ₐ v) := by
  rintro x (rfl : x = (o ↦ v).1)
  exact (o ↦ v).2

theorem idem_sep (h : Idem A) (h' : Idem A') : Idem (A * A') := by
  intro x hx
  obtain ⟨y, z, hyz, rfl, hy, hz⟩ := (Assertion.mul_apply _ _ _).mp hx
  have hc : Function.Commute y.point z.point := PointedResource.commute_of_D hyz
  have hy' := congrFun (h y hy)
  have hz' := congrFun (h' z hz)
  simp only [Function.comp_apply] at hy' hz'
  funext t
  change y.point (z.point (y.point (z.point t))) = y.point (z.point t)
  rw [← hc.eq (z.point t), hz', hy']

theorem idem_pureA (φ : Prop) : Idem (⌜φ⌝ : Assertion (closedResource σ)) := by
  intro x hx
  rw [Set.mem_singleton_iff.mp ((pureA_apply φ x).mp hx).2]
  rfl

theorem footprint_iSup {ι : Sort*} {A : ι → Assertion (closedResource σ)}
    (h : ∀ i, Footprint B (A i)) : Footprint B (⨆ i, A i) := by
  intro x hx
  simp only [ConvolutionAlgebra.iSup_apply, iSup_Prop_eq] at hx
  obtain ⟨i, hi⟩ := hx
  exact h i x hi

theorem idem_iSup {ι : Sort*} {A : ι → Assertion (closedResource σ)} (h : ∀ i, Idem (A i)) :
    Idem (⨆ i, A i) := by
  intro x hx
  simp only [ConvolutionAlgebra.iSup_apply, iSup_Prop_eq] at hx
  obtain ⟨i, hi⟩ := hx
  exact h i x hi

/-- Staying put is within any footprint. -/
theorem movesWithin_diagonal : MovesWithin B (Set.diagonal σ) := by
  rintro ⟨s, t⟩ (rfl : s = t)
  exact ⟨id, id_mem B, rfl⟩

/-- A write through a setter is within its footprint. -/
theorem movesWithin_setterWrite {O : Type} [ToSetter O σ a] (o : O) (f : a → a) :
    MovesWithin (basis o) (setterWrite o f) :=
  fun _ hy => ⟨_, over_mem_basis o f, hy⟩

/-- A write through a lens is within its footprint. -/
theorem movesWithin_lensWrite (l : LawfulLens σ a) (f : a → a) :
    MovesWithin (basis l) (lensWrite l f) :=
  movesWithin_setterWrite l f

theorem movesWithin_lensMoves (l : LawfulLens σ a) (ρ : a → a → Prop) :
    MovesWithin (basis l) (lensMoves l ρ) := by
  rintro y ⟨b, -, hy⟩
  exact ⟨setTo l b, setTo_mem_basis l b, hy⟩

/-- A footprint found, as the one asked for. -/
theorem footprint_of_eq {B' : ClosedSet (commuteRel σ)} (h : Footprint B' A) (e : B' = B) :
    Footprint B A :=
  e ▸ h

theorem movesWithin_union {g₁ g₂ : Set (σ × σ)} (h₁ : MovesWithin B g₁) (h₂ : MovesWithin B g₂) :
    MovesWithin B (g₁ ∪ g₂) := by
  rintro y (hy | hy)
  · exact h₁ y hy
  · exact h₂ y hy

/-- Moves within part of a footprint are within the whole. -/
theorem movesWithin_mul_left {g : Set (σ × σ)} (h : MovesWithin B₁ g) :
    MovesWithin (partial_semigroup.mul B₁ B₂) g := by
  intro y hy
  obtain ⟨f, hf, hy⟩ := h y hy
  exact ⟨f, SymmRel.subset_polar_polar _ (Or.inl hf), hy⟩

theorem movesWithin_mul_right {g : Set (σ × σ)} (h : MovesWithin B₂ g) :
    MovesWithin (partial_semigroup.mul B₁ B₂) g := by
  intro y hy
  obtain ⟨f, hf, hy⟩ := h y hy
  exact ⟨f, SymmRel.subset_polar_polar _ (Or.inr hf), hy⟩

theorem local_owns {r : Set (σ × σ)} : Local r (Owns B) := by
  rintro x (rfl : x = ownsRes B)
  exact ⟨rfl, fun _ _ h => rfl⟩

/-! ### Relies from footprints

The environment of a thread owning the footprint `B` may move by any update commuting with it
(`outside B`): then what the thread owns, idempotently, is kept (`local_outside`), and the moves
of a thread owning a separate footprint are among those (`movesWithin_outside`). So the
rely-guarantee side conditions of threads in parallel follow from their preconditions'
separating, which the parallel rule assumes in them (`fTripleS_par_sep`). A rely keeping a
setter's focus contains the outside of its footprint (`outside_basis_subset_setterFixed`,
`outside_basis_subset_lensFixed`), so threads relying on that need no independence of their
setters stated. -/

/-- The moves of an environment leaving the footprint `B` alone: updates commuting with it. -/
def outside (B : ClosedSet (commuteRel σ)) : Set (σ × σ) :=
  {x | ∃ f ∈ (commuteRel σ).polar B.carrier, x.2 = f x.1}

instance : SetRel.IsRefl (outside B) := ⟨fun _ => ⟨id, id_mem_polar, rfl⟩⟩

instance : SetRel.IsTrans (outside B) :=
  ⟨fun a b c ⟨f, hf, hb⟩ ⟨g, hg, hc⟩ => ⟨g ∘ f,
    SymmRel.mem_polar.mpr fun h hh =>
      (SymmRel.mem_polar.mp hg h hh).comp_right (SymmRel.mem_polar.mp hf h hh),
    (show c = g b from hc).trans (congrArg g (show b = f a from hb))⟩⟩

/-- What owns the footprint `B`, idempotently, is kept where the environment leaves `B`
alone. -/
theorem local_outside (hF : Footprint B A) (hI : Idem A) : Local (outside B) A := fun x hx => by
  refine ⟨hI x hx, fun y ⟨f, hf, hy⟩ hfix => ?_⟩
  have hc : Function.Commute x.point f :=
    SymmRel.mem_polar.mp hf _ (hF x hx ▸ x.point_mem_basis)
  rw [hy, ← hfix, hc.eq]
  exact congrArg f (congrFun (hI x hx) y.1)

/-- The moves within a footprint separate from `B₁` leave `B₁` alone. -/
theorem movesWithin_outside {g : Set (σ × σ)} (hm : MovesWithin B₂ g) (hD : B₁ ## B₂) :
    g ⊆ outside B₁ := fun y hy => by
  obtain ⟨f, hf, hy⟩ := hm y hy
  exact ⟨f, SymmRel.mem_polar.mpr fun h hh => (SymmRel.mem_polar.mp (hD hh) f hf).symm, hy⟩

/-- The same, separation stated the other way round. -/
theorem movesWithin_outside' {g : Set (σ × σ)} (hm : MovesWithin B₂ g) (hD : B₂ ## B₁) :
    g ⊆ outside B₁ :=
  movesWithin_outside hm (ClosedSet.D_comm.mp hD)

/-- Leaving a setter's footprint alone keeps its focus. -/
theorem outside_basis_subset_setterFixed {O : Type} [ToSetter O σ a] (o : O) :
    outside (basis o) ⊆ setterFixed o := fun x ⟨f, hf, hx⟩ v h => by
  have hc : Function.Commute (setTo o v) f := SymmRel.mem_polar.mp hf _ (setTo_mem_basis o v)
  rw [hx, hc.eq, h]

/-- Leaving a lens's footprint alone fixes its focus. -/
theorem outside_basis_subset_lensFixed (l : LawfulLens σ a) : outside (basis l) ⊆ lensFixed l :=
  fun x hx => by
    have h := outside_basis_subset_setterFixed l hx (l.get x.1) (l.set_get x.1)
    change l.set x.2 (l.get x.1) = x.2 at h
    change l.get x.2 = l.get x.1
    rw [← h, l.get_set]

/-- Points-to beside `⊤`: the focus holds the value, and anything else. -/
theorem mem_embed_pt_sep_top {l : LawfulLens σ a} {v : a} {s : σ} :
    s ∈ embed ((l ↦ₐ v) * ⊤) ↔ l.get s = v := by
  rw [embed_sep_top, embed_pt]
  rfl

/-- An update in a footprint commutes with a resource compatible with it. -/
theorem commute_of_D_mem {o ρ : closedResource σ} (h : o ## ρ) {f : σ → σ}
    (hf : f ∈ o.basis.carrier) : Function.Commute ρ.point f :=
  h hf ρ.point_mem_basis

/-- An idempotent resource fixes what it describes. -/
theorem point_eq_of_mem_states {x : closedResource σ} (hx : x.point ∘ x.point = x.point)
    {s : σ} (hs : s ∈ states x) : x.point s = s :=
  (mem_states_iff hx).mp hs

/-- A lens with two values does not commute with itself. -/
theorem not_independent_self (l : LawfulLens σ a) (s : σ) {v w : a} (hvw : v ≠ w) :
    ¬ Independent l l := fun h => by
  have := congrArg l.get (h (fun _ => v) (fun _ => w) s)
  simp only [toSetter_lens_over, Lens.over, l.get_set] at this
  exact hvw this

variable {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set σ)] [SyncSteps C σ]

/-- From what describes no state, anything. -/
theorem rgTriple_bot_sep {r g : Set (σ × σ)} {β : Type} {m : Comp C β}
    {R : Assertion (closedResource σ)} {q : β → Set σ} : Comp.RGTriple r g (embed (⊥ * R)) m q :=
  Comp.RGTriple.conseq (by rw [sep_comm, sep_bot, embed_bot]) (fun _ => subset_rfl)
    Comp.RGTriple.of_empty

/-- From what describes no state, anything, by any family. -/
theorem fTriple_bot_sep {Fm : RGFamily C σ} {r g : Set (σ × σ)} {β : Type} {m : Comp C β}
    {R : Assertion (closedResource σ)} {q : β → Set σ} : Comp.FTriple Fm r g (embed (⊥ * R)) m q :=
  Comp.FTriple.conseq (by rw [sep_comm, sep_bot, embed_bot]) (fun _ => subset_rfl)
    Comp.FTriple.of_empty

/-- Parallel composition: from the threads' preconditions separated, the threads'
postconditions separated, keeping any frame the environment keeps. Each thread is given by its
triple with the frame `⊤`; it owns a footprint, moves within it, and relies on the environment
and the other's guarantee where the footprints separate, as they do wherever the precondition
holds: so the other's moves leave its footprint alone (`movesWithin_outside`). For any family:
total, or partial; the composition steps where either thread does. -/
theorem fTripleS_par_sep [InfiniteSync C σ] {β₁ β₂ : Type} [Nonempty β₁] [Nonempty β₂]
    {m₁ : Comp C β₁} {m₂ : Comp C β₂} {r g r₁ r₂ g₁ g₂ : Set (σ × σ)}
    {P₁ P₂ : Assertion (closedResource σ)} {Q₁ : β₁ → Assertion (closedResource σ)}
    {Q₂ : β₂ → Assertion (closedResource σ)}
    {Fm : RGFamily C σ} {S₁ : β₁ → Bool} {S₂ : β₂ → Bool}
    (h₁ : Comp.FTripleS Fm false r₁ g₁ (embed (P₁ * ⊤)) m₁ S₁ fun b => embed (Q₁ b * ⊤))
    (h₂ : Comp.FTripleS Fm false r₂ g₂ (embed (P₂ * ⊤)) m₂ S₂ fun b => embed (Q₂ b * ⊤))
    (hP₁ : Footprint B₁ P₁) (hP₂ : Footprint B₂ P₂) (hQ₁ : ∀ b, Footprint B₁ (Q₁ b))
    (hQ₂ : ∀ b, Footprint B₂ (Q₂ b)) (hI₁ : ∀ b, Idem (Q₁ b)) (hI₂ : ∀ b, Idem (Q₂ b))
    (hm₁ : MovesWithin B₁ g₁) (hm₂ : MovesWithin B₂ g₂)
    (hr₁ : B₁ ## B₂ → r ∪ g₂ ⊆ r₁) (hr₂ : B₁ ## B₂ → r ∪ g₁ ⊆ r₂) (hg : g₁ ∪ g₂ ⊆ g)
    (R : Assertion (closedResource σ)) :
    Comp.FTripleS Fm false (frameRely r R) g (embed (P₁ * P₂ * R)) (Comp.par m₁ m₂)
      (fun b => S₁ b.1 || S₂ b.2) fun b => embed (Q₁ b.1 * Q₂ b.2 * R) := by
  have hr' : frameRely r R ⊆ r := frameRely_subset
  have hR : StableFrame (frameRely r R) R := stableFrame_frameRely
  generalize frameRely r R = r' at hr' hR
  -- Separated preconditions own disjoint footprints, or describe no state.
  by_cases hB : B₁ ## B₂
  swap
  · refine Comp.FTripleS.conseq (fun s hs => ?_) (fun _ => subset_rfl) Comp.FTripleS.of_empty
    obtain ⟨x, hx, -⟩ := hs
    obtain ⟨y, ρ, -, rfl, hy, -⟩ := (Assertion.mul_apply _ _ _).mp hx
    obtain ⟨p₁, p₂, h12, rfl, hp₁, hp₂⟩ := (Assertion.mul_apply _ _ _).mp hy
    exact (hB (by
      have : p₁.basis ## p₂.basis := h12
      rwa [hP₁ p₁ hp₁, hP₂ p₂ hp₂] at this)).elim
  -- Each thread, at the frame `⊤`, in parallel.
  have t := Comp.FTripleS.par (r := r') h₁ h₂
    ((Set.union_subset_union_left _ hr').trans (hr₁ hB))
    ((Set.union_subset_union_left _ hr').trans (hr₂ hB)) subset_rfl
  -- The frame beside the owned footprints: an invariant.
  let B := partial_semigroup.mul B₁ B₂
  have hinv : Stable (embed (Owns B * R)) (r' ∪ (g₁ ∪ g₂)) := by
    rintro y (hy | hy | hy) hs
    · exact hR _ local_owns y hy hs
    all_goals
      obtain ⟨f, hf, hy2⟩ := by first | exact hm₁ y hy | exact hm₂ y hy
      obtain ⟨x, hx, w, hw⟩ := hs
      obtain ⟨o, ρ, hoρ, rfl, (rfl : o = ownsRes B), hρ⟩ := (Assertion.mul_apply _ _ _).mp hx
      have hfB : f ∈ B.carrier := SymmRel.subset_polar_polar _ (by first
        | exact Or.inl hf | exact Or.inr hf)
      refine ⟨_, (Assertion.mul_apply _ _ _).mpr ⟨_, ρ, hoρ, rfl, rfl, hρ⟩, f w, ?_⟩
      change id (ρ.point (f w)) = y.2
      rw [hy2, ← hw, (commute_of_D_mem hoρ hfB).eq]
      rfl
  refine Comp.FTripleS.mono_rg subset_rfl hg
    (Comp.FTripleS.conseq ?_ ?_ (Comp.FTripleS.inv hinv t))
  · -- From the separated preconditions: each thread's, and the invariant.
    intro s hs
    refine ⟨⟨embed_mono (?_ : P₁ * P₂ * R ≤ P₁ * ⊤) hs,
      embed_mono (?_ : P₁ * P₂ * R ≤ P₂ * ⊤) hs⟩, ?_⟩
    · rw [sep_assoc]
      exact sep_mono_right le_top
    · rw [sep_comm P₁, sep_assoc]
      exact sep_mono_right le_top
    obtain ⟨x, hx, t, ht⟩ := hs
    obtain ⟨y, ρ, hyρ, rfl, hy, hρ⟩ := (Assertion.mul_apply _ _ _).mp hx
    obtain ⟨p₁, p₂, h12, rfl, hp₁, hp₂⟩ := (Assertion.mul_apply _ _ _).mp hy
    have hbasis : (partial_semigroup.mul p₁ p₂).basis = B := by
      change partial_semigroup.mul p₁.basis p₂.basis = _
      rw [hP₁ p₁ hp₁, hP₂ p₂ hp₂]
    have hoρ : ownsRes B ## ρ := by
      have : (partial_semigroup.mul p₁ p₂).basis ## ρ.basis := hyρ
      rwa [hbasis] at this
    refine ⟨_, (Assertion.mul_apply _ _ _).mpr ⟨_, ρ, hoρ, rfl, rfl, hρ⟩,
      (partial_semigroup.mul p₁ p₂).point t, ?_⟩
    rw [← ht]
    exact ((PointedResource.commute_of_D hyρ).eq t).symm
  · -- To the separated postconditions: the threads' merge beside the frame.
    rintro ⟨b₁, b₂⟩ s ⟨⟨hs₁, hs₂⟩, hs⟩
    obtain ⟨q₁, hq₁, hs₁⟩ := (embed_mul_subset _ _ hs₁).1
    obtain ⟨q₂, hq₂, hs₂⟩ := (embed_mul_subset _ _ hs₂).1
    obtain ⟨x, hx, w, hw⟩ := hs
    obtain ⟨o, ρ, hoρ, rfl, (rfl : o = ownsRes B), hρ⟩ := (Assertion.mul_apply _ _ _).mp hx
    have h12 : q₁ ## q₂ := by
      change q₁.basis ## q₂.basis
      rwa [hQ₁ b₁ q₁ hq₁, hQ₂ b₂ q₂ hq₂]
    have h12ρ : partial_semigroup.mul q₁ q₂ ## ρ := by
      change partial_semigroup.mul q₁.basis q₂.basis ## ρ.basis
      rw [hQ₁ b₁ q₁ hq₁, hQ₂ b₂ q₂ hq₂]
      exact hoρ
    refine ⟨_, (Assertion.mul_apply _ _ _).mpr ⟨_, ρ, h12ρ, rfl,
      (Assertion.mul_apply _ _ _).mpr ⟨q₁, q₂, h12, rfl, hq₁, hq₂⟩, hρ⟩, w, ?_⟩
    change q₁.point (q₂.point (ρ.point w)) = s
    have hw' : ρ.point w = s := hw
    rw [hw', point_eq_of_mem_states (hI₂ b₂ q₂ hq₂) hs₂,
      point_eq_of_mem_states (hI₁ b₁ q₁ hq₁) hs₁]

/-- Parallel composition by any family (`fTripleS_par_sep`), the threads taking no step asked. -/
theorem fTriple_par_sep [InfiniteSync C σ] {β₁ β₂ : Type} [Nonempty β₁] [Nonempty β₂]
    {m₁ : Comp C β₁} {m₂ : Comp C β₂} {r g r₁ r₂ g₁ g₂ : Set (σ × σ)}
    {P₁ P₂ : Assertion (closedResource σ)} {Q₁ : β₁ → Assertion (closedResource σ)}
    {Q₂ : β₂ → Assertion (closedResource σ)} {Fm : RGFamily C σ}
    (h₁ : Comp.FTriple Fm r₁ g₁ (embed (P₁ * ⊤)) m₁ fun b => embed (Q₁ b * ⊤))
    (h₂ : Comp.FTriple Fm r₂ g₂ (embed (P₂ * ⊤)) m₂ fun b => embed (Q₂ b * ⊤))
    (hP₁ : Footprint B₁ P₁) (hP₂ : Footprint B₂ P₂) (hQ₁ : ∀ b, Footprint B₁ (Q₁ b))
    (hQ₂ : ∀ b, Footprint B₂ (Q₂ b)) (hI₁ : ∀ b, Idem (Q₁ b)) (hI₂ : ∀ b, Idem (Q₂ b))
    (hm₁ : MovesWithin B₁ g₁) (hm₂ : MovesWithin B₂ g₂)
    (hr₁ : B₁ ## B₂ → r ∪ g₂ ⊆ r₁) (hr₂ : B₁ ## B₂ → r ∪ g₁ ⊆ r₂) (hg : g₁ ∪ g₂ ⊆ g)
    (R : Assertion (closedResource σ)) :
    Comp.FTriple Fm (frameRely r R) g (embed (P₁ * P₂ * R)) (Comp.par m₁ m₂)
      fun b => embed (Q₁ b.1 * Q₂ b.2 * R) :=
  fTripleS_par_sep (fTripleS_of_fTriple h₁) (fTripleS_of_fTriple h₂) hP₁ hP₂ hQ₁ hQ₂ hI₁ hI₂
    hm₁ hm₂ hr₁ hr₂ hg R

/-- Parallel composition of total triples (`fTriple_par_sep`). -/
theorem rgTriple_par_sep [InfiniteSync C σ] {β₁ β₂ : Type} [Nonempty β₁] [Nonempty β₂]
    {m₁ : Comp C β₁} {m₂ : Comp C β₂} {r g r₁ r₂ g₁ g₂ : Set (σ × σ)}
    {P₁ P₂ : Assertion (closedResource σ)} {Q₁ : β₁ → Assertion (closedResource σ)}
    {Q₂ : β₂ → Assertion (closedResource σ)}
    (h₁ : Comp.RGTriple r₁ g₁ (embed (P₁ * ⊤)) m₁ fun b => embed (Q₁ b * ⊤))
    (h₂ : Comp.RGTriple r₂ g₂ (embed (P₂ * ⊤)) m₂ fun b => embed (Q₂ b * ⊤))
    (hP₁ : Footprint B₁ P₁) (hP₂ : Footprint B₂ P₂) (hQ₁ : ∀ b, Footprint B₁ (Q₁ b))
    (hQ₂ : ∀ b, Footprint B₂ (Q₂ b)) (hI₁ : ∀ b, Idem (Q₁ b)) (hI₂ : ∀ b, Idem (Q₂ b))
    (hm₁ : MovesWithin B₁ g₁) (hm₂ : MovesWithin B₂ g₂)
    (hr₁ : B₁ ## B₂ → r ∪ g₂ ⊆ r₁) (hr₂ : B₁ ## B₂ → r ∪ g₁ ⊆ r₂) (hg : g₁ ∪ g₂ ⊆ g)
    (R : Assertion (closedResource σ)) :
    Comp.RGTriple (frameRely r R) g (embed (P₁ * P₂ * R)) (Comp.par m₁ m₂)
      fun b => embed (Q₁ b.1 * Q₂ b.2 * R) :=
  fTriple_par_sep (Fm := rgtFamily) h₁ h₂ hP₁ hP₂ hQ₁ hQ₂ hI₁ hI₂ hm₁ hm₂ hr₁ hr₂ hg R

end SepRG
