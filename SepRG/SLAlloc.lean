import SepRG.SLTriple
import SepRG.Memory

/-!
# Creating objects in separation logic

An address the runtime may allocate must be owned by nobody: otherwise a frame could claim its
contents, and a new object there would not separate from it. So the free addresses are owned,
by the pool: `Pool A` says the allocated addresses are exactly the finite set `A`, and owns
which addresses are allocated and the contents of every address outside `A` (`poolLens`). No
frame beside it can claim a free address, and the runtime's choice, a region clear of the
allocated addresses, is the pool's. There is one memory, so one pool, for objects of every
type.

Creating an object splits its region off the pool: from `Pool A`, it returns a reference whose
region is clear of `A`, and ends in `r ↦ v ∗ Pool (A ∪ region r)` (`create_sl`). The split needs
no equality of resources, only that the object's and the smaller pool's footprints lie in the
pool's (`basis_ref_subset_pool`, `basis_pool_mono`) and are independent
(`independent_ref_pool`), and that the step is the pool's update (`create_step`). The layout is
otherwise unseen: if it leaves padding, the object's padding is what its region held, which the
pool owned.

The environment must leave the pool alone: the rely is within `lensFixed (poolLens A)`. So one
thread owns the allocator; threads allocating in parallel would share it.
-/

namespace SepRG

open SepAlg Optics RGAlgebra PointedResource closedResource LensRes

-- References have no decidable equality, nor sets decidable membership: reasoning is classical.
set_option linter.style.openClassical false

open Classical

/-! ### Lenses through lenses -/

theorem over_lensComp {σ T U : Type} (L : LawfulLens σ T) (m : LawfulLens T U) (g : U → U) :
    (lensComp L m).over g = L.over (m.over g) := rfl

theorem over_comp {σ T : Type} (L : LawfulLens σ T) (a b : T → T) :
    L.over a ∘ L.over b = L.over (a ∘ b) := by
  funext s
  simp only [Function.comp_apply, Lens.over, L.get_set, L.set_set]

/-- Independent lenses stay independent through a lens. -/
theorem Independent.through {σ T a b : Type} (L : LawfulLens σ T) {l : LawfulLens T a}
    {m : LawfulLens T b} (h : Independent l m) : Independent (lensComp L l) (lensComp L m) :=
  fun g g' s => by
    have e : l.over g ∘ m.over g' = m.over g' ∘ l.over g := funext fun t => h g g' t
    rw [toSetter_lens_over, toSetter_lens_over, over_lensComp, over_lensComp]
    calc L.over (l.over g) (L.over (m.over g') s) = L.over (l.over g ∘ m.over g') s :=
          congrFun (over_comp L _ _) s
      _ = L.over (m.over g' ∘ l.over g) s := by rw [e]
      _ = L.over (m.over g') (L.over (l.over g) s) := (congrFun (over_comp L _ _) s).symm

/-- A part of a lens independent of another is too. -/
theorem Independent.comp_left {σ T a b : Type} {l : LawfulLens σ T} {m : LawfulLens σ b}
    (n : LawfulLens T a) (h : Independent l m) : Independent (lensComp l n) m :=
  fun g g' => h (n.over g) g'

/-- A lens all of whose updates are another's has its footprint within the other's. -/
theorem basis_subset {σ a b : Type} {l : LawfulLens σ a} {m : LawfulLens σ b}
    (h : ∀ g, ∃ g', l.over g = m.over g') : (basis l).carrier ⊆ (basis m).carrier := by
  change (commuteRel σ).polar ((commuteRel σ).polar (footprint l)) ⊆
    (commuteRel σ).polar ((commuteRel σ).polar (footprint m))
  refine SymmRel.polar_anti (SymmRel.polar_anti ?_)
  rintro _ ⟨g, rfl⟩
  obtain ⟨g', e⟩ := h g
  exact ⟨g', e.symm⟩

/-- A part of a lens has its footprint within the lens's. -/
theorem basis_comp_subset {σ T a : Type} (l : LawfulLens σ T) (n : LawfulLens T a) :
    (basis (lensComp l n)).carrier ⊆ (basis l).carrier :=
  basis_subset fun g => ⟨n.over g, rfl⟩

/-! ### The pool, in memory -/

variable {Addr V : Type}

/-- Which addresses are allocated, and the contents of every address outside `A`. -/
noncomputable def memPool (A : Set Addr) :
    LawfulLens (Mem Addr V) (Set Addr × ({d // d ∉ A} → V)) where
  get m := (m.alloc, fun d => m.val d.1)
  set m p := ⟨fun d => if hd : d ∈ A then m.val d else p.2 ⟨d, hd⟩, p.1⟩
  get_set m p := by
    obtain ⟨S, F⟩ := p
    refine Prod.ext rfl (funext fun d => ?_)
    exact dite_eq_right_of_eq_false (eq_false d.2)
  set_get m := by
    cases m
    congr 1
    funext d
    by_cases hd : d ∈ A <;> simp [hd]
  set_set m p q := by
    congr 1
    funext d
    by_cases hd : d ∈ A <;> simp [hd]

@[simp] theorem memPool_get (A : Set Addr) (m : Mem Addr V) :
    (memPool A).get m = (m.alloc, fun d => m.val d.1) := rfl

@[simp] theorem memPool_set (A : Set Addr) (m : Mem Addr V) p :
    (memPool A).set m p = ⟨fun d => if hd : d ∈ A then m.val d else p.2 ⟨d, hd⟩, p.1⟩ := rfl

theorem regionLens_get (R : Set Addr) (m : Mem Addr V) :
    (regionLens R).get m = fun d => m.val d.1 := rfl

theorem regionLens_set (R : Set Addr) (m : Mem Addr V) (g : R → V) :
    (regionLens R).set m g = ⟨fun d => if h : d ∈ R then g ⟨d, h⟩ else m.val d, m.alloc⟩ := rfl

variable {A B R : Set Addr}

/-- A free region's updates are the pool's. -/
theorem region_over_pool (h : Disjoint R A) (g : (R → V) → (R → V)) :
    ∃ g', (regionLens R).over g = (memPool A).over g' := by
  refine ⟨fun p => (p.1, fun d => if hR : d.1 ∈ R then
    g (fun e => p.2 ⟨e.1, Set.disjoint_left.mp h e.2⟩) ⟨d.1, hR⟩ else p.2 d), ?_⟩
  funext m
  simp only [Lens.over, regionLens_get, regionLens_set, memPool_get, memPool_set]
  congr 1
  funext d
  by_cases hdA : d ∈ A
  · have hdR : d ∉ R := fun hR => Set.disjoint_left.mp h hR hdA
    simp [hdA, hdR]
  · by_cases hdR : d ∈ R <;> simp [hdA, hdR]

/-- A larger pool's updates are the pool's. -/
theorem pool_mono_over (hAB : A ⊆ B) (g : Set Addr × ({d // d ∉ B} → V) →
    Set Addr × ({d // d ∉ B} → V)) : ∃ g', (memPool B).over g = (memPool A).over g' := by
  refine ⟨fun p =>
    ((g (p.1, fun d => p.2 ⟨d.1, fun h => d.2 (hAB h)⟩)).1,
     fun d => if hB : d.1 ∈ B then p.2 d else
      (g (p.1, fun d => p.2 ⟨d.1, fun h => d.2 (hAB h)⟩)).2 ⟨d.1, hB⟩), ?_⟩
  funext m
  simp only [Lens.over, memPool_get, memPool_set]
  congr 1
  funext d
  by_cases hdB : d ∈ B
  · by_cases hdA : d ∈ A <;> simp [hdA, hdB]
  · have hdA : d ∉ A := fun h => hdB (hAB h)
    simp [hdA, hdB]

/-- A region within a larger pool's allocated addresses is independent of it. -/
theorem independent_region_pool (hRB : R ⊆ B) :
    Independent (regionLens (V := V) R) (memPool B) := by
  intro g g' m
  have hp : (fun d : {d // d ∉ B} =>
      (if h : d.1 ∈ R then g (fun e => m.val e.1) ⟨d.1, h⟩ else m.val d.1)) =
      fun d => m.val d.1 :=
    funext fun d => dite_eq_right fun h => d.2 (hRB h)
  have hr : (fun e : R => (if hd : e.1 ∈ B then m.val e.1 else
      (g' (m.alloc, fun d => m.val d.1)).2 ⟨e.1, hd⟩)) = fun e => m.val e.1 :=
    funext fun e => dite_eq_left (hRB e.2)
  simp only [toSetter_lens_over, Lens.over, regionLens_get, regionLens_set, memPool_get,
    memPool_set, hp, hr]
  congr 1
  funext d
  by_cases hdR : d ∈ R
  · simp [hdR, hRB hdR]
  · by_cases hdB : d ∈ B <;> simp [hdR, hdB]

/-- The pool without a region, holding what it held. -/
def poolRest (f : {d // d ∉ A} → V) : {d // d ∉ A ∪ R} → V :=
  fun d => f ⟨d.1, fun h => d.2 (Or.inl h)⟩

/-- What a free region held, from the pool. -/
def regionOf (h : Disjoint R A) (f : {d // d ∉ A} → V) : R → V :=
  fun e => f ⟨e.1, Set.disjoint_left.mp h e.2⟩

/-- Creating an object in a free region, in memory: the pool's update, with the region holding
what it held, then the object's. -/
theorem mem_create_identity {T : Type} (h : Disjoint R A) (view : LawfulLens (R → V) T)
    (k : Mem Addr V) (f : {d // d ∉ A} → V) (v : T) :
    (lensComp (regionLens R) view).set
        ((memPool (A ∪ R)).set ((regionLens R).set k (regionOf h f)) (A ∪ R, poolRest f)) v =
      (Mem.allocLens Addr V).set ((lensComp (regionLens R) view).set ((memPool A).set k (A, f)) v)
        (((memPool A).set k (A, f)).alloc ∪ R) := by
  have e₁ : (regionLens R).get
      ((memPool (A ∪ R)).set ((regionLens R).set k (regionOf h f)) (A ∪ R, poolRest f)) =
      regionOf h f := by
    funext e
    simp [regionLens_get, regionLens_set, e.2]
  have e₂ : (regionLens R).get ((memPool A).set k (A, f)) = regionOf h f := by
    funext e
    have : e.1 ∉ A := Set.disjoint_left.mp h e.2
    simp [regionLens_get, this, regionOf]
  rw [lensComp_set, lensComp_set, e₁, e₂]
  simp only [regionLens_set, memPool_set, Mem.allocLens_set]
  congr 1
  funext d
  by_cases hdR : d ∈ R
  · simp [hdR]
  · by_cases hdA : d ∈ A
    · simp [hdR, hdA]
    · simp [hdR, hdA, poolRest]

/-! ### In a world with a memory -/

variable {W α : Type} [HasMem W Addr V] [RefLayout α Addr V]

/-- The pool, through the world's memory. -/
noncomputable def poolLens (A : Set Addr) : LawfulLens W (Set Addr × ({d // d ∉ A} → V)) :=
  lensComp HasMem.mem (memPool A)

/-- The pool: the allocated addresses are exactly the finite set `A`, and the free ones are
owned, whatever they hold. -/
def Pool (A : Set Addr) : Assertion (closedResource W) :=
  ⨆ f : {d // d ∉ A} → V, ⌜A.Finite⌝ * (poolLens A ↦ₐ (A, f))

/-- A region of the world's memory. -/
noncomputable def regionW (R : Set Addr) : LawfulLens W (R → V) :=
  lensComp HasMem.mem (regionLens R)

theorem basis_regionW_subset_pool (h : Disjoint R A) :
    (basis (regionW (W := W) R)).carrier ⊆ (basis (poolLens (W := W) A)).carrier :=
  basis_subset fun g => by
    obtain ⟨g', e⟩ := region_over_pool h g
    exact ⟨g', by rw [regionW, over_lensComp, e]; rfl⟩

/-- An object in a free region has its updates in the pool's. -/
theorem basis_ref_subset_pool (r : IO.Ref α) (h : Disjoint (refRegion r) A) :
    (basis (refLens (W := W) r)).carrier ⊆ (basis (poolLens (W := W) A)).carrier :=
  (basis_subset fun g => ⟨(RefLayout.layout (α := α)).view (RefLayout.addr r) |>.over g, rfl⟩ :
    (basis (refLens (W := W) r)).carrier ⊆ (basis (regionW (W := W) (refRegion r))).carrier).trans
    (basis_regionW_subset_pool h)

/-- A larger pool's updates are the pool's. -/
theorem basis_pool_mono (hAB : A ⊆ B) :
    (basis (poolLens (W := W) B)).carrier ⊆ (basis (poolLens (W := W) A)).carrier :=
  basis_subset fun g => by
    obtain ⟨g', e⟩ := pool_mono_over (V := V) hAB g
    exact ⟨g', by rw [poolLens, over_lensComp, e]; rfl⟩

/-- An object within a larger pool's allocated addresses is independent of it. -/
theorem independent_ref_pool (r : IO.Ref α) (h : refRegion r ⊆ B) :
    Independent (refLens (W := W) r) (poolLens (W := W) B) :=
  Independent.through HasMem.mem (Independent.comp_left
    ((RefLayout.layout (α := α)).view (RefLayout.addr r)) (independent_region_pool h))

/-- Creating an object in a free region from the pool beside `F`: the region is split off the
pool, allocated, and the object written. -/
theorem create_step {F : Assertion (closedResource W)} {f : {d // d ∉ A} → V} {v : α} {s : W}
    (r : IO.Ref α) (hr : Disjoint (refRegion r) A)
    (hs : s ∈ embed ((poolLens A ↦ₐ (A, f)) * F)) :
    allocLensW.set ((refLens r).set s v) (memAlloc s ∪ refRegion r) ∈
      embed ((refLens r ↦ₐ v) *
        (poolLens (A ∪ refRegion r) ↦ₐ (A ∪ refRegion r, poolRest f)) * F) := by
  obtain ⟨x, hx, t, ht⟩ := hs
  obtain ⟨p, ρ, hpρ, rfl, hp, hρ⟩ := (Assertion.mul_apply _ _ _).mp hx
  rw [pt_apply] at hp
  subst hp
  have h12 : ((refLens (W := W) r ↦ v).1 : closedResource W) ##
      (poolLens (W := W) (A ∪ refRegion r) ↦ (A ∪ refRegion r, poolRest f)).1 :=
    (mapsTo_D_iff _ _ _ _).mpr (independent_ref_pool r Set.subset_union_right)
  have h12ρ : partial_semigroup.mul (refLens (W := W) r ↦ v).1
      (poolLens (W := W) (A ∪ refRegion r) ↦ (A ∪ refRegion r, poolRest f)).1 ## ρ :=
    ClosedSet.D_mul_left.mpr ⟨fun _ hg => hpρ (basis_ref_subset_pool r hr hg),
      fun _ hg => hpρ (basis_pool_mono Set.subset_union_left hg)⟩
  -- The region keeps what it held: the frame's resources commute with updating it.
  let U := setTo (regionW (W := W) (refRegion r)) (regionOf hr f)
  have hU : ρ.point (U t) = U (ρ.point t) :=
    hpρ (basis_regionW_subset_pool hr (setTo_mem_basis _ _)) ρ.point_mem_basis t
  refine ⟨_, (Assertion.mul_apply _ _ _).mpr ⟨_, ρ, h12ρ, rfl,
    (Assertion.mul_apply _ _ _).mpr ⟨_, _, h12, rfl, (pt_apply _ _ _).mpr rfl,
      (pt_apply _ _ _).mpr rfl⟩, hρ⟩, U t, ?_⟩
  subst ht
  change (refLens r).set ((poolLens (A ∪ refRegion r)).set (ρ.point (U t))
      (A ∪ refRegion r, poolRest f)) v =
    allocLensW.set ((refLens r).set ((poolLens A).set (ρ.point t) (A, f)) v)
      (memAlloc ((poolLens A).set (ρ.point t) (A, f)) ∪ refRegion r)
  rw [hU]
  simp only [U, setTo_lens, refLens, poolLens, regionW, allocLensW, memAlloc, lensComp_set,
    LawfulLens.get_set, LawfulLens.set_set]
  congr 1
  exact mem_create_identity hr _ _ f v

/-- What the pool fixes. -/
theorem fixed_of_pool {r : Set (W × W)} (hr : r ⊆ lensFixed (poolLens (W := W) A)) {x : W × W}
    (hx : x ∈ r) : (HasMem.mem.get x.2).alloc = (HasMem.mem.get x.1).alloc ∧
      ∀ d ∉ A, (HasMem.mem.get x.2).val d = (HasMem.mem.get x.1).val d := by
  have e := hr hx
  simp only [lensFixed, Set.mem_ofPred_eq, poolLens, lensComp_get, memPool_get,
    Prod.mk.injEq] at e
  exact ⟨e.1, fun d hd => congrFun e.2 ⟨d, hd⟩⟩

/-- A pure fact beside local parts is local. -/
theorem local_pureA_sep {σ : Type} {r : Set (σ × σ)} {φ : Prop}
    {X : Assertion (closedResource σ)} (h : φ → Local r X) : Local r (⌜φ⌝ * X) := by
  intro x hx
  obtain ⟨y, z, hyz, rfl, hy, hz⟩ := (Assertion.mul_apply _ _ _).mp hx
  obtain ⟨hφ, hy⟩ := (pureA_apply φ y).mp hy
  rw [partial_monoid.unit_addL hy hyz]
  exact h hφ z hz

/-- The pool, where the environment leaves it alone, is local; and so is a larger one. -/
theorem local_pool {r : Set (W × W)} (hAB : A ⊆ B)
    (hr : r ⊆ lensFixed (poolLens (W := W) A)) : Local r (Pool (W := W) B) :=
  local_iSup fun _ => local_sep (local_pureA _) (local_pt fun x hx => by
    obtain ⟨h₁, h₂⟩ := fixed_of_pool hr hx
    simp only [poolLens, lensComp_get, memPool_get, h₁, Prod.mk.injEq, true_and]
    funext d
    exact h₂ d.1 fun h => d.2 (hAB h))

/-- An object in a free region, where the environment leaves the pool alone, is local. -/
theorem local_ref {r : Set (W × W)} (hr : r ⊆ lensFixed (poolLens (W := W) A)) (c : IO.Ref α)
    (hc : Disjoint (refRegion c) A) (v : α) : Local r (refLens (W := W) c ↦ₐ v) :=
  local_pt fun x hx => by
    have h₂ := (fixed_of_pool hr hx).2
    change ((RefLayout.layout (α := α)).view _).get ((regionLens _).get (HasMem.mem.get x.2)) =
      ((RefLayout.layout (α := α)).view _).get ((regionLens _).get (HasMem.mem.get x.1))
    congr 1
    funext e
    exact h₂ e.1 (Set.disjoint_left.mp hc e.2)

/-- The pool beside a frame: the pool's contents, its finiteness, and the state described. -/
theorem mem_pool_sep {F : Assertion (closedResource W)} {s : W}
    (hs : s ∈ embed (Pool A * F)) : ∃ f, A.Finite ∧ memAlloc s = A ∧
      s ∈ embed ((poolLens A ↦ₐ (A, f)) * F) := by
  rw [Pool, exists_sep, embed_gc.l_iSup] at hs
  obtain ⟨f, hf⟩ := Set.mem_iUnion.mp hs
  rw [sep_assoc] at hf
  obtain ⟨hfin, hf⟩ := mem_embed_pureA_sep hf
  have := get_of_mem_embed_pt hf
  exact ⟨f, hfin, congrArg Prod.fst this, hf⟩

variable {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set W)] [SyncSteps C W]

/-- Creating an object splits a free region off the pool, where the environment leaves the
pool alone. -/
@[rg_spec]
theorem create_sl (A : Set Addr) (v : α) : ∀ R,
    Comp.RGTriple (frameRely (lensFixed (poolLens (W := W) A)) R) Set.univ (embed (Pool A * R))
      (MonadAlloc.alloc v : Comp C (IO.Ref α))
      fun r => embed (⌜Disjoint (refRegion r) A⌝ * ((refLens r ↦ₐ v) * Pool (A ∪ refRegion r)) *
        R) := by
  intro_frame F r' hr' hF
  have : Nonempty (IO.Ref α) :=
    let ⟨a, _⟩ := (RefLayout.layout (α := α)).fits ∅ Set.finite_empty
    ⟨(RefLayout.addr (α := α)).symm a⟩
  rw [Comp.monadAllocMem_alloc]
  refine Comp.RGTriple.atomicRelAssert (fun _ => Set.subset_univ _)
    (stable_of_frame hF rfl (local_pool subset_rfl hr')) (fun s hs => ?_) (fun c => ?_)
    (fun c x hx h₁ => ?_)
  · -- Finitely many allocated: room for an object.
    obtain ⟨_, hfin, halloc, _⟩ := mem_pool_sep hs
    obtain ⟨a, ha⟩ := (RefLayout.layout (α := α)).fits A hfin
    refine ⟨(RefLayout.addr (α := α)).symm a, ?_⟩
    rw [halloc]
    simpa [refRegion] using ha
  · -- What creating ends in, a free region split off the pool, is stable.
    exact stable_of_frame hF rfl (local_pureA_sep fun hc =>
      local_sep (local_ref hr' c hc v) (local_pool Set.subset_union_left hr'))
  · -- The step: the region split off the pool.
    obtain ⟨f, hfin, halloc, hs⟩ := mem_pool_sep h₁
    obtain ⟨hc, hx2⟩ := hx
    rw [halloc] at hc
    rw [hx2]
    have := create_step (v := v) c hc hs
    refine embed_mono (sep_mono_left ?_) this
    rw [pureA_sep_of hc]
    refine sep_mono_right (le_trans ?_ (le_iSup _ (poolRest f)))
    rw [pureA_sep_of (show (A ∪ refRegion c).Finite from
      hfin.union ((RefLayout.layout (α := α)).region_finite _))]

/-- The same, at the model of creating. -/
@[rg_spec]
theorem create_sl' (A : Set Addr) (v : α) : ∀ R,
    Comp.RGTriple (frameRely (lensFixed (poolLens (W := W) A)) R) Set.univ (embed (Pool A * R))
      (Comp.atomicRelAssert (C := C)
        {w : W | ∃ r : IO.Ref α, Disjoint (refRegion r) (memAlloc w)}
        fun r => {x | Disjoint (refRegion r) (memAlloc x.1) ∧
          x.2 = allocLensW.set ((refLens r).set x.1 v) (memAlloc x.1 ∪ refRegion r)})
      fun r => embed (⌜Disjoint (refRegion r) A⌝ * ((refLens r ↦ₐ v) * Pool (A ∪ refRegion r)) *
        R) :=
  create_sl A v

end SepRG
