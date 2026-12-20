import SepRG.SLRel
import RGAlgebra.Presheaf.DataReif
import SepAlg.LensSplit

/-!
# Couplings as separation-logic assertions

A coupling of a concrete data structure on `γ` with an abstract one on `α` is a relation on
`γ × α` (`RGAlgebra.Implements.of_sim`). Here it is a separation-logic assertion on the joint
state (`Coupling`), its relation its states (`embed`). Its cells pair a lens of the user's on
the concrete side with one on the abstract side (`both`), and the coupling of a pair relates
their values: `cell l m r` says the concrete cell `l` holds `r v` where the abstract cell `m`
holds `v`. A coupling of several data structures is the separating conjunction of theirs.

The simulation asks, from a coupled state, that each concrete step be matched by an abstract one
to a coupled state. Asked beside every frame, with the joint step, concrete and abstract
together, keeping the coupling and the frame (`slRel P P`), it is a *local simulation*
(`LocalSim`). Then:

* it frames (`LocalSim.frame`): a local simulation under `P` is one under `P ∗ F`, whatever `F`
  says of the rest of either state;
* it splits by ownership (`LocalSim.sep`): local simulations of two couplings, each of the steps
  on its own cells, combine into one of their separating conjunction. Two data structures in one
  state are refined each under its own coupling, with no product decomposition of the states;
* it is the simulation data refinement asks for (`LocalSim.sim`).

A write of a concrete cell, matched by a write of the abstract cell it is coupled to, is
simulated under their coupling when the writes agree through it (`LocalSim.cell`).

The observable parts of the two sides agree when they are a cell coupled by equality
(`obsAgree`). Then the coupling relates them (`obs_of_mem`), and changing them alike on both
sides, as the environment of a block does, keeps it (`set_obs_mem`): the side conditions of
data refinement about the observable part are discharged by the coupling's shape
(`Implements.of_localSim`, and `LocalSim.simObs` for `dr_vcgen sim`).

## Main definitions

* `both l m` : a concrete and an abstract lens, as one lens of the joint state.
* `Coupling γ α` : an assertion on the joint state.
* `cell l m r` : the concrete cell holds `r v` where the abstract one holds `v`.
* `LocalSim P gD` : a local simulation of the concrete steps `gD` under `P`.
* `obsAgree vc va` : the observable parts agree.

## Main results

* `LocalSim.frame`, `LocalSim.sep`, `LocalSim.mono`, `LocalSim.union`, `LocalSim.iUnion`,
  `LocalSim.sim`,
  `LocalSim.cell`.
* `mem_cell`, `mem_cells₃`, `of_mem_cells₃` : the states of couplings of cells.
* `mem_slRel_iSup` : couplings with a value bound existentially.
* `obs_of_mem`, `set_obs_mem`, `LocalSim.simObs` : the observable part.
* `Implements.of_localSim` : data refinement by a coupling assertion.
-/

namespace SepRG

open SepAlg SepAlg.LensRes Optics RGAlgebra PointedResource closedResource
open scoped SetRel

variable {γ α a : Type}

/-! ### Cells -/

variable {b : Type}

/-- A concrete lens and an abstract lens, as one lens of the joint state. -/
def both (l : LawfulLens γ a) (m : LawfulLens α b) : LawfulLens (γ × α) (a × b) where
  get p := (l.get p.1, m.get p.2)
  set p v := (l.set p.1 v.1, m.set p.2 v.2)
  get_set p v := by simp only [l.get_set, m.get_set]
  set_get p := by simp only [l.set_get, m.set_get]
  set_set p v w := by simp only [l.set_set, m.set_set]

@[simp] theorem both_get (l : LawfulLens γ a) (m : LawfulLens α b) (p : γ × α) :
    (both l m).get p = (l.get p.1, m.get p.2) := rfl

/-- Pairs of independent cells are independent. -/
theorem both_independent {c d : Type} {l : LawfulLens γ a} {m : LawfulLens α b}
    {l' : LawfulLens γ c} {m' : LawfulLens α d} (hl : Independent l l') (hm : Independent m m') :
    Independent (both l m) (both l' m') :=
  independent_of_set_comm (fun _ _ _ => by
      simp only [both, Prod.mk.injEq]; exact ⟨hl.set_comm _ _ _, hm.set_comm _ _ _⟩)
    (fun _ _ => by
      simp only [both, Prod.mk.injEq]; exact ⟨hl.symm.get_set' _ _, hm.symm.get_set' _ _⟩)
    (fun _ _ => by simp only [both, Prod.mk.injEq]; exact ⟨hl.get_set' _ _, hm.get_set' _ _⟩)

/-- A coupling of concrete states `γ` and abstract states `α`: an assertion on the joint
state. -/
abbrev Coupling (γ α : Type) := Assertion (closedResource (γ × α))

/-- A coupled pair of cells: the concrete cell holds `r v` where the abstract one holds `v`. -/
def cell (l : LawfulLens γ a) (m : LawfulLens α b) (r : b → a) : Coupling γ α :=
  ⨆ v, both l m ↦ₐ (r v, v)

/-! ### States of couplings -/

section States

variable {σ c : Type}

/-- A step from each of a family of assertions to another of it keeps their join: a coupling
with a value bound existentially, kept by a step that moves the value. -/
theorem mem_slRel_iSup {ι : Type} {A : ι → Assertion (closedResource σ)} {x : σ × σ}
    (f : ι → ι) (h : ∀ i, x ∈ slRel (A i) (A (f i))) : x ∈ slRel (⨆ i, A i) (⨆ i, A i) := by
  intro R hR
  rw [iSup_distr, embed_gc.l_iSup] at hR
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hR
  exact embed_mono (sep_mono_left (le_iSup A (f i))) (h i R hi)

/-- A state of a join beside a frame is a state of one member beside it. -/
theorem mem_embed_iSup_sep {ι : Type} {A : ι → Assertion (closedResource σ)}
    {R : Assertion (closedResource σ)} {s : σ} (h : s ∈ embed ((⨆ i, A i) * R)) :
    ∃ i, s ∈ embed (A i * R) := by
  rw [iSup_distr, embed_gc.l_iSup] at h
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := h
  exact ⟨i, hi⟩

/-- Three independent cells holding given values. -/
theorem mem_embed_pt_sep₃ {l : LawfulLens σ a} {m : LawfulLens σ b} {n : LawfulLens σ c}
    (hlm : Independent l m) (hln : Independent l n) (hmn : Independent m n) {u : a} {v : b}
    {w : c} {s : σ} (hu : l.get s = u) (hv : m.get s = v) (hw : n.get s = w) :
    s ∈ embed ((l ↦ₐ u) * (m ↦ₐ v) * (n ↦ₐ w)) := by
  have hD : partial_semigroup.D (partial_semigroup.mul (l ↦ u).1 (m ↦ v).1) (n ↦ w).1 := by
    change ClosedSet.D (ClosedSet.mul _ _) _
    rw [ClosedSet.D_mul_left]
    exact ⟨(mapsTo_D_iff l n u w).mpr hln, (mapsTo_D_iff m n v w).mpr hmn⟩
  refine ⟨_, (Assertion.mul_apply _ _ _).mpr ⟨_, _, hD, rfl, pt_sep_satisfiable hlm u v, rfl⟩,
    s, ?_⟩
  change l.set (m.set (n.set s w) v) u = s
  rw [← hw, n.set_get, ← hv, m.set_get, ← hu, l.set_get]

end States

/-- The states of a coupled pair of cells. -/
theorem mem_cell {l : LawfulLens γ a} {m : LawfulLens α b} {r : b → a} {R : Coupling γ α}
    {c : γ} {x : α} (h : (c, x) ∈ embed (cell l m r * R)) : ∃ v, l.get c = r v ∧ m.get x = v := by
  obtain ⟨v, hv⟩ := mem_embed_iSup_sep h
  have := get_of_mem_embed_pt (l := both l m) hv
  exact ⟨v, (Prod.mk.inj this).1, (Prod.mk.inj this).2⟩

/-- Three coupled pairs of independent cells, holding coupled values. -/
theorem mem_cells₃ {c' d d' e : Type} {l₁ : LawfulLens γ a} {m₁ : LawfulLens α b}
    {r₁ : b → a} {l₂ : LawfulLens γ c'} {m₂ : LawfulLens α d} {r₂ : d → c'}
    {l₃ : LawfulLens γ d'} {m₃ : LawfulLens α e} {r₃ : e → d'}
    (h₁₂ : Independent (both l₁ m₁) (both l₂ m₂)) (h₁₃ : Independent (both l₁ m₁) (both l₃ m₃))
    (h₂₃ : Independent (both l₂ m₂) (both l₃ m₃)) {c : γ} {x : α}
    (hc₁ : l₁.get c = r₁ (m₁.get x)) (hc₂ : l₂.get c = r₂ (m₂.get x))
    (hc₃ : l₃.get c = r₃ (m₃.get x)) :
    (c, x) ∈ embed (cell l₁ m₁ r₁ * cell l₂ m₂ r₂ * cell l₃ m₃ r₃) := by
  refine embed_mono (sep_mono (sep_mono ?_ ?_) ?_)
    (mem_embed_pt_sep₃ h₁₂ h₁₃ h₂₃ (u := (r₁ (m₁.get x), m₁.get x))
      (v := (r₂ (m₂.get x), m₂.get x)) (w := (r₃ (m₃.get x), m₃.get x))
      (by simp [hc₁]) (by simp [hc₂]) (by simp [hc₃]))
  · exact le_iSup (fun v => both l₁ m₁ ↦ₐ (r₁ v, v)) _
  · exact le_iSup (fun v => both l₂ m₂ ↦ₐ (r₂ v, v)) _
  · exact le_iSup (fun v => both l₃ m₃ ↦ₐ (r₃ v, v)) _

/-- The states of three coupled pairs of cells: each pair holds coupled values. -/
theorem of_mem_cells₃ {c' d d' e : Type} {l₁ : LawfulLens γ a} {m₁ : LawfulLens α b}
    {r₁ : b → a} {l₂ : LawfulLens γ c'} {m₂ : LawfulLens α d} {r₂ : d → c'}
    {l₃ : LawfulLens γ d'} {m₃ : LawfulLens α e} {r₃ : e → d'} {c : γ} {x : α}
    (h : (c, x) ∈ embed (cell l₁ m₁ r₁ * cell l₂ m₂ r₂ * cell l₃ m₃ r₃)) :
    l₁.get c = r₁ (m₁.get x) ∧ l₂.get c = r₂ (m₂.get x) ∧ l₃.get c = r₃ (m₃.get x) := by
  have h₁ : (c, x) ∈ embed (cell l₁ m₁ r₁ * (cell l₂ m₂ r₂ * cell l₃ m₃ r₃)) := by
    rwa [← sep_assoc]
  have h₂ : (c, x) ∈ embed (cell l₂ m₂ r₂ * (cell l₁ m₁ r₁ * cell l₃ m₃ r₃)) := by
    rwa [← sep_assoc, sep_comm (cell l₂ m₂ r₂)]
  have h₃ : (c, x) ∈ embed (cell l₃ m₃ r₃ * (cell l₁ m₁ r₁ * cell l₂ m₂ r₂)) := by
    rwa [sep_comm]
  obtain ⟨_, e₁, f₁⟩ := mem_cell h₁
  obtain ⟨_, e₂, f₂⟩ := mem_cell h₂
  obtain ⟨_, e₃, f₃⟩ := mem_cell h₃
  exact ⟨e₁.trans (f₁ ▸ rfl), e₂.trans (f₂ ▸ rfl), e₃.trans (f₃ ▸ rfl)⟩

/-! ### Local simulations -/

/-- **A local simulation** of the concrete steps `gD` under the coupling `P`: from a state `P`
describes beside any frame, each concrete step is matched by an abstract step, the joint step
taking `P` to `P` and keeping every frame. -/
def LocalSim (P : Coupling γ α) (gD : Set (γ × γ)) : Prop :=
  ∀ R c a c', (c, a) ∈ embed (P * R) → (c, c') ∈ gD → ∃ a', ((c, a), (c', a')) ∈ slRel P P

variable {P P₁ P₂ : Coupling γ α} {gD g₁ g₂ : Set (γ × γ)}

/-- **The frame rule**: a local simulation under `P` is one under `P ∗ F`. -/
theorem LocalSim.frame (h : LocalSim P gD) (F : Coupling γ α) : LocalSim (P * F) gD := by
  intro R c a c' hR hc
  rw [sep_assoc] at hR
  obtain ⟨a', ha'⟩ := h (F * R) c a c' hR hc
  exact ⟨a', slRel_frame ha'⟩

/-- **Split by ownership**: local simulations of two couplings combine into one of their
separating conjunction. -/
theorem LocalSim.sep (h₁ : LocalSim P₁ g₁) (h₂ : LocalSim P₂ g₂) :
    LocalSim (P₁ * P₂) (g₁ ∪ g₂) := by
  rintro R c a c' hR (hc | hc)
  · exact h₁.frame P₂ R c a c' hR hc
  · rw [sep_comm P₁ P₂] at hR ⊢
    exact h₂.frame P₁ R c a c' hR hc

/-- Two kinds of steps simulated under one coupling, either is. -/
theorem LocalSim.union (h₁ : LocalSim P g₁) (h₂ : LocalSim P g₂) : LocalSim P (g₁ ∪ g₂) := by
  rintro R c a c' hR (hc | hc)
  · exact h₁ R c a c' hR hc
  · exact h₂ R c a c' hR hc

/-- Each of a family of steps simulated, the union is. -/
theorem LocalSim.iUnion {ι : Type} {g : ι → Set (γ × γ)} (h : ∀ i, LocalSim P (g i)) :
    LocalSim P (⋃ i, g i) := by
  intro R c a c' hR hc
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hc
  exact h i R c a c' hR hi

/-- Fewer steps are simulated too. -/
theorem LocalSim.mono (h : LocalSim P gD) (hg : g₁ ⊆ gD) : LocalSim P g₁ :=
  fun R c a c' hR hc => h R c a c' hR (hg hc)

/-- The simulation of data refinement: from a coupled state, a matching abstract step to a
coupled state. -/
theorem LocalSim.sim (h : LocalSim P gD) {c c' : γ} {a : α} (hP : (c, a) ∈ embed P)
    (hc : (c, c') ∈ gD) : ∃ a', (c', a') ∈ embed P ∧ ((c, a), (c', a')) ∈ slRel P P := by
  obtain ⟨a', h'⟩ := h emp c a c' (by simpa using hP) hc
  exact ⟨a', slRel_sound h' hP, h'⟩

/-- **A write of a coupled pair of cells** is simulated under their coupling: the concrete
write `f` matched by the abstract write `g`, when they agree through the coupling. -/
theorem LocalSim.cell {b : Type} {l : LawfulLens γ a} {m : LawfulLens α b} (r : b → a)
    {f : a → a} {g : b → b} (hr : ∀ v, f (r v) = r (g v)) :
    LocalSim (cell l m r) (lensWrite l f) := by
  rintro R c x c' - (hc : c' = l.set c (f (l.get c)))
  subst hc
  refine ⟨m.set x (g (m.get x)), mem_slRel_iSup g fun v => ?_⟩
  have h := lensWrite_subset_slRel (both l m) (Prod.map f g) (r v, v)
    (show ((c, x), (l.set c (f (l.get c)), m.set x (g (m.get x)))) ∈
      lensWrite (both l m) (Prod.map f g) from rfl)
  rwa [Prod.map_apply, hr] at h

/-! ### The observable part -/

section Observable

variable {U : Type} (vc : LawfulLens γ U) (va : LawfulLens α U)

/-- The observable parts agree: a cell coupled by equality. -/
def obsAgree : Coupling γ α := cell vc va id

variable {vc va}

/-- Where the observable parts agree, beside anything, they are equal. -/
theorem obs_of_mem {Q : Coupling γ α} {c : γ} {a : α} (h : (c, a) ∈ embed (obsAgree vc va * Q)) :
    vc.get c = va.get a := by
  obtain ⟨u, h₁, h₂⟩ := mem_cell h
  rw [h₁, h₂]
  rfl

/-- Changing the observable parts alike keeps the agreement, and whatever is beside it. -/
theorem set_obs_mem {Q : Coupling γ α} {c : γ} {a : α} (h : (c, a) ∈ embed (obsAgree vc va * Q))
    (u : U) : (vc.set c u, va.set a u) ∈ embed (obsAgree vc va * Q) := by
  have hstep : ((c, a), (vc.set c u, va.set a u)) ∈ slRel (obsAgree vc va) (obsAgree vc va) :=
    mem_slRel_iSup (fun _ => u) fun _ =>
      lensWrite_subset_slRel (both vc va) (fun _ => (u, u)) _ rfl
  exact slRel_sound (slRel_frame hstep) h

/-- The simulation `dr_vcgen sim` asks for, from a local one under a coupling with the observable
parts agreeing. -/
theorem LocalSim.simObs {Q : Coupling γ α} (h : LocalSim (obsAgree vc va * Q) gD) :
    ∀ c a c', (c, a) ∈ embed (obsAgree vc va * Q) → vc.get c = va.get a → (c, c') ∈ gD →
      ∃ a', (c', a') ∈ embed (obsAgree vc va * Q) ∧ vc.get c' = va.get a' := by
  intro c a c' hP _ hc
  obtain ⟨a', h₁, -⟩ := h.sim hP hc
  exact ⟨a', h₁, obs_of_mem h₁⟩

end Observable

/-! ### The bridge to data refinement -/

section Bridge

universe u

variable {K : Type → Type u} [∀ σ, RelyGuaranteeAlgebra (K σ)] [∀ σ, Tests (K σ) (Set σ)]
  [∀ σ, SyncSteps (K σ) σ] [Presheaf K] {U : Type} (vc : LawfulLens γ U) (va : LawfulLens α U)

open SeqAlgebra SeqTests RelyGuaranteeAlgebra Steps Presheaf in
/-- **Data refinement by a coupling assertion**: `Implements.of_sim`, under a coupling whose
observable parts agree, with a local simulation. What the side conditions ask about the
observable part, the coupling's shape gives. -/
theorem Implements.of_localSim [Nonempty γ] [Nonempty α] (Q : Coupling γ α) {ic : Set γ}
    {ia : Set α} {mc : K γ} {ma : K α} {B : Set (γ × γ)}
    (hinit : ∀ c ∈ ic, ∃ a ∈ ia, (c, a) ∈ embed (obsAgree vc va * Q)) (hB : B ⊆ obsOnly vc)
    (hshape : τ ic ⨾ (mc ⋒ hideEnv K vc) ≤ iter (atom gD (obsOnly vc) ⊔ ε B ⨾ ⊤))
    (hsim : LocalSim (obsAgree vc va * Q) gD)
    (hint : pull (cOf (α := α) vc) (τ ic ⨾ (mc ⋒ hideEnv K vc)) ⋒
        coupledRunS vc va (embed (obsAgree vc va * Q))
          (slRel (obsAgree vc va * Q) (obsAgree vc va * Q)) B
          (cpl vc va (embed (obsAgree vc va * Q)) ∩ cOf vc ⁻¹' ic ∩ aOf va ⁻¹' ia) ≤
      pull (aOf va) (τ ia ⨾ (ma ⋒ hideEnv K va))) :
    RGAlgebra.Implements vc ic mc va ia ma :=
  RGAlgebra.Implements.of_sim vc va _ _ (fun _ _ u h _ => set_obs_mem h u)
    (fun c hc => let ⟨a, ha, h⟩ := hinit c hc; ⟨a, ha, h, obs_of_mem h⟩) hB hshape
    (fun _ _ _ h _ hc => let ⟨a', h₁, h₂⟩ := hsim.sim h hc; ⟨a', h₁, obs_of_mem h₁, h₂⟩) hint

end Bridge

end SepRG
