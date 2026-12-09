import SepRG.SLRel
import RGAlgebra.Forward

/-!
# Local assertions and stable frames

Under interference the environment acts between a thread's steps, so what a triple pushes
through a step must survive the environment's steps (`RGAlgebra.Stable`). A frame is the part
of the state a specification says nothing about; under interference it is to be one the
environment cannot spoil, as in RGSep.

An assertion is *local* under a rely when its resources are idempotent and the environment's
steps keep the states each describes (`Local`): the environment does not touch what it owns.
Points-to on a cell the rely fixes is local (`local_pt`), and local assertions are closed under
separating conjunction (`local_sep`), so they are stable (`stable_embed_of_local`). For a frame
it is enough to be *stable beside* any local assertion (`StableFrame`): that is what a thread's
steps need, since what it pushes through them is a local part and the frame. Frames separated
with local parts are again such frames (`stableFrame_sep`), which is what a call needs: its
frame is the caller's rest and the caller's frame. Without interference every frame is one
(`stableFrame_of_subset_diagonal`).
-/

namespace SepRG

open SepAlg Optics RGAlgebra PointedResource closedResource LensRes

variable {σ a : Type} {r r' : Set (σ × σ)} {A B F R X : Assertion (closedResource σ)}

/-- `A`'s resources are idempotent, and the environment's steps keep the states each
describes. -/
def Local (r : Set (σ × σ)) (A : Assertion (closedResource σ)) : Prop :=
  ∀ x, A x → x.point ∘ x.point = x.point ∧ ∀ y ∈ r, x.point y.1 = y.1 → x.point y.2 = y.2

/-- An idempotent resource describes its fixed points. -/
theorem mem_states_iff {x : closedResource σ} (hx : x.point ∘ x.point = x.point) {s : σ} :
    s ∈ states x ↔ x.point s = s := by
  constructor
  · rintro ⟨t, rfl⟩
    exact congrFun hx t
  · exact fun h => ⟨s, h⟩

@[gcongr] theorem Local.mono (h : Local r A) (hr : r' ⊆ r) : Local r' A :=
  fun x hx => ⟨(h x hx).1, fun y hy => (h x hx).2 y (hr hy)⟩

/-- A local assertion is stable. -/
theorem stable_embed_of_local (h : Local r A) : Stable (embed A) r := by
  rintro y hy ⟨x, hx, hs⟩
  refine ⟨x, hx, (mem_states_iff (h x hx).1).mpr ((h x hx).2 y hy ?_)⟩
  exact (mem_states_iff (h x hx).1).mp hs

/-- Local parts separate into a local whole. -/
theorem local_sep (hA : Local r A) (hB : Local r B) : Local r (A * B) := by
  intro x hx
  obtain ⟨y, z, hyz, rfl, hy, hz⟩ := (Assertion.mul_apply _ _ _).mp hx
  have hc : Function.Commute y.point z.point := PointedResource.commute_of_D hyz
  obtain ⟨hyi, hyf⟩ := hA y hy
  obtain ⟨hzi, hzf⟩ := hB z hz
  have hyi' := congrFun hyi
  have hzi' := congrFun hzi
  change (y.point ∘ z.point) ∘ (y.point ∘ z.point) = y.point ∘ z.point ∧
    ∀ w ∈ r, y.point (z.point w.1) = w.1 → y.point (z.point w.2) = w.2
  refine ⟨funext fun t => ?_, fun w hw h => ?_⟩
  · change y.point (z.point (y.point (z.point t))) = y.point (z.point t)
    rw [← hc.eq (z.point t)]
    simp only [Function.comp_apply] at hyi' hzi'
    rw [hzi', hyi']
  · simp only [Function.comp_apply] at hyi' hzi'
    have hz1 : z.point w.1 = w.1 := by
      conv_lhs => rw [← h]
      rw [← hc.eq, hzi', h]
    have hy1 : y.point w.1 = w.1 := by
      conv_lhs => rw [← h]
      rw [hyi', h]
    rw [hzf w hw hz1, hyf w hw hy1]

/-- Nothing is local. -/
theorem local_emp : Local r (emp : Assertion (closedResource σ)) := by
  intro x hx
  rw [emp_apply] at hx
  rw [Set.mem_singleton_iff.mp hx]
  exact ⟨rfl, fun _ _ _ => rfl⟩

/-- A pure fact is local. -/
theorem local_pureA (φ : Prop) : Local r (⌜φ⌝ : Assertion (closedResource σ)) :=
  fun x hx => local_emp x ((emp_apply x).mpr ((pureA_apply φ x).mp hx).2)

/-- Points-to on a cell the environment fixes is local. -/
theorem local_pt {l : LawfulLens σ a} {v : a} (h : ∀ x ∈ r, l.get x.2 = l.get x.1) :
    Local r (l ↦ₐ v) := by
  rintro x (rfl : x = (l ↦ v).1)
  refine ⟨(l ↦ v).2, fun y hy hfix => ?_⟩
  change l.set y.1 v = y.1 at hfix
  change l.set y.2 v = y.2
  have h1 : l.get y.1 = v := by rw [← hfix, l.get_set]
  rw [← h1, ← h y hy, l.set_get]

/-- Points-to through a setter whose focus the environment keeps is local. -/
theorem local_pt_setter {O : Type} [ToSetter O σ a] {o : O} {v : a} (h : r ⊆ setterFixed o) :
    Local r (o ↦ₐ v) := by
  rintro x (rfl : x = (o ↦ v).1)
  exact ⟨(o ↦ v).2, fun y hy hfix => h hy v hfix⟩

/-- A frame stable beside any local assertion. -/
def StableFrame (r : Set (σ × σ)) (R : Assertion (closedResource σ)) : Prop :=
  ∀ A, Local r A → Stable (embed (A * R)) r

/-- What a thread pushes through a step, a local part and the frame, is stable. -/
theorem stable_of_frame (hR : StableFrame r R) (e : X = A * R) (hA : Local r A) :
    Stable (embed X) r :=
  e ▸ hR A hA

/-- A local part beside a frame is a frame. -/
theorem stableFrame_sep (hR : StableFrame r R) (hB : Local r B) (e : F = B * R) :
    StableFrame r F := fun A hA => by
  rw [e, ← sep_assoc]
  exact hR _ (local_sep hA hB)

/-- A local assertion is a frame. -/
theorem stableFrame_of_local (h : Local r R) : StableFrame r R :=
  fun _ hA => stable_embed_of_local (local_sep hA h)

/-- Without interference, everything is stable. -/
theorem stable_of_subset_diagonal (h : r ⊆ Set.diagonal σ) (p : Set σ) : Stable p r :=
  (stable_diagonal p).mono h

/-- Without interference, every frame is stable. -/
theorem stableFrame_of_subset_diagonal (h : r ⊆ Set.diagonal σ) : StableFrame r R :=
  fun _ _ => stable_of_subset_diagonal h _

/-- Local assertions are closed under suprema. -/
theorem local_iSup {ι : Sort*} {A : ι → Assertion (closedResource σ)} (h : ∀ i, Local r (A i)) :
    Local r (⨆ i, A i) := fun x hx => by
  rw [ConvolutionAlgebra.iSup_apply, iSup_Prop_eq] at hx
  obtain ⟨i, hi⟩ := hx
  exact h i x hi

/-- Frames are closed under suprema: what a step pushes through is a union of stable sets. -/
theorem stableFrame_iSup {ι : Sort*} {F : ι → Assertion (closedResource σ)}
    (h : ∀ i, StableFrame r (F i)) : StableFrame r (⨆ i, F i) := fun A hA => by
  rw [sep_exists, embed_gc.l_iSup]
  intro x hx hs
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hs
  exact Set.mem_iUnion.mpr ⟨i, h i A hA x hx hi⟩

/-- Beside anything, `⊤` describes what that does. -/
theorem embed_sep_top (A : Assertion (closedResource σ)) :
    (embed (A * ⊤) : Set σ) = embed A := by
  refine Set.Subset.antisymm (fun s hs => (embed_mul_subset _ _ hs).1) ?_
  rintro s ⟨x, hx, hs⟩
  have hD : x ## closedResource.empty := ClosedSet.D_comm.mp (ClosedSet.bot_D x.basis)
  refine ⟨x, (Assertion.mul_apply _ _ _).mpr ⟨x, _, hD, ?_, hx, trivial⟩, hs⟩
  exact partial_monoid.unit_addR rfl hD

/-- `⊤` is a stable frame under any rely. -/
theorem stableFrame_top {r : Set (σ × σ)} : StableFrame r (⊤ : Assertion (closedResource σ)) :=
  fun _ hA => by
    rw [embed_sep_top]
    exact stable_embed_of_local hA

/-! ### The environment that keeps a frame

A specification is a family of triples, one for each frame. Under interference a member can
hold only where the environment keeps its frame: so the member at `R` relies on the part of the
rely under which `R` is a stable frame, `frameRely r R`, the largest such part. Without
interference that is the rely itself (`frameRely_of_subset_diagonal`), and for the frame `⊤`,
which every environment keeps, too (`frameRely_top`). A caller in an environment within `r`
keeping its frame is within it (`subset_frameRely`). -/

/-- The part of the rely `r` under which `R` is a stable frame: the environment within `r` that
keeps `R`. -/
irreducible_def frameRely (r : Set (σ × σ)) (R : Assertion (closedResource σ)) :
    Set (σ × σ) :=
  ⋃₀ {r' | r' ⊆ r ∧ StableFrame r' R}

theorem frameRely_subset : frameRely r R ⊆ r := by
  rw [frameRely_def]
  exact Set.sUnion_subset fun _ h => h.1

theorem subset_frameRely (h : r' ⊆ r) (hR : StableFrame r' R) : r' ⊆ frameRely r R := by
  rw [frameRely_def]
  exact Set.subset_sUnion_of_mem ⟨h, hR⟩

/-- The frame is stable under the environment that keeps it. -/
theorem stableFrame_frameRely : StableFrame (frameRely r R) R := fun A hA y hy hs => by
  rw [frameRely_def] at hy hA
  obtain ⟨r', ⟨hsub, hr'⟩, hy'⟩ := Set.mem_sUnion.mp hy
  exact hr' A (hA.mono (Set.subset_sUnion_of_mem ⟨hsub, hr'⟩)) y hy' hs

@[gcongr] theorem frameRely_mono (h : r' ⊆ r) : frameRely r' R ⊆ frameRely r R :=
  subset_frameRely (frameRely_subset.trans h) stableFrame_frameRely

/-- Every environment keeps `⊤`. -/
@[simp] theorem frameRely_top : frameRely r (⊤ : Assertion (closedResource σ)) = r :=
  Set.Subset.antisymm frameRely_subset (subset_frameRely subset_rfl stableFrame_top)

/-- Without interference every frame is kept. -/
theorem frameRely_of_subset_diagonal (h : r ⊆ Set.diagonal σ) : frameRely r R = r :=
  Set.Subset.antisymm frameRely_subset
    (subset_frameRely subset_rfl (stableFrame_of_subset_diagonal h))

instance [SetRel.IsRefl r] : SetRel.IsRefl (frameRely r R) :=
  ⟨fun s => subset_frameRely (r' := Set.diagonal σ) (fun x (hx : x.1 = x.2) => by
      obtain ⟨a, b⟩ := x
      obtain rfl : a = b := hx
      exact SetRel.refl r a)
    (stableFrame_of_subset_diagonal subset_rfl) rfl⟩

instance [SetRel.IsRefl r] [SetRel.IsTrans r] : SetRel.IsTrans (frameRely r R) := by
  refine ⟨fun a b c hab hbc => ?_⟩
  -- Two steps of the environment keeping `R`, as one.
  let k := frameRely r R
  have hkk : SetRel.comp k k ⊆ r := by
    rintro ⟨x, z⟩ ⟨y, hxy, hyz⟩
    exact SetRel.trans (R := r) (frameRely_subset hxy) (frameRely_subset hyz)
  have hk : k ⊆ SetRel.comp k k := fun ⟨x, y⟩ hxy => ⟨y, hxy, SetRel.refl k y⟩
  refine subset_frameRely hkk (fun A hA w hw hs => ?_) ⟨b, hab, hbc⟩
  obtain ⟨y, h₁, h₂⟩ := hw
  have hA' : Local k A := hA.mono hk
  exact stableFrame_frameRely A hA' (y, w.2) h₂ (stableFrame_frameRely A hA' (w.1, y) h₁ hs)

/-! ### The stable wand

Backwards, the frame of a step is a wand: what, beside the step's postcondition, gives the
rest's precondition. Under interference a wand need not be stable, since it describes states
by what they could be completed to, and the environment may spoil a completion. The *stable
wand* is the largest frame stable under the rely beside which each `Q b` gives `Y b`, a frame
because frames are closed under suprema. It is below the wand, and without interference it is
the wand (`stableWand_of_subset_diagonal`). Entailing it is entailing the wand from a frame
(`le_stableWand`). -/

variable {β : Type}

/-- The largest frame stable under `r` beside which each `Q b` gives `Y b`. -/
def stableWand (r : Set (σ × σ)) (Q Y : β → Assertion (closedResource σ)) :
    Assertion (closedResource σ) :=
  ⨆ F : {F // StableFrame r F ∧ ∀ b, Q b * F ≤ Y b}, F.1

variable {Q Y : β → Assertion (closedResource σ)}

/-- The stable wand is a frame. -/
theorem stableFrame_stableWand : StableFrame r (stableWand r Q Y) :=
  stableFrame_iSup fun F => F.2.1

/-- Beside `Q b`, the stable wand gives `Y b`. -/
theorem stableWand_elim (b : β) : Q b * stableWand r Q Y ≤ Y b := by
  rw [stableWand, sep_exists]
  exact iSup_le fun F => F.2.2 b

/-- A frame beside which each `Q b` gives `Y b` entails the stable wand. -/
theorem le_stableWand (hF : StableFrame r F) (h : ∀ b, Q b * F ≤ Y b) :
    F ≤ stableWand r Q Y :=
  le_iSup (fun F : {F // StableFrame r F ∧ ∀ b, Q b * F ≤ Y b} => F.1) ⟨F, hF, h⟩

/-- The stable wand is below the wand. -/
theorem stableWand_le_wand : stableWand r Q Y ≤ ⨅ b, (Q b -∗ Y b) :=
  le_iInf fun b => wand_intro (stableWand_elim b)

/-- Without interference, the stable wand is the wand. -/
theorem stableWand_of_subset_diagonal (h : r ⊆ Set.diagonal σ) :
    stableWand r Q Y = ⨅ b, (Q b -∗ Y b) :=
  le_antisymm stableWand_le_wand (le_stableWand (stableFrame_of_subset_diagonal h)
    fun b => (sep_mono_right (iInf_le (fun c => Q c -∗ Y c) b)).trans wand_elim)

end SepRG
