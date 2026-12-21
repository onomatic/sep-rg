import SepRG.SLStable

/-!
# Separation-logic specifications

A separation-logic specification of a program is a family of ordinary rely-guarantee triples,
one for each frame `R`: from `P ∗ R` the program ends in `Q b ∗ R`. Under interference the
member at `R` holds in the environment that keeps `R`, the part of the rely under which `R` is a
stable frame (`frameRely`):

  `∀ R, Comp.RGTriple (frameRely r R) g (embed (P * R)) m fun b => embed (Q b * R)`.

Without interference every frame is kept, and the rely is the diagonal itself:
`∀ R, Comp.RGTriple (Set.diagonal σ) Set.univ (embed (P * R)) m fun b => embed (Q b * R)`.
With the notation below: `∀ R, ⊢ₛ[frameRely r R, g] ⦃P * R⦄ m ⦃b, Q b * R⦄`, and
`∀ R, ⊢ₛ ⦃P * R⦄ m ⦃b, Q b * R⦄`.
Each member is a triple, itself a refinement (`Comp.rgTriple_iff_le_spec_assert`), so there is
no separate kind of specification: separation-logic and other specifications are the same
objects, and combine by the laws of the algebra. Partial correctness takes `Comp.RGPTriple`, any
family of specifications `Comp.FTriple` (`SepRG.SLFamily`).

Members are pushed forward through programs by the laws of `RGAlgebra.Forward`. What separation
logic adds is the steps' triples, the small axioms with the frame carried along:

* a write through a lens whose points-to the precondition has, `l ↦ v ∗ F`, ends in
  `l ↦ f v ∗ F` (`rgTriple_pstep_lensWrite`);
* a read of it returns `v` (`rgTriple_read_lens_bind`);
* a pure fact of the precondition is a hypothesis (`rgTriple_pure_pre`);
* a call of a program with a specification, from `P ∗ F`, ends in `Q b ∗ F`
  (`rgTriple_call`): the family's member at `F`, so a procedure's frame rule is its
  specification's being a family, not a property of programs (`SepRG.TestEmbedding`).

The relational form `slRel` gives such a family (`rgTriple_frames_of_le_spec`). Indexed by its
postcondition instead, through the wand, it is the same specification
(`rgTriple_wand_of_frames`, `rgTriple_frames_of_wand`).
-/
namespace SepRG

open SepAlg Optics RGAlgebra PointedResource closedResource
open scoped SetRel

/-! ### Notation

`⊢ₛ[r, g] ⦃A⦄ m ⦃b, B⦄` is one triple on assertions: from a state `A` describes, under rely `r`,
`m` keeps to `g` and ends in one `B` describes, of its result `b`; `⊢ₛ ⦃A⦄ m ⦃b, B⦄` is the one
without interference, and `⦃B⦄` stands for `⦃_, B⦄`. The frame is not part of the notation: a
specification is the family over frames, written out,
`∀ R, ⊢ₛ[frameRely r R, g] ⦃P * R⦄ m ⦃b, Q b * R⦄`, since that a program can be framed is proved
for each specification, not a rule of the logic. The program is parsed above Aeneas's `m ⦃ … ⦄`,
so that notation does not capture the postcondition. -/

/-- `⊢ₛ[r, g] ⦃A⦄ m ⦃b, B⦄`: from a state `A` describes, under rely `r`, `m` keeps to `g` and
ends in one `B` describes, of its result `b` (`Comp.RGTriple r g (embed A) m fun b => embed B`). -/
scoped syntax:lead "⊢ₛ[" term ", " term "] " "⦃" term "⦄ " term:55 " ⦃" ident ", " term "⦄" : term

/-- `⊢ₛ[r, g] ⦃A⦄ m ⦃B⦄`: the same, whatever the result. -/
scoped syntax:lead "⊢ₛ[" term ", " term "] " "⦃" term "⦄ " term:55 " ⦃" term "⦄" : term

/-- `⊢ₛ ⦃A⦄ m ⦃b, B⦄`: with nothing else running (the rely the diagonal, any guarantee). -/
scoped syntax:lead "⊢ₛ " "⦃" term "⦄ " term:55 " ⦃" ident ", " term "⦄" : term

/-- `⊢ₛ ⦃A⦄ m ⦃B⦄`: the same, whatever the result. -/
scoped syntax:lead "⊢ₛ " "⦃" term "⦄ " term:55 " ⦃" term "⦄" : term

macro_rules
  | `(⊢ₛ[$r, $g] ⦃$p⦄ $m ⦃$b:ident, $q⦄) =>
    `(RGAlgebra.Comp.RGTriple $r $g (SepAlg.PointedResource.embed $p) $m
      fun $b => SepAlg.PointedResource.embed $q)
  | `(⊢ₛ[$r, $g] ⦃$p⦄ $m ⦃$q⦄) => `(⊢ₛ[$r, $g] ⦃$p⦄ $m ⦃_b, $q⦄)
  | `(⊢ₛ ⦃$p⦄ $m ⦃$b:ident, $q⦄) => `(⊢ₛ[Set.diagonal _, Set.univ] ⦃$p⦄ $m ⦃$b, $q⦄)
  | `(⊢ₛ ⦃$p⦄ $m ⦃$q⦄) => `(⊢ₛ ⦃$p⦄ $m ⦃_b, $q⦄)

variable {σ a : Type} {X Y F P : Assertion (closedResource σ)} {l : LawfulLens σ a} {v : a}
  {s : σ}

/-- Reading a cell described by a points-to gives its value. -/
theorem get_of_focus (e : X = (l ↦ₐ v) * F) (h : s ∈ embed X) : l.get s = v :=
  get_of_mem_embed_pt (e ▸ h)

/-- Writing a cell its points-to describes moves the points-to and keeps the rest: the small
axiom, framed, on states. -/
theorem mem_embed_set (h : s ∈ embed ((l ↦ₐ v) * F)) (u : a) :
    l.set s u ∈ embed ((l ↦ₐ u) * F) := by
  have hw : (s, l.set s u) ∈ lensWrite l (fun _ => u) := rfl
  exact lensWrite_subset_slRel l (fun _ => u) v hw F h

/-- Entailment, on states. -/
theorem embed_subset_of_le (h : X ≤ Y) : (embed X : Set σ) ⊆ embed Y := embed_mono h

/-- A state described with a pure fact: the fact holds, and the rest describes it. -/
theorem mem_embed_pureA_sep {φ : Prop} (h : s ∈ embed (⌜φ⌝ * Y)) : φ ∧ s ∈ embed Y := by
  refine ⟨by_contra fun hφ => ?_, embed_mono (pureA_sep_le φ Y) h⟩
  have hb : (⌜φ⌝ : Assertion (closedResource σ)) = ⊥ :=
    le_bot_iff.mp fun r hr => hφ ((pureA_apply φ r).mp hr).1
  rw [hb, sep_comm, sep_bot, embed_bot] at h
  exact h

variable {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set σ)] [SyncSteps C σ] {β γ : Type}
  {r g : Set (σ × σ)}

/-- The relational form gives the family. -/
theorem rgTriple_frames_of_le_spec [Nonempty β] {m : Comp C β}
    {Q : β → Assertion (closedResource σ)}
    (h : m ≤ Comp.spec fun b => rgt r g (slRel P (Q b))) (R : Assertion (closedResource σ)) :
    Comp.RGTriple (frameRely r R) g (embed (P * R)) m fun b => embed (Q b * R) :=
  Comp.RGTriple.mono_rg frameRely_subset subset_rfl
    (Comp.rgTriple_of_le_spec (h.trans (Comp.spec_mono fun _ =>
      rgt_mono fun _ hx h₁ => hx R h₁)))

/-- The family framed by a part local under the rely. -/
theorem rgTriple_frames_frame {m : Comp C β} {Q : β → Assertion (closedResource σ)}
    (h : ∀ R, Comp.RGTriple (frameRely r R) g (embed (P * R)) m fun b => embed (Q b * R))
    (hF : Local r F) (R : Assertion (closedResource σ)) :
    Comp.RGTriple (frameRely r R) g (embed (P * F * R)) m fun b => embed (Q b * F * R) := by
  simp only [sep_assoc]
  exact Comp.RGTriple.mono_rg (subset_frameRely frameRely_subset
    (stableFrame_sep stableFrame_frameRely (hF.mono frameRely_subset) rfl)) subset_rfl (h (F * R))

/-- A call, from `P ∗ F`, in an environment within the callee's rely and with a guarantee
containing its, `F` a stable frame there: the family's member at `F`. -/
theorem rgTriple_call {rc gc : Set (σ × σ)} {m : Comp C β}
    {Q : β → Assertion (closedResource σ)}
    (h : ∀ R, Comp.RGTriple (frameRely rc R) gc (embed (P * R)) m fun b => embed (Q b * R))
    (hr : r ⊆ rc) (hg : gc ⊆ g) (hF : StableFrame r F) (e : X = P * F) :
    Comp.RGTriple r g (embed X) m fun b => embed (Q b * F) :=
  e ▸ (h F).mono_rg (subset_frameRely hr hF) hg

/-! ### Indexed by the postcondition

The same specification may be indexed by its postcondition instead of its frame: the member at
`Y` is from `P` beside what turns each `Q b` into `Y b`, the wand, to `Y b`. It is the member at
the frame `⨅ b, Q b -∗ Y b` (`rgTriple_wand_of_frames`), and back, the member at a frame `F` is
the member at the postcondition `Q · ∗ F` (`rgTriple_frames_of_wand`). So the two families are
the same specification, for any relies the members take; under interference the members' relies
are those of the corresponding frames. -/

/-- A specification indexed by the frame, indexed by the postcondition. -/
theorem rgTriple_wand_of_frames {ρ : Assertion (closedResource σ) → Set (σ × σ)} {m : Comp C β}
    {Q : β → Assertion (closedResource σ)}
    (h : ∀ R, Comp.RGTriple (ρ R) g (embed (P * R)) m fun b => embed (Q b * R))
    (Y : β → Assertion (closedResource σ)) :
    Comp.RGTriple (ρ (⨅ b, (Q b -∗ Y b))) g (embed (P * ⨅ b, (Q b -∗ Y b))) m
      fun b => embed (Y b) :=
  Comp.RGTriple.conseq subset_rfl
    (fun b => embed_mono ((sep_mono_right (iInf_le (fun c => Q c -∗ Y c) b)).trans wand_elim))
    (h _)

/-- A specification indexed by the postcondition, indexed by the frame. -/
theorem rgTriple_frames_of_wand {ρ : (β → Assertion (closedResource σ)) → Set (σ × σ)}
    {m : Comp C β} {Q : β → Assertion (closedResource σ)}
    (h : ∀ Y : β → Assertion (closedResource σ),
      Comp.RGTriple (ρ Y) g (embed (P * ⨅ b, (Q b -∗ Y b))) m fun b => embed (Y b))
    (F : Assertion (closedResource σ)) :
    Comp.RGTriple (ρ fun b => Q b * F) g (embed (P * F)) m fun b => embed (Q b * F) :=
  Comp.RGTriple.conseq (embed_mono (sep_mono_right (le_iInf fun b => le_wand_sep (Q b) F)))
    (fun _ => subset_rfl) (h _)

/-- A pure fact of the precondition is a hypothesis. -/
theorem rgTriple_pure_pre {φ : Prop} {m : Comp C β} {q : β → Set σ} (e : X = ⌜φ⌝ * Y)
    (h : φ → Comp.RGTriple r g (embed Y) m q) : Comp.RGTriple r g (embed X) m q := by
  by_cases hφ : φ
  · exact Comp.RGTriple.conseq (fun s hs => (mem_embed_pureA_sep (e ▸ hs)).2)
      (fun _ => subset_rfl) (h hφ)
  · exact Comp.RGTriple.conseq (fun s hs => (hφ (mem_embed_pureA_sep (e ▸ hs)).1).elim)
      (fun _ => subset_rfl) Comp.RGTriple.of_empty

/-- Writing a cell described by a points-to moves it, keeping the rest: the small axiom,
framed. What is pushed through must be stable under the rely. -/
theorem rgTriple_pstep_lensWrite [SetRel.IsRefl r] [SetRel.IsTrans r] {f : a → a}
    (e : X = (l ↦ₐ v) * F) (hg : Set.diagonal σ ∪ lensWrite l f ⊆ g)
    (hp : Stable (embed X) r) (hq : Stable (embed ((l ↦ₐ f v) * F)) r) :
    Comp.RGTriple r g (embed X) (Comp.pstep (C := C) (lensWrite l f))
      fun _ => embed ((l ↦ₐ f v) * F) :=
  Comp.RGTriple.pstep hg hp hq fun _ hx hX => lensWrite_subset_slRel l f v hx F (e ▸ hX)

/-- Reading a cell described by a points-to returns its value. -/
theorem rgTriple_read_lens_bind [Nonempty γ] {k : a → Comp C γ} {q : γ → Set σ}
    (e : X = (l ↦ₐ v) * F) (h : Comp.RGTriple r g (embed X) (k v) q) :
    Comp.RGTriple r g (embed X) (Comp.read l.get >>= k) q :=
  haveI : Nonempty a := ⟨v⟩
  Comp.RGTriple.read_bind (fun _ hs => get_of_focus e hs) h

/-- A `for` loop over a list, by an invariant on what the loop touches, indexed by what is left
of the list and the accumulator; the rest of the precondition is a frame for every iteration.
An early exit establishes the invariant at the end. -/
theorem rgTriple_forIn_sl {κ γ : Type} {L : List κ} {f : κ → γ → Comp C (ForInStep γ)} {b : γ}
    (I : List κ → γ → Assertion (closedResource σ)) (hX : X ≤ I L b * F)
    (hstep : ∀ (done : List κ) (x : κ) (rest : List κ) (acc : γ), List.append done (x :: rest) = L →
      Comp.RGTriple r g (embed (I (x :: rest) acc * F)) (f x acc) fun s => embed (match s with
        | .done b' => I [] b' * F
        | .yield b' => I rest b' * F)) :
    Comp.RGTriple r g (embed X) (forIn L b f) fun b' => embed (I [] b' * F) := by
  have : Nonempty γ := ⟨b⟩
  exact Comp.RGTriple.conseq (embed_mono hX) (fun _ => subset_rfl)
    (Comp.RGTriple.forIn_list (I := fun rest acc => embed (I rest acc * F))
      (fun d x rest acc h => Comp.RGTriple.conseq (fun _ h => h)
        (fun s => by cases s <;> exact fun _ h => h) (hstep d x rest acc h))
      (fun _ _ h => h) b)

/-- A `while` or `repeat` loop's annotation: an invariant on what the loop touches, what it
exits with, and a variant on the accumulator. -/
structure WhileInv (γ σ : Type) where
  /-- Before each iteration. -/
  inv : γ → Assertion (closedResource σ)
  /-- On exit. -/
  exit : γ → Assertion (closedResource σ)
  /-- Decreases with each iteration that continues. -/
  variant : γ → ℕ

/-- A `while` or `repeat` loop's annotation when its progress is in the state: an invariant
indexed by a bound that each iteration that continues lowers, and what the loop exits with. -/
structure WhileBound (γ σ : Type) where
  /-- Before each iteration, at a bound. -/
  inv : ℕ → γ → Assertion (closedResource σ)
  /-- On exit. -/
  exit : γ → Assertion (closedResource σ)

/-- A `while` or `repeat` loop, by its annotation; the rest of the precondition is a frame for
every iteration. -/
theorem rgTriple_loop_sl {γ : Type} {f : Unit → γ → Comp C (ForInStep γ)} {b : γ}
    (W : WhileInv γ σ) (hX : X ≤ W.inv b * F)
    (hdec : ∀ b b', ¬ W.variant b' < W.variant b → (f () b).ret (.yield b') = (f () b).div)
    (hstep : ∀ b, Comp.RGTriple r g (embed (W.inv b * F)) (f () b) fun s => embed (match s with
      | .done b' => W.exit b' * F
      | .yield b' => W.inv b' * F)) :
    Comp.RGTriple r g (embed X) (forIn Lean.Loop.mk b f) fun b' => embed (W.exit b' * F) := by
  have : Nonempty γ := ⟨b⟩
  exact Comp.RGTriple.conseq (embed_mono hX) (fun _ => subset_rfl)
    (Comp.RGTriple.loop (I := fun b => embed (W.inv b * F)) W.variant hdec
      (fun b => Comp.RGTriple.conseq (fun _ h => h) (fun s => by cases s <;> exact fun _ h => h)
        (hstep b)) b)

/-- A separation-logic specification of a program, over parameters `ι` (the values its
precondition names, say), gives a relational precondition for any relational postcondition: for
some parameter and some frame stable in the environment, the state is described by the
precondition beside the frame, and every state the postcondition beside the frame describes is
related as asked. Exact for the family. -/
theorem le_wp_of_frames {ι : Type} [Nonempty β] {rc gc : Set (σ × σ)} {m : Comp C β}
    {P : ι → Assertion (closedResource σ)} {Q : ι → β → Assertion (closedResource σ)}
    (h : ∀ i R, Comp.RGTriple (frameRely rc R) gc (embed (P i * R)) m fun b => embed (Q i b * R))
    (hr : r ⊆ rc) (hg : gc ⊆ g) (q : β → Set (σ × σ)) :
    rgt r g {x | ∃ i R, StableFrame r R ∧ x.2 ∈ embed (P i * R) ∧
        ∀ b y, y ∈ embed (Q i b * R) → (x.1, y) ∈ q b} ≤
      Comp.wp m fun b => rgt r g (q b) := by
  let D : Option (ι × Assertion (closedResource σ)) → Set (σ × σ) := fun j => match j with
    | none => ∅
    | some (i, R) => {x | StableFrame r R ∧ x.2 ∈ embed (P i * R) ∧
        ∀ b y, y ∈ embed (Q i b * R) → (x.1, y) ∈ q b}
  refine (rgt_mono (b := ⋃ j, D j) ?_).trans ?_
  · rintro x ⟨i, R, hx⟩
    exact Set.mem_iUnion.mpr ⟨some (i, R), hx⟩
  rw [rgt_iUnion]
  refine iSup_le fun j => ?_
  rcases j with _ | ⟨i, R⟩
  · exact Comp.rgt_le_wp_of_rgTriple (p := ∅) (q' := fun _ => ∅) Comp.RGTriple.of_empty
      fun _ h => h.elim
  · by_cases hR : StableFrame r R
    · exact Comp.rgt_le_wp_of_rgTriple ((h i R).mono_rg (subset_frameRely hr hR) hg)
        fun _ hx => hx.2
    · exact Comp.rgt_le_wp_of_rgTriple (p := ∅) (q' := fun _ => ∅) Comp.RGTriple.of_empty
        fun _ hx => (hR hx.1).elim

/-- The same for a specification with a rely not depending on the frame, as without
interference: every frame will do. -/
theorem le_wp_of_frames_const {ι : Type} [Nonempty β] {rc gc : Set (σ × σ)} {m : Comp C β}
    {P : ι → Assertion (closedResource σ)} {Q : ι → β → Assertion (closedResource σ)}
    (h : ∀ i R, Comp.RGTriple rc gc (embed (P i * R)) m fun b => embed (Q i b * R))
    (hr : r ⊆ rc) (hg : gc ⊆ g) (q : β → Set (σ × σ)) :
    rgt r g {x | ∃ i R, x.2 ∈ embed (P i * R) ∧
        ∀ b y, y ∈ embed (Q i b * R) → (x.1, y) ∈ q b} ≤
      Comp.wp m fun b => rgt r g (q b) := by
  let D : Option (ι × Assertion (closedResource σ)) → Set (σ × σ) := fun j => match j with
    | none => ∅
    | some (i, R) => {x | x.2 ∈ embed (P i * R) ∧ ∀ b y, y ∈ embed (Q i b * R) → (x.1, y) ∈ q b}
  refine (rgt_mono (b := ⋃ j, D j) ?_).trans ?_
  · rintro x ⟨i, R, hx⟩
    exact Set.mem_iUnion.mpr ⟨some (i, R), hx⟩
  rw [rgt_iUnion]
  refine iSup_le fun j => ?_
  rcases j with _ | ⟨i, R⟩
  · exact Comp.rgt_le_wp_of_rgTriple (p := ∅) (q' := fun _ => ∅) Comp.RGTriple.of_empty
      fun _ h => h.elim
  · exact Comp.rgt_le_wp_of_rgTriple ((h i R).mono_rg hr hg) fun _ hx => hx

/-- Under partial specifications: as `le_wp_of_frames`, a total specification being a partial
one. -/
theorem le_wp_of_frames_rgp {ι : Type} [Nonempty β] {rc gc : Set (σ × σ)} {m : Comp C β}
    {P : ι → Assertion (closedResource σ)} {Q : ι → β → Assertion (closedResource σ)}
    (h : ∀ i R, Comp.RGTriple (frameRely rc R) gc (embed (P i * R)) m fun b => embed (Q i b * R))
    (hr : r ⊆ rc) (hg : gc ⊆ g) (q : β → Set (σ × σ)) :
    rgp r g {x | ∃ i R, StableFrame r R ∧ x.2 ∈ embed (P i * R) ∧
        ∀ b y, y ∈ embed (Q i b * R) → (x.1, y) ∈ q b} ≤
      Comp.wp m fun b => rgp r g (q b) := by
  let D : Option (ι × Assertion (closedResource σ)) → Set (σ × σ) := fun j => match j with
    | none => ∅
    | some (i, R) => {x | StableFrame r R ∧ x.2 ∈ embed (P i * R) ∧
        ∀ b y, y ∈ embed (Q i b * R) → (x.1, y) ∈ q b}
  refine (rgp_mono (b := ⋃ j, D j) ?_).trans ?_
  · rintro x ⟨i, R, hx⟩
    exact Set.mem_iUnion.mpr ⟨some (i, R), hx⟩
  rw [rgp_iUnion]
  refine iSup_le fun j => ?_
  rcases j with _ | ⟨i, R⟩
  · exact Comp.rgp_le_wp_of_rgpTriple (p := ∅) (q' := fun _ => ∅)
      (Comp.RGPTriple.of_rgTriple Comp.RGTriple.of_empty) fun _ h => h.elim
  · by_cases hR : StableFrame r R
    · exact Comp.rgp_le_wp_of_rgpTriple
        (Comp.RGPTriple.of_rgTriple ((h i R).mono_rg (subset_frameRely hr hR) hg))
        fun _ hx => hx.2
    · exact Comp.rgp_le_wp_of_rgpTriple (p := ∅) (q' := fun _ => ∅)
        (Comp.RGPTriple.of_rgTriple Comp.RGTriple.of_empty) fun _ hx => (hR hx.1).elim

/-- Under partial specifications: as `le_wp_of_frames_const`. -/
theorem le_wp_of_frames_const_rgp {ι : Type} [Nonempty β] {rc gc : Set (σ × σ)} {m : Comp C β}
    {P : ι → Assertion (closedResource σ)} {Q : ι → β → Assertion (closedResource σ)}
    (h : ∀ i R, Comp.RGTriple rc gc (embed (P i * R)) m fun b => embed (Q i b * R))
    (hr : r ⊆ rc) (hg : gc ⊆ g) (q : β → Set (σ × σ)) :
    rgp r g {x | ∃ i R, x.2 ∈ embed (P i * R) ∧
        ∀ b y, y ∈ embed (Q i b * R) → (x.1, y) ∈ q b} ≤
      Comp.wp m fun b => rgp r g (q b) := by
  let D : Option (ι × Assertion (closedResource σ)) → Set (σ × σ) := fun j => match j with
    | none => ∅
    | some (i, R) => {x | x.2 ∈ embed (P i * R) ∧ ∀ b y, y ∈ embed (Q i b * R) → (x.1, y) ∈ q b}
  refine (rgp_mono (b := ⋃ j, D j) ?_).trans ?_
  · rintro x ⟨i, R, hx⟩
    exact Set.mem_iUnion.mpr ⟨some (i, R), hx⟩
  rw [rgp_iUnion]
  refine iSup_le fun j => ?_
  rcases j with _ | ⟨i, R⟩
  · exact Comp.rgp_le_wp_of_rgpTriple (p := ∅) (q' := fun _ => ∅)
      (Comp.RGPTriple.of_rgTriple Comp.RGTriple.of_empty) fun _ h => h.elim
  · exact Comp.rgp_le_wp_of_rgpTriple (Comp.RGPTriple.of_rgTriple ((h i R).mono_rg hr hg))
      fun _ hx => hx

/-- A separation-logic specification with a rely not depending on the frame, used from a phase
`S` that its rely and guarantee keep, under a rely and guarantee agreeing with its own on steps
from `S`: as `le_wp_of_frames_const`, with the state in `S` before the call, and after it. A
critical section proved with no interference, say, called where the thread holds the lock. -/
theorem le_wp_of_frames_const_phase [InfiniteSync C σ] {ι : Type} [Nonempty β]
    {rc gc : Set (σ × σ)} {m : Comp C β} {P : ι → Assertion (closedResource σ)}
    {Q : ι → β → Assertion (closedResource σ)} {S : Set σ}
    (h : ∀ i R, Comp.RGTriple rc gc (embed (P i * R)) m fun b => embed (Q i b * R))
    (hS : Stable S (rc ∪ gc)) (hr : ∀ x ∈ r, x.1 ∈ S → x ∈ rc) (hg : ∀ x ∈ gc, x.1 ∈ S → x ∈ g)
    (q : β → Set (σ × σ)) :
    rgt r g {x | x.2 ∈ S ∧ ∃ i R, x.2 ∈ embed (P i * R) ∧
        ∀ b y, y ∈ embed (Q i b * R) → y ∈ S → (x.1, y) ∈ q b} ≤
      Comp.wp m fun b => rgt r g (q b) := by
  let D : Option (ι × Assertion (closedResource σ)) → Set (σ × σ) := fun j => match j with
    | none => ∅
    | some (i, R) => {x | x.2 ∈ S ∧ x.2 ∈ embed (P i * R) ∧
        ∀ b y, y ∈ embed (Q i b * R) → y ∈ S → (x.1, y) ∈ q b}
  refine (rgt_mono (b := ⋃ j, D j) ?_).trans ?_
  · rintro x ⟨hx, i, R, hx'⟩
    exact Set.mem_iUnion.mpr ⟨some (i, R), hx, hx'⟩
  rw [rgt_iUnion]
  refine iSup_le fun j => ?_
  rcases j with _ | ⟨i, R⟩
  · exact Comp.rgt_le_wp_of_rgTriple (p := ∅) (q' := fun _ => ∅) Comp.RGTriple.of_empty
      fun _ h => h.elim
  · exact Comp.rgt_le_wp_of_rgTriple
      (((h i R).inv hS).restrict Set.inter_subset_right hS hr hg)
      fun _ hx => ⟨⟨hx.2.1, hx.1⟩, fun b y hy => hx.2.2 b y hy.1 hy.2⟩

/-- Under partial specifications: as `le_wp_of_frames_const_phase`, with no need for infinite
runs to synchronise. -/
theorem le_wp_of_frames_const_phase_rgp {ι : Type} [Nonempty β]
    {rc gc : Set (σ × σ)} {m : Comp C β} {P : ι → Assertion (closedResource σ)}
    {Q : ι → β → Assertion (closedResource σ)} {S : Set σ}
    (h : ∀ i R, Comp.RGTriple rc gc (embed (P i * R)) m fun b => embed (Q i b * R))
    (hS : Stable S (rc ∪ gc)) (hr : ∀ x ∈ r, x.1 ∈ S → x ∈ rc) (hg : ∀ x ∈ gc, x.1 ∈ S → x ∈ g)
    (q : β → Set (σ × σ)) :
    rgp r g {x | x.2 ∈ S ∧ ∃ i R, x.2 ∈ embed (P i * R) ∧
        ∀ b y, y ∈ embed (Q i b * R) → y ∈ S → (x.1, y) ∈ q b} ≤
      Comp.wp m fun b => rgp r g (q b) := by
  let D : Option (ι × Assertion (closedResource σ)) → Set (σ × σ) := fun j => match j with
    | none => ∅
    | some (i, R) => {x | x.2 ∈ S ∧ x.2 ∈ embed (P i * R) ∧
        ∀ b y, y ∈ embed (Q i b * R) → y ∈ S → (x.1, y) ∈ q b}
  refine (rgp_mono (b := ⋃ j, D j) ?_).trans ?_
  · rintro x ⟨hx, i, R, hx'⟩
    exact Set.mem_iUnion.mpr ⟨some (i, R), hx, hx'⟩
  rw [rgp_iUnion]
  refine iSup_le fun j => ?_
  rcases j with _ | ⟨i, R⟩
  · exact Comp.rgp_le_wp_of_rgpTriple (p := ∅) (q' := fun _ => ∅)
      (Comp.RGPTriple.of_rgTriple Comp.RGTriple.of_empty) fun _ h => h.elim
  · exact Comp.rgp_le_wp_of_rgpTriple
      ((Comp.RGPTriple.of_rgTriple ((h i R).inv hS)).restrict Set.inter_subset_right hS hr hg)
      fun _ hx => ⟨⟨hx.2.1, hx.1⟩, fun b y hy => hx.2.2 b y hy.1 hy.2⟩

/-- A triple under a rely, from one under any rely within it. -/
theorem rely_of {T : Set (σ × σ) → Prop} [SetRel.IsRefl r] [SetRel.IsTrans r]
    (h : ∀ (rely : Set (σ × σ)) [SetRel.IsRefl rely] [SetRel.IsTrans rely], rely ⊆ r → T rely) :
    T r :=
  h r subset_rfl

/-- The same, for a rely neither reflexive nor transitive. -/
theorem rely_of' {T : Set (σ × σ) → Prop} (h : ∀ rely : Set (σ × σ), rely ⊆ r → T rely) : T r :=
  h r subset_rfl

open Lean Meta Elab Tactic in
/-- On a specification `∀ R, …`, a family of triples over frames: introduce the frame `R`, and
the rely of its member as `rely`, with `hrely : rely ⊆ r` and `hR : StableFrame rely R`. The
member's rely is `frameRely r R`, the environment keeping `R`, made a variable reflexive and
transitive where `r` is; or one not depending on the frame, as without interference, made a
variable likewise. -/
elab "intro_frame " R:ident rely:ident hrely:ident hR:ident : tactic => do
  evalTactic (← `(tactic| intro $R:ident))
  let g ← getMainGoal
  g.withContext do
    let Rv := (← getLocalDeclFromUserName R.getId).toExpr
    let t ← instantiateMVars (← g.getType)
    let Rs ← Term.exprToSyntax Rv
    match t.find? fun e => e.isAppOfArity ``frameRely 3 && e.appArg! == Rv with
    | some fr =>
      let rs ← Term.exprToSyntax fr.appFn!.appArg!
      let frs ← Term.exprToSyntax fr
      evalTactic (← `(tactic| have $hrely:ident : $frs ⊆ $rs := SepRG.frameRely_subset))
      evalTactic (← `(tactic|
        have $hR:ident : SepRG.StableFrame $frs $Rs := SepRG.stableFrame_frameRely))
      let mut hs := #[hrely, hR]
      for (cls, n) in [(``SetRel.IsRefl, `instRefl), (``SetRel.IsTrans, `instTrans)] do
        let saved ← saveState
        try
          let h := mkIdent n
          evalTactic (← `(tactic| have $h:ident : $(mkIdent cls) $frs := inferInstance))
          hs := hs.push h
        catch _ => saved.restore
      evalTactic (← `(tactic| generalize $frs:term = $rely:ident at $hs* ⊢))
    | none =>
      -- A rely not depending on the frame: every frame is stable only without interference.
      let args := t.getAppArgs
      let idx := if t.isAppOf ``Comp.FTripleS then args.size - 6 else args.size - 5
      let some r := args[idx]? |
        throwError "intro_frame: not a family of triples over frames{indentExpr t}"
      let T ← withLocalDeclD `rely (← inferType r) fun v =>
        mkLambdaFVars #[v] (mkAppN t.getAppFn (args.set! idx v))
      let Ts ← Term.exprToSyntax T
      let inst ← (do
          let _ ← synthInstance (← mkAppM ``SetRel.IsRefl #[r])
          let _ ← synthInstance (← mkAppM ``SetRel.IsTrans #[r])
          pure true) <|> pure false
      if inst then
        evalTactic (← `(tactic| refine SepRG.rely_of (T := $Ts) ?_))
        evalTactic (← `(tactic| intro $rely:ident _ _ $hrely:ident))
      else
        evalTactic (← `(tactic| refine SepRG.rely_of' (T := $Ts) ?_))
        evalTactic (← `(tactic| intro $rely:ident $hrely:ident))
      try
        evalTactic (← `(tactic| have $hR:ident : SepRG.StableFrame $rely $Rs :=
          SepRG.stableFrame_of_subset_diagonal
            (Set.Subset.trans $hrely (by first | exact subset_rfl | simp))))
      catch _ =>
        throwError "intro_frame: under interference, the member at a frame relies on the \
          environment keeping it, `frameRely r R`"
  -- The member, as it is: `have` leaves annotations on the goal.
  let g ← getMainGoal
  g.withContext do
    replaceMainGoal [← g.replaceTargetDefEq (← instantiateMVars (← g.getType)).consumeMData]

end SepRG
