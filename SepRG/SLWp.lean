import SepRG.SLVCGen

/-!
# Separation logic, backwards

The precondition of a program for a postcondition, computed from the end, in the wand form: no
frame is computed, wands carry the rest of the state, and one entailment from the
specification's precondition is left at the start, closed by cancelling conjuncts and
introducing wands by the adjunction (as `sep_cancel` and `sep_wand` do), following `alg_wp`
(`SepRG.Algebraic`). Each rule is a one-state rely-guarantee triple whose precondition is a
function of its postcondition.

The triples are those of any family of specifications (`Comp.FTripleS`, `RGAlgebra.RGFamily`):
total ones (`Comp.RGTriple`) and partial ones (`Comp.RGPTriple`) alike. As in `rg_vcgen`, a loop
that need not exit asks each iteration that continues to take a step, and whether a step is
still owed is computed backwards with the precondition, as a flag: a write steps and owes none
before it, what does not step owes the step asked of it, the rest's owed step is asked of what
comes before, and a conditional owes one if either branch does. At the start nothing has
stepped, so a step still owed there is left as a condition, `False`, named `progress`.

Under interference a frame must survive the environment's steps, and a wand need not: it
describes states by what they could be completed to, which the environment may spoil. So the
frame of a step is the *stable wand* (`SepRG.stableWand`): the largest frame stable under the
rely beside which the step's postcondition gives the rest's precondition. Frames are closed
under suprema, so it is one; without interference it is the wand; and entailing it is entailing
the wand from a frame (`le_stableWand`), a local part beside the given frame, which is how the
entailment closes it. Writing `P -∗ᵣ Y` for it:

* returning: the postcondition at the result (`wp_pure`);
* bind: the rest's precondition is the first part's postcondition (`wp_bind`);
* a write through a lens, of a cell the environment fixes: `l ↦ v ∗ (l ↦ f v -∗ᵣ Y)`; through
  any setter, a prism say, of a focus the environment keeps, the same. These are not rules of
  their own: a write's specification is the small axiom over frames (`lensWrite_sl`,
  `setterWrite_sl`), registered, and the write is a call;
* a read: `l ↦ v ∗ (l ↦ v -∗ W)`, the rest's precondition `W` at the value read (`wp_read`); a
  read needs no stability, so its wand is the plain one;
* a call of a program with a separation-logic specification: `P ∗ (∀ b, Q b -∗ᵣ Y b)`
  (`wp_call`, `wp_call_fam`). The specification is a hypothesis of the goal, first, as for a
  program known only by its specification, or a registered lemma; a hypothesis's premises
  before its frame are asserted in its precondition as pure facts (`fTripleS_pure_imp`). Where
  the callee's rely and guarantee fit the caller's only from some states, a store into a
  segment the caller owns fitting where its index is in bounds say, the fit is asserted the same
  way, for the entailment to show from what is known there (`wp_call_fam_guarded`);
* threads with specifications in parallel: `P₁ ∗ P₂ ∗ (∀ b, Q₁ b.1 ∗ Q₂ b.2 -∗ᵣ Y b)`, with the
  rely-guarantee and footprint side conditions of `fTripleS_par_sep` (`wp_par_fam`);
* a loop: its invariant beside the stable wand from the invariant at the end (`wp_forIn`,
  `wp_while`); for a `while` loop whose progress is in the state, the invariant indexed by a
  bound, at some bound, each iteration that continues landing at a smaller one
  (`wp_while_bound`); for one that need not exit, under partial specifications, no variant, and
  each iteration that continues taking a step (`wp_while_partial`, `PWhileInv`);
* a conditional: the conditional of the branches' (`wp_ite`, `wp_dite`); a `match` on a
  variable, a value read or a call's result, or the recursor it reduces to: the same case
  analysis of the branches' preconditions (`RGVCGen.casesPre`), the rest's flag at each result
  being its own so that the analysis reaches it;
* anything else: `pull` of the exact relational condition, the states from which the rest meets
  the postcondition (`wp_any`), which the entailment turns back, by the adjunction of `embed`
  and `pull`, into a relational condition for `rg_vcgen`.

Values unknown when the precondition is built (what a read returns, a written cell's value, the
parameters of a callee's specification) are left to the entailment, which finds them by
matching. An assertion on the left defined as an existential, `⨆ c, ⌜c ∈ K⌝ * (p ↦ code c)`
say, is opened first, so that a value read may be the one it names; and a case analysis on a
variable, on either side, is split.
-/

namespace SepRG

open SepAlg Optics RGAlgebra PointedResource closedResource

variable {σ a : Type} {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set σ)] [SyncSteps C σ]
  {β γ : Type} {r g : Set (σ × σ)} {Fm : RGFamily C σ} {s : Bool}

/-- Returning: the postcondition at the result. It takes no step: one asked for is owed. -/
theorem wp_pure {b : β} {S : β → Bool} (Y : β → Assertion (closedResource σ))
    (hs : S b = true → s = true) :
    Comp.FTripleS Fm s r g (embed (Y b)) (Pure.pure b : Comp C β) S fun b => embed (Y b) :=
  Comp.FTripleS.pure subset_rfl hs

/-- Bind: the rest's precondition is the first part's postcondition, and a step the rest owes
is asked of the first part. -/
theorem wp_bind [Nonempty β] [Nonempty γ] {m : Comp C β} {k : β → Comp C γ}
    {W : Assertion (closedResource σ)} {W' : β → Assertion (closedResource σ)} {S₁ : β → Bool}
    {S : γ → Bool} {q : γ → Set σ}
    (h₂ : ∀ b, Comp.FTripleS Fm (S₁ b) r g (embed (W' b)) (k b) S q)
    (h₁ : Comp.FTripleS Fm s r g (embed W) m S₁ fun b => embed (W' b)) :
    Comp.FTripleS Fm s r g (embed W) (m >>= k) S q :=
  Comp.FTripleS.bind h₁ h₂

/-- A conditional: the conditional of the branches' preconditions; a step owed by either is
owed. -/
theorem wp_ite {c : Prop} [Decidable c] {m₁ m₂ : Comp C β} {W₁ W₂ : Assertion (closedResource σ)}
    {s₁ s₂ : Bool} {S : β → Bool} {q : β → Set σ}
    (h₁ : Comp.FTripleS Fm s₁ r g (embed W₁) m₁ S q)
    (h₂ : Comp.FTripleS Fm s₂ r g (embed W₂) m₂ S q) :
    Comp.FTripleS Fm (s₁ || s₂) r g (embed (if c then W₁ else W₂)) (if c then m₁ else m₂) S q := by
  split
  · exact h₁.mono_flag fun h => by simp [h]
  · exact h₂.mono_flag fun h => by simp [h]

/-- A dependent conditional. -/
theorem wp_dite {c : Prop} [Decidable c] {m₁ : c → Comp C β} {m₂ : ¬c → Comp C β}
    {W₁ : c → Assertion (closedResource σ)} {W₂ : ¬c → Assertion (closedResource σ)}
    {s₁ s₂ : Bool} {S : β → Bool} {q : β → Set σ}
    (h₁ : ∀ hc, Comp.FTripleS Fm s₁ r g (embed (W₁ hc)) (m₁ hc) S q)
    (h₂ : ∀ hc, Comp.FTripleS Fm s₂ r g (embed (W₂ hc)) (m₂ hc) S q) :
    Comp.FTripleS Fm (s₁ || s₂) r g (embed (if hc : c then W₁ hc else W₂ hc))
      (if hc : c then m₁ hc else m₂ hc) S q := by
  split
  · exact (h₁ _).mono_flag fun h => by simp [h]
  · exact (h₂ _).mono_flag fun h => by simp [h]

/-- Writing a cell: the small axiom, over frames, by any family; it steps. Registered as the
write's specification, so a write is used as any program with one is (`wp_call_fam`): from the
cell holding some value, beside the stable wand from the cell written. -/
@[rg_spec]
theorem lensWrite_sl (l : LawfulLens σ a) (f : a → a) (v : a) :
    ∀ R, Comp.FTripleS Fm false (frameRely (lensFixed l) R) (Set.diagonal σ ∪ lensWrite l f)
      (embed ((l ↦ₐ v) * R)) (Comp.pstep (C := C) (lensWrite l f)) (fun _ => true)
      fun _ => embed ((l ↦ₐ f v) * R) := by
  intro_frame R rely hrely hR
  exact fTripleS_pstep_lensWrite rfl subset_rfl (hR _ (local_pt fun _ hx => hrely hx))
    (hR _ (local_pt fun _ hx => hrely hx))

/-- Writing through any setter: the small axiom, over frames, by any family; it steps. -/
@[rg_spec]
theorem setterWrite_sl {O : Type} [ToSetter O σ a] (o : O) (f : a → a) (v : a) :
    ∀ R, Comp.FTripleS Fm false (frameRely (setterFixed o) R) (Set.diagonal σ ∪ setterWrite o f)
      (embed ((o ↦ₐ v) * R)) (Comp.pstep (C := C) (setterWrite o f)) (fun _ => true)
      fun _ => embed ((o ↦ₐ f v) * R) := by
  intro_frame R rely hrely hR
  exact fTripleS_pstep_setterWrite rfl subset_rfl (hR _ (local_pt_setter hrely))
    (hR _ (local_pt_setter hrely))

/-- A read through a lens: the cell holding some value, and the wand from it to the rest's
precondition at that value. A step the rest owes is owed before. -/
theorem wp_read {l : LawfulLens σ a} {k : a → Comp C γ}
    {W : a → Assertion (closedResource σ)} {S : γ → Bool} {q : γ → Set σ}
    (h : ∀ v, Comp.FTripleS Fm s r g (embed (W v)) (k v) S q) :
    Comp.FTripleS Fm s r g (embed (⨆ v, (l ↦ₐ v) * ((l ↦ₐ v) -∗ W v)))
      (Comp.read l.get >>= k) S q := by
  rw [embed_gc.l_iSup]
  refine Comp.FTripleS.pre_iUnion fun v => ?_
  have : Nonempty a := ⟨v⟩
  exact Comp.FTripleS.read_bind (fun _ hs => get_of_mem_embed_pt hs)
    (Comp.FTripleS.conseq (embed_mono wand_elim) (fun _ => subset_rfl) (h v))

/-- A read, the rest owing a step that may depend on the value read: what it owes at any value
is owed. -/
theorem wp_read_flag {l : LawfulLens σ a} {k : a → Comp C γ}
    {W : a → Assertion (closedResource σ)} {s' : a → Bool} {S : γ → Bool} {q : γ → Set σ}
    (h : ∀ v, Comp.FTripleS Fm (s' v) r g (embed (W v)) (k v) S q)
    (hs : ∀ v, s' v = true → s = true) :
    Comp.FTripleS Fm s r g (embed (⨆ v, (l ↦ₐ v) * ((l ↦ₐ v) -∗ W v)))
      (Comp.read l.get >>= k) S q :=
  wp_read fun v => (h v).mono_flag (hs v)

/-- A call of a program with a separation-logic specification, a family of triples over frames:
its precondition, and the stable wand from its postcondition to the rest's, as the frame. The
member at that frame must rely on no more than the environment does: for a member relying on
the environment keeping its frame, the stable wand is kept (`subset_frameRely`). A step asked
for where the program takes none is owed before. -/
theorem wp_call {ρ : Assertion (closedResource σ) → Set (σ × σ)} {gc : Set (σ × σ)}
    {m : Comp C β} {P : Assertion (closedResource σ)} {Q Y : β → Assertion (closedResource σ)}
    {Sc S : β → Bool}
    (h : ∀ R, Comp.FTripleS Fm false (ρ R) gc (embed (P * R)) m Sc fun b => embed (Q b * R))
    (hr : r ⊆ ρ (stableWand r Q Y)) (hg : gc ⊆ g)
    (hs : ∀ b, S b = true → Sc b = false → s = true) :
    Comp.FTripleS Fm s r g (embed (P * stableWand r Q Y)) m S fun b => embed (Y b) :=
  Comp.FTripleS.of_steps (Comp.FTripleS.conseq subset_rfl
    (fun b => embed_mono (stableWand_elim (r := r) (Q := Q) (Y := Y) b))
    ((h _).mono_rg hr hg)) hs

/-- A specification under a premise, with the premise asserted in its precondition instead: from
where it fails, nothing is claimed. So a hypothesis `∀ c ∈ K, ∀ R, …` is a family over frames,
its premise a pure fact `⌜c ∈ K⌝` for the entailment to establish. -/
theorem fTripleS_pure_imp {φ : Prop} {ρ : Assertion (closedResource σ) → Set (σ × σ)}
    {gc : Set (σ × σ)} {m : Comp C β} {P : Assertion (closedResource σ)}
    {Q : β → Assertion (closedResource σ)} {S : β → Bool}
    (h : φ → ∀ R, Comp.FTripleS Fm s (ρ R) gc (embed (P * R)) m S fun b => embed (Q b * R)) :
    ∀ R, Comp.FTripleS Fm s (ρ R) gc (embed ((⌜φ⌝ * P) * R)) m S fun b => embed (Q b * R) :=
  fun R => (Comp.FTripleS.pre_iUnion fun hφ : φ => h hφ R).conseq (fun x hx => by
      rw [mul_assoc] at hx
      obtain ⟨hφ, hx⟩ := mem_embed_pureA_sep hx
      exact Set.mem_iUnion.mpr ⟨hφ, hx⟩) fun _ => subset_rfl

/-- The same for a family's plain triples. -/
theorem fTriple_pure_imp {φ : Prop} {ρ : Assertion (closedResource σ) → Set (σ × σ)}
    {gc : Set (σ × σ)} {m : Comp C β} {P : Assertion (closedResource σ)}
    {Q : β → Assertion (closedResource σ)}
    (h : φ → ∀ R, Comp.FTriple Fm (ρ R) gc (embed (P * R)) m fun b => embed (Q b * R)) :
    ∀ R, Comp.FTriple Fm (ρ R) gc (embed ((⌜φ⌝ * P) * R)) m fun b => embed (Q b * R) :=
  fTripleS_pure_imp (s := true) (S := fun _ => false) h

/-- The same for total triples. -/
theorem rgTriple_pure_imp {φ : Prop} {ρ : Assertion (closedResource σ) → Set (σ × σ)}
    {gc : Set (σ × σ)} {m : Comp C β} {P : Assertion (closedResource σ)}
    {Q : β → Assertion (closedResource σ)}
    (h : φ → ∀ R, Comp.RGTriple (ρ R) gc (embed (P * R)) m fun b => embed (Q b * R)) :
    ∀ R, Comp.RGTriple (ρ R) gc (embed ((⌜φ⌝ * P) * R)) m fun b => embed (Q b * R) :=
  fTriple_pure_imp (Fm := rgtFamily) h

/-- The same for partial triples. -/
theorem rgpTriple_pure_imp {φ : Prop} {ρ : Assertion (closedResource σ) → Set (σ × σ)}
    {gc : Set (σ × σ)} {m : Comp C β} {P : Assertion (closedResource σ)}
    {Q : β → Assertion (closedResource σ)}
    (h : φ → ∀ R, Comp.RGPTriple (ρ R) gc (embed (P * R)) m fun b => embed (Q b * R)) :
    ∀ R, Comp.RGPTriple (ρ R) gc (embed ((⌜φ⌝ * P) * R)) m fun b => embed (Q b * R) :=
  fTriple_pure_imp (Fm := rgpFamily) h

/-- A call, by a family of specifications over what the call does not fix: for some
parameter, its precondition and the stable wand from its postcondition. -/
theorem wp_call_fam {ι : Type} {ρ : ι → Assertion (closedResource σ) → Set (σ × σ)}
    {gc : ι → Set (σ × σ)}
    {m : Comp C β} {P : ι → Assertion (closedResource σ)} {Q : ι → β → Assertion (closedResource σ)}
    {Y : β → Assertion (closedResource σ)} {Sc : ι → β → Bool} {S : β → Bool}
    (h : ∀ i R, Comp.FTripleS Fm false (ρ i R) (gc i) (embed (P i * R)) m (Sc i)
      fun b => embed (Q i b * R))
    (hr : ∀ i, r ⊆ ρ i (stableWand r (Q i) Y))
    (hg : ∀ i, gc i ⊆ g) (hs : ∀ i b, S b = true → Sc i b = false → s = true) :
    Comp.FTripleS Fm s r g (embed (⨆ i, P i * stableWand r (Q i) Y)) m S
      fun b => embed (Y b) := by
  rw [embed_gc.l_iSup]
  exact Comp.FTripleS.pre_iUnion fun i => wp_call (h i) (hr i) (hg i) (hs i)

/-- A call whose rely and guarantee fit the caller's only from where it is made: a write
through a pointer into a segment the caller owns, say, fits only where the pointer is in
bounds. The fit is asserted in the precondition as pure facts, for the entailment to show
from what is known there. For a member relying on the environment keeping its frame, and
within some `L`, the frame is kept (`subset_frameRely`), so the fact asserted is the
environment within `L`. -/
theorem wp_call_fam_guarded {ι : Type} {L : ι → Set (σ × σ)} {gc : ι → Set (σ × σ)}
    {m : Comp C β} {P : ι → Assertion (closedResource σ)} {Q : ι → β → Assertion (closedResource σ)}
    {Y : β → Assertion (closedResource σ)} {Sc : ι → β → Bool} {S : β → Bool}
    (h : ∀ i R, Comp.FTripleS Fm false (frameRely (L i) R) (gc i) (embed (P i * R)) m (Sc i)
      fun b => embed (Q i b * R))
    (hs : ∀ i b, S b = true → Sc i b = false → s = true) :
    Comp.FTripleS Fm s r g (embed (⨆ i, ⌜r ⊆ L i⌝ * (⌜gc i ⊆ g⌝ *
      (P i * stableWand r (Q i) Y)))) m S fun b => embed (Y b) := by
  rw [embed_gc.l_iSup]
  refine Comp.FTripleS.pre_iUnion fun i => ?_
  by_cases hr : r ⊆ L i
  · by_cases hg : gc i ⊆ g
    · simpa only [pureA_sep_of hr, pureA_sep_of hg] using
        wp_call (h i) (subset_frameRely hr stableFrame_stableWand) hg (hs i)
    · refine Comp.FTripleS.of_empty.conseq (fun x hx => ?_) fun _ => subset_rfl
      rw [pureA_sep_of hr] at hx
      exact absurd (mem_embed_pureA_sep hx).1 hg
  · refine Comp.FTripleS.of_empty.conseq (fun x hx => ?_) fun _ => subset_rfl
    exact absurd (mem_embed_pureA_sep hx).1 hr

/-- Threads in parallel, each by a family of specifications: for some parameters, their
preconditions separated, and the stable wand from their postconditions separated. Each thread
is used at the frame `⊤`, owns a footprint and moves within it, and relies on the environment
and the other's guarantee where the footprints separate (`fTripleS_par_sep`). A step asked for
is owed before only where neither thread takes one. -/
theorem wp_par_fam [InfiniteSync C σ] {ι₁ ι₂ β₁ β₂ : Type}
    [Nonempty β₁] [Nonempty β₂] {m₁ : Comp C β₁} {m₂ : Comp C β₂}
    {ρ₁ : ι₁ → Assertion (closedResource σ) → Set (σ × σ)}
    {ρ₂ : ι₂ → Assertion (closedResource σ) → Set (σ × σ)}
    {g₁ : ι₁ → Set (σ × σ)} {g₂ : ι₂ → Set (σ × σ)}
    {P₁ : ι₁ → Assertion (closedResource σ)} {P₂ : ι₂ → Assertion (closedResource σ)}
    {Q₁ : ι₁ → β₁ → Assertion (closedResource σ)} {Q₂ : ι₂ → β₂ → Assertion (closedResource σ)}
    {B₁ : ι₁ → ClosedSet (commuteRel σ)} {B₂ : ι₂ → ClosedSet (commuteRel σ)}
    {Y : β₁ × β₂ → Assertion (closedResource σ)} {S₁ : ι₁ → β₁ → Bool} {S₂ : ι₂ → β₂ → Bool}
    {S : β₁ × β₂ → Bool}
    (h₁ : ∀ i R, Comp.FTripleS Fm false (ρ₁ i R) (g₁ i) (embed (P₁ i * R)) m₁ (S₁ i)
      fun b => embed (Q₁ i b * R))
    (h₂ : ∀ j R, Comp.FTripleS Fm false (ρ₂ j R) (g₂ j) (embed (P₂ j * R)) m₂ (S₂ j)
      fun b => embed (Q₂ j b * R))
    (hP₁ : ∀ i, Footprint (B₁ i) (P₁ i)) (hP₂ : ∀ j, Footprint (B₂ j) (P₂ j))
    (hQ₁ : ∀ i b, Footprint (B₁ i) (Q₁ i b)) (hQ₂ : ∀ j b, Footprint (B₂ j) (Q₂ j b))
    (hI₁ : ∀ i b, Idem (Q₁ i b)) (hI₂ : ∀ j b, Idem (Q₂ j b))
    (hm₁ : ∀ i, MovesWithin (B₁ i) (g₁ i)) (hm₂ : ∀ j, MovesWithin (B₂ j) (g₂ j))
    (hr₁ : ∀ i j, B₁ i ## B₂ j → r ∪ g₂ j ⊆ ρ₁ i ⊤)
    (hr₂ : ∀ i j, B₁ i ## B₂ j → r ∪ g₁ i ⊆ ρ₂ j ⊤)
    (hg : ∀ i j, g₁ i ∪ g₂ j ⊆ g)
    (hs : ∀ i j b, S b = true → (S₁ i b.1 || S₂ j b.2) = false → s = true) :
    Comp.FTripleS Fm s r g
      (embed (⨆ i, ⨆ j, P₁ i * P₂ j * stableWand r (fun b => Q₁ i b.1 * Q₂ j b.2) Y))
      (Comp.par m₁ m₂) S fun b => embed (Y b) := by
  rw [embed_gc.l_iSup]
  refine Comp.FTripleS.pre_iUnion fun i => ?_
  rw [embed_gc.l_iSup]
  exact Comp.FTripleS.pre_iUnion fun j => wp_call
    (fTripleS_par_sep (h₁ i ⊤) (h₂ j ⊤) (hP₁ i) (hP₂ j) (hQ₁ i) (hQ₂ j) (hI₁ i) (hI₂ j) (hm₁ i)
      (hm₂ j) (hr₁ i j) (hr₂ i j) (hg i j))
    (subset_frameRely subset_rfl stableFrame_stableWand) subset_rfl (hs i j)

/-- A `for` loop over a list: its invariant at the start, beside the wand from the invariant at
the end to the postcondition, which is the frame of every iteration. -/
theorem wp_forIn {κ : Type} {L : List κ} {f : κ → γ → Comp C (ForInStep γ)} {b : γ}
    {S : γ → Bool} (I : List κ → γ → Assertion (closedResource σ))
    {Y : γ → Assertion (closedResource σ)}
    (hstep : ∀ (done : List κ) (x : κ) (rest : List κ) (acc : γ),
      List.append done (x :: rest) = L →
      Comp.FTriple Fm r g (embed (I (x :: rest) acc * stableWand r (I []) Y)) (f x acc)
        fun s => embed (match s with
          | .done b' => I [] b' * stableWand r (I []) Y
          | .yield b' => I rest b' * stableWand r (I []) Y))
    (hs : ∀ c, S c = true → s = true) :
    Comp.FTripleS Fm s r g (embed (I L b * stableWand r (I []) Y)) (forIn L b f) S
      fun b' => embed (Y b') := by
  have : Nonempty γ := ⟨b⟩
  refine Comp.FTripleS.of_fTriple (Comp.FTriple.conseq subset_rfl
    (fun b' => embed_mono (stableWand_elim (r := r) (Q := I []) b')) ?_) hs
  exact Comp.FTriple.forIn_list (I := fun rest acc => embed (I rest acc * stableWand r (I []) Y))
    (fun d x rest acc h => Comp.FTriple.conseq (fun _ h => h)
      (fun s => by cases s <;> exact fun _ h => h) (hstep d x rest acc h))
    (fun _ _ h => h) b

/-- A `while` or `repeat` loop: its invariant at the start, beside the wand from what it exits
with to the postcondition. -/
theorem wp_while {f : Unit → γ → Comp C (ForInStep γ)} {b : γ} {S : γ → Bool} (W : WhileInv γ σ)
    {Y : γ → Assertion (closedResource σ)}
    (hdec : ∀ b b', ¬ W.variant b' < W.variant b → (f () b).ret (.yield b') = (f () b).div)
    (hstep : ∀ acc, Comp.FTriple Fm r g (embed (W.inv acc * stableWand r W.exit Y)) (f () acc)
      fun s => embed (match s with
        | .done b' => W.exit b' * stableWand r W.exit Y
        | .yield b' => W.inv b' * stableWand r W.exit Y))
    (hs : ∀ c, S c = true → s = true) :
    Comp.FTripleS Fm s r g (embed (W.inv b * stableWand r W.exit Y)) (forIn Lean.Loop.mk b f) S
      fun b' => embed (Y b') := by
  have : Nonempty γ := ⟨b⟩
  refine Comp.FTripleS.of_fTriple (Comp.FTriple.conseq subset_rfl
    (fun b' => embed_mono (stableWand_elim (r := r) (Q := W.exit) b')) ?_) hs
  exact Comp.FTriple.loop (I := fun b => embed (W.inv b * stableWand r W.exit Y)) W.variant hdec
    (fun b => Comp.FTriple.conseq (fun _ h => h) (fun s => by cases s <;> exact fun _ h => h)
      (hstep b)) b

/-- A `while` or `repeat` loop that need not exit, for partial correctness: its invariant at the
start, beside the wand from what it exits with to the postcondition. No variant: each iteration
that continues takes a step. -/
theorem wp_while_partial {f : Unit → γ → Comp C (ForInStep γ)} {b : γ} {S : γ → Bool}
    (W : PWhileInv γ σ) {Y : γ → Assertion (closedResource σ)}
    (hstep : ∀ acc, Comp.FTripleS rgpFamily false r g
      (embed (W.inv acc * stableWand r W.exit Y)) (f () acc)
      (fun s => match s with
        | .yield _ => true
        | .done _ => false)
      fun s => embed (match s with
        | .done b' => W.exit b' * stableWand r W.exit Y
        | .yield b' => W.inv b' * stableWand r W.exit Y))
    (hs : ∀ c, S c = true → s = true) :
    Comp.FTripleS rgpFamily s r g (embed (W.inv b * stableWand r W.exit Y))
      (forIn Lean.Loop.mk b f) S fun b' => embed (Y b') :=
  Comp.FTripleS.of_fTriple (Comp.FTriple.conseq subset_rfl
    (fun b' => embed_mono (stableWand_elim (r := r) (Q := W.exit) b'))
    (Comp.FTriple.while_partial f (I := fun b => embed (W.inv b * stableWand r W.exit Y))
      (Q := fun b => embed (W.exit b * stableWand r W.exit Y))
      (fun acc => Comp.FTripleS.conseq (fun _ h => h) (fun s => by cases s <;> exact fun _ h => h)
        (hstep acc)) b)) hs

/-- Anything: the states from which it meets the postcondition, as an assertion. Its exact
relational condition, turned back by the adjunction of `embed` and `pull`. -/
theorem wp_any [Nonempty β] {m : Comp C β} {S : β → Bool} {q : β → Set σ} :
    Comp.FTripleS Fm s r g
      (embed (pull {x | Comp.FTripleS Fm s r g {x} m S q} : Assertion (closedResource σ)))
      m S q := by
  refine Comp.FTripleS.conseq (embed_gc.l_u_le _) (fun _ => subset_rfl) ?_
  have e : {x | Comp.FTripleS Fm s r g {x} m S q} =
      ⋃ x : {x // Comp.FTripleS Fm s r g {x} m S q}, {x.1} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_singleton_iff]
    exact ⟨fun h => ⟨⟨x, h⟩, rfl⟩, fun ⟨t, e⟩ => e ▸ t.2⟩
  rw [e]
  exact Comp.FTripleS.pre_iUnion fun x => x.2

/-! ### Entailments -/

/-- A pure fact on the left is a hypothesis. -/
theorem le_of_pure_left {X Y Q : Assertion (closedResource σ)} {φ : Prop} (e : X = ⌜φ⌝ * Y)
    (h : φ → Y ≤ Q) : X ≤ Q := by
  rw [e]
  by_cases hφ : φ
  · rw [pureA_sep_of hφ]
    exact h hφ
  · have hb : (⌜φ⌝ : Assertion (closedResource σ)) = ⊥ :=
      le_bot_iff.mp fun r hr => hφ ((pureA_apply φ r).mp hr).1
    rw [hb, sep_comm, sep_bot]
    exact bot_le

/-- An existential on the left is a variable. -/
theorem le_of_iSup_left {ι : Sort*} {X Y Q : Assertion (closedResource σ)}
    {P : ι → Assertion (closedResource σ)} (e : X = (⨆ i, P i) * Y) (h : ∀ i, P i * Y ≤ Q) :
    X ≤ Q := by
  rw [e, exists_sep]
  exact iSup_le h

/-- An existential on the right: a witness. -/
theorem le_iSup_right {ι : Sort*} {X Q G : Assertion (closedResource σ)}
    {P : ι → Assertion (closedResource σ)} (e : Q = (⨆ i, P i) * G) (i : ι) (h : X ≤ P i * G) :
    X ≤ Q := by
  rw [e, exists_sep]
  exact le_iSup_of_le i h

/-- Prove a triple from a given precondition: compute the precondition backwards, and leave the
entailment, and that a step owed is not owed before the start unless it may be. -/
theorem fTripleS_of_le {m : Comp C β} {S : β → Bool} {q : β → Set σ} {s' : Bool}
    {X W : Assertion (closedResource σ)} (h : Comp.FTripleS Fm s' r g (embed W) m S q)
    (hle : X ≤ W) (hs : s' = true → s = true) : Comp.FTripleS Fm s r g (embed X) m S q :=
  (h.mono_flag hs).conseq (embed_mono hle) fun _ => subset_rfl

/-- Without interference, every cell is fixed. -/
theorem fixes_of_subset_diagonal {l : LawfulLens σ a} (h : r ⊆ Set.diagonal σ) :
    ∀ x ∈ r, l.get x.2 = l.get x.1 := fun x hx => by
  rw [show x.2 = x.1 from (h hx).symm]

macro_rules
  | `(tactic| sl_fixes) =>
    `(tactic| exact SepRG.fixes_of_subset_diagonal ‹_ ⊆ Set.diagonal _›)

/-- A `while` or `repeat` loop whose progress is in the state: its invariant at some bound,
beside the stable wand from what it exits with to the postcondition. Each iteration that
continues lands in the invariant at a smaller bound (`Comp.RGTriple.loop_ghost`). -/
theorem wp_while_bound {f : Unit → γ → Comp C (ForInStep γ)} {b : γ} {S : γ → Bool}
    (W : WhileBound γ σ) {Y : γ → Assertion (closedResource σ)}
    (hstep : ∀ k acc, Comp.FTriple Fm r g (embed (W.inv k acc * stableWand r W.exit Y))
      (f () acc) fun s => embed (match s with
        | .done b' => W.exit b' * stableWand r W.exit Y
        | .yield b' => (⨆ n, ⌜n < k⌝ * W.inv n b') * stableWand r W.exit Y))
    (hs : ∀ c, S c = true → s = true) :
    Comp.FTripleS Fm s r g (embed ((⨆ k, W.inv k b) * stableWand r W.exit Y))
      (forIn Lean.Loop.mk b f) S fun b' => embed (Y b') := by
  have : Nonempty γ := ⟨b⟩
  set F := stableWand r W.exit Y
  have hpre : embed ((⨆ k, W.inv k b) * F) = ⋃ k, embed (W.inv k b * F) := by
    rw [exists_sep, embed_gc.l_iSup]
    rfl
  rw [hpre]
  refine Comp.FTripleS.of_fTriple (Comp.FTriple.conseq subset_rfl
    (fun b' => embed_mono (stableWand_elim (r := r) (Q := W.exit) (Y := Y) b'))
    (Comp.FTriple.loop_ghost (I := fun k acc => embed (W.inv k acc * F)) (fun k acc => ?_) b)) hs
  refine Comp.FTriple.conseq subset_rfl (fun s => ?_) (hstep k acc)
  cases s with
  | done b' => exact subset_rfl
  | yield b' =>
    intro x hx
    have hle : (⨆ n, ⌜n < k⌝ * W.inv n b') * F ≤ ⨆ n, ⨆ (_ : n < k), W.inv n b' * F := by
      rw [exists_sep]
      refine iSup_mono fun n => ?_
      rw [sep_assoc]
      exact le_of_pure_left rfl fun h => le_iSup_of_le h le_rfl
    have hx' := embed_mono hle hx
    rw [embed_gc.l_iSup] at hx'
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx'
    rw [embed_gc.l_iSup] at hn
    obtain ⟨h, hn⟩ := Set.mem_iUnion.mp hn
    exact Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨h, hn⟩⟩

namespace SLWp

open Lean Meta Elab Tactic SLVCGen

/-- A triple's parts. -/
structure Parts where
  /-- The family of specifications. -/
  fam : Expr
  /-- Whether a step is taken before. -/
  flag : Expr
  rely : Expr
  guar : Expr
  pre : Expr
  prog : Expr
  /-- The results on which a step is asked for. -/
  steps : Expr
  post : Expr

/-- The goal's parts. -/
def parts? (t : Expr) : Option Parts := do
  guard (t.isAppOf ``Comp.FTripleS)
  let args := t.getAppArgs
  let n := args.size
  return ⟨args[n - 8]!, args[n - 7]!, args[n - 6]!, args[n - 5]!, args[n - 4]!, args[n - 3]!,
    args[n - 2]!, args[n - 1]!⟩

/-- Apply a rule, returning the goals it leaves. -/
def applyRule (g : MVarId) (rule : Name) : MetaM (List MVarId) := do
  let gs ← g.apply (← mkConstWithFreshMVarLevels rule) { newGoals := .all }
  -- What is not a proof (a precondition, a value) is found by matching later.
  for g in gs do
    unless ← isProp (← g.getType) do g.setKind .natural
  return gs

/-- The goals among `gs` that are triples, and the others. -/
def splitTriples (gs : List MVarId) : MetaM (List MVarId × List MVarId) :=
  gs.partitionM fun g => return (← instantiateMVars (← g.getType)).isAppOf ``Comp.FTripleS

/-- A triple of a family, total or partial, as one owing no step. -/
def toFlagged (g : MVarId) : TacticM MVarId := g.withContext do
  let t := (← instantiateMVars (← g.getType)).consumeMData
  let tac? ← if t.isAppOf ``Comp.RGTriple then
      pure (some (← `(tactic| refine Comp.RGTriple.iff_fTriple.mpr
        ((Comp.FTriple.iff_fTripleS (S := fun _ => false)).mpr ?_))))
    else if t.isAppOf ``Comp.RGPTriple then
      pure (some (← `(tactic| refine Comp.RGPTriple.iff_fTriple.mpr
        ((Comp.FTriple.iff_fTripleS (S := fun _ => false)).mpr ?_))))
    else if t.isAppOf ``Comp.FTriple then
      pure (some (← `(tactic| refine (Comp.FTriple.iff_fTripleS (S := fun _ => false)).mpr ?_)))
    else pure none
  let some tac := tac? | return g
  match ← runTac g tac with
  | [g'] => return g'
  | _ => return g

/-- Whether a side condition is about steps owed: `∀ b, S b = true → s = true`. -/
def flagCond? (t : Expr) : MetaM (Option Expr) :=
  forallTelescope t fun _ body => do
    let body ← instantiateMVars body
    unless body.isAppOfArity ``Eq 3 && body.getArg! 0 == mkConst ``Bool &&
      body.getArg! 2 == mkConst ``Bool.true do return none
    return some (body.getArg! 1)

/-- Close a condition on steps owed. A flag not yet known is set to owe none if none is asked
for, and to owe one otherwise; what cannot be closed is a step missing, left as `progress`. -/
def closeFlagCond (g : MVarId) : TacticM (List MVarId) := g.withContext do
  if ← g.isAssigned then return []
  let some s ← flagCond? (← instantiateMVars (← g.getType)) | return [g]
  -- By cases on a value matched on, `Option.rec false (fun _ => false) b = true` say.
  let tac ← `(tactic| first
    | (simp; done)
    | (intros; simp_all; done)
    | decide
    | (intro b; cases b <;> (intros; simp_all; done)))
  let close (g : MVarId) : TacticM Bool := do
    let saved ← saveState
    try
      if (← runTac g tac).isEmpty then return true
      saved.restore
      return false
    catch _ =>
      saved.restore
      return false
  let s ← instantiateMVars s
  -- A free flag, or one free but for the variables of a case it is in: try each value.
  let free ← match s.getAppFn with
    | .mvar m => do pure !(← m.isAssigned)
    | _ => pure false
  if free then
    for v in [``Bool.false, ``Bool.true] do
      let saved ← saveState
      if ← isDefEq s (mkConst v) then
        if ← close g then return []
      saved.restore
    return [g]
  if ← close g then return []
  -- What is left is a step not taken: the condition as simp leaves it.
  let gs ← runTac g (← `(tactic| try simp))
  for g' in gs do g'.setTag `progress
  return gs

/-! #### The entailment -/

/-- Close what is left of an entailment's side conditions: equations of values and pure facts,
once what they mention is known. -/
def closeFacts (gs : List MVarId) : TacticM (List MVarId) :=
  gs.foldlM (fun acc g => do
    if ← g.isAssigned then return acc
    if !(← isProp (← g.getType)) then return acc ++ [g]
    -- A fact about a value not yet found is left: unifying it could find a wrong one.
    if (← instantiateMVars (← g.getType)).hasExprMVar then return acc ++ [g]
    -- A call's rely or guarantee fitting the caller's, from what is known here.
    let t := (← instantiateMVars (← g.getType)).consumeMData
    if (t.isAppOfArity ``HasSubset.Subset 4 || t.isAppOfArity ``LE.le 4) &&
        (t.getArg! 0).isAppOf ``Set then
      let saved ← saveState
      let gs ← runTac g (← `(tactic| try change _ ⊆ _))
      let gs ← if t.appArg!.consumeMData.isAppOfArity ``SepRG.frameRely 3 then
          gs.foldlM (fun acc g => return acc ++ (← runTac g (← `(tactic|
            refine SepRG.subset_frameRely ?_ SepRG.stableFrame_stableWand)))) []
        else pure gs
      let gs ← gs.foldlM (fun acc g => do
        return acc ++ (← runTac g (← `(tactic| first | (sl_rely; done) | (rg_side; done) | skip))))
        []
      if gs.isEmpty then return acc
      saved.restore
    let tac ← `(tactic| first | rfl | (simp; done) | omega | contradiction | skip)
    let gs ← runTac g tac
    let gs ← gs.foldlM (fun acc g => do
      let saved ← saveState
      try
        let r ← runTac g (← `(tactic| (exfalso; simp_all)))
        if r.isEmpty then return acc
        saved.restore
        return acc ++ [g]
      catch _ =>
        saved.restore
        return acc ++ [g]) []
    return acc ++ gs) []

/-- Close `StableFrame r X`: without interference anything is; otherwise one conjunct is a
frame (the given one, a stable wand, `⊤`) and the rest is local. -/
partial def closeFrame (g : MVarId) : TacticM (List MVarId) := g.withContext do
  let X := (← instantiateMVars (← g.getType)).appArg!
  -- Matched by shape: unifying with a frame's form can unfold the assertions far.
  let saved ← saveState
  let direct ← try
      if X.isAppOf ``SepRG.stableWand then
        runTac g (← `(tactic| exact SepRG.stableFrame_stableWand))
      else if X.isAppOf ``Top.top then runTac g (← `(tactic| exact SepRG.stableFrame_top))
      else
        match ← frameHyp? with
        | some (hR, R) =>
          if R == X then g.assign hR; pure []
          else runTac g (← `(tactic| first
            | exact SepRG.stableFrame_of_subset_diagonal ‹_ ⊆ Set.diagonal _›
            | exact SepRG.stableFrame_of_subset_diagonal subset_rfl
            | fail))
        | none => runTac g (← `(tactic| first
            | exact SepRG.stableFrame_of_subset_diagonal ‹_ ⊆ Set.diagonal _›
            | exact SepRG.stableFrame_of_subset_diagonal subset_rfl
            | fail))
    catch _ => pure [g]
  if direct.isEmpty then return []
  saved.restore
  let isFrame (a : Expr) : MetaM Bool := do
    if a.isAppOf ``SepRG.stableWand || a.isAppOf ``Top.top then return true
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let ty ← instantiateMVars d.type
      if ty.isAppOf ``SepRG.StableFrame && ty.appArg! == a then return true
    return false
  let some (F, A, _) ← focusBy X isFrame |
    runTac g (← `(tactic| (apply SepRG.stableFrame_of_local; sl_local)))
  -- The local part first, the frame last.
  let some e ← acEq X A F | return [g]
  let gs ← runTac g (← `(tactic| refine SepRG.stableFrame_sep (R := $(← Term.exprToSyntax F))
    ?_ ?_ $(← Term.exprToSyntax e)))
  let [hF, hA] := gs | return gs
  return (← closeFrame hF) ++ (← runTac hA (← `(tactic| sl_local)))

/-- The major premise of a recursor or `casesOn` application, `Option.rec a f b` say: what a
`match` becomes once its matcher is unfolded. -/
def recMajor? (m : Expr) : MetaM (Option Expr) := do
  let .const c _ := m.getAppFn | return none
  let env ← getEnv
  if let some (.recInfo rv) := env.find? c then
    return m.getAppArgs[rv.getMajorIdx]?
  if isCasesOnRecursor env c then
    let some (.inductInfo iv) := env.find? c.getPrefix | return none
    return m.getAppArgs[iv.numParams + 1 + iv.numIndices]?
  return none

/-- Close an entailment `X ≤ Q` between assertions by the two generic moves, residuation
(`residuate`) and cancellation up to associativity and commutativity (`ac_cancel`, with the
hint `pt_le_of_eq`: points-to through the same setter cancel, leaving equations of values).
Between them, the rules of the assertions: universals, pure facts and existentials on the
left; pure facts and witnesses on the right; a stable wand on the right, entailed by a frame;
splitting and joining structures; and `pull`, turned back into a relational condition. -/
partial def solve (fuel : Nat) (g : MVarId) : TacticM (List MVarId) := g.withContext do
  if fuel == 0 then return [g]
  if ← g.isAssigned then return []
  let t ← instantiateMVars (← g.getType)
  unless t.isAppOfArity ``LE.le 4 do return [g]
  let X := t.getArg! 2
  let Q := t.getArg! 3
  let again (gs : List MVarId) : TacticM (List MVarId) :=
    gs.foldlM (fun acc g => return acc ++ (← solve (fuel - 1) g)) []
  -- `emp` beside anything is nothing.
  let isEmp (e : Expr) : Bool := e.isAppOf ``SepAlg.emp
  let qa ← sepAtoms Q
  let xa ← sepAtoms X
  if (qa.size > 1 && qa.any isEmp) || (xa.size > 1 && xa.any isEmp) then
    if let [g'] ← runTac g (← `(tactic| try simp only [SepAlg.sep_emp, SepAlg.emp_sep])) then
      if (← instantiateMVars (← g'.getType)) != t then return ← solve (fuel - 1) g'
  -- Done.
  if Q.isAppOf ``Top.top then
    return ← runTac g (← `(tactic| exact le_top))
  if ← withReducible (isDefEq X Q) then
    return ← runTac g (← `(tactic| exact le_rfl))
  -- A match on a known constructor (a case analysis on a value read, say, once the value is
  -- found), or a structure's field: reduced.
  let field : Bool ← match Q.getAppFn.constName? with
    | some c => pure ((← getProjectionFnInfo? c).any (!·.fromClass))
    | none => pure false
  let elim : Bool ← match Q.getAppFn.constName? with
    | some c => pure (isCasesOnRecursor (← getEnv) c || isRecCore (← getEnv) c)
    | none => pure false
  if (← isMatcherApp Q) || field || elim then
    if let [g'] ← runTac g (← `(tactic| try dsimp only)) then
      if (← instantiateMVars (← g'.getType)) != t then return ← solve (fuel - 1) g'
  -- A case analysis on a variable, on either side (a result matched on, say): split on it, and
  -- reduce each case.
  let discrOf (e : Expr) : TacticM (Option Expr) := do
    if let some app ← matchMatcherApp? e then return app.discrs.find? (·.isFVar)
    return (← recMajor? e).filter (·.isFVar)
  let mut x? : Option Expr := none
  for e in (#[Q, X].append qa).append xa do
    if x?.isNone then x? ← discrOf e
  if let some x := x? then
    let saved ← saveState
    try
      let mut out := []
      for sg in ← g.cases x.fvarId! do
        for g' in ← runTac sg.mvarId (← `(tactic| try dsimp only)) do
          out := out ++ (← solve (fuel - 1) g')
      return out
    catch _ => saved.restore
  -- A conditional on the right: decided if its condition is known, each case otherwise.
  if Q.isAppOf ``ite || Q.isAppOf ``dite then
    let saved ← saveState
    if let [g'] ← runTac g (← `(tactic| try simp (config := { decide := true }) only
        [↓reduceIte, ↓reduceDIte])) then
      if (← instantiateMVars (← g'.getType)) != t then return ← solve (fuel - 1) g'
    saved.restore
    return ← again (← runTac g (← `(tactic| split)))
  -- A wand on the right: by the adjunction.
  if Q.isAppOf ``SepAlg.bres then
    return ← again (← runTac g (← `(tactic| residuate)))
  -- A stable wand on the right: what is on the left is a frame, and beside the wand's premise
  -- entails its conclusion.
  if Q.isAppOf ``SepRG.stableWand then
    let gs ← runTac g (← `(tactic| refine SepRG.le_stableWand ?_ fun _ => ?_))
    let [hF, h] := gs | return gs
    let hs ← runTac h (← `(tactic| beta_reduce))
    return (← closeFrame hF) ++ (← again hs)
  -- A universal on the right.
  if Q.isAppOf ``iInf then
    return ← again (← runTac g (← `(tactic| refine le_iInf fun _ => ?_)))
  -- `pull` on the right: by the adjunction with `embed`, a relational condition.
  if Q.isAppOf ``PointedResource.pull then
    let gs ← runTac g (← `(tactic| refine (PointedResource.embed_gc _ _).mp ?_))
    let gs ← gs.foldlM (fun acc g => do
      return acc ++ (← runTac g (← `(tactic| intro $(mkIdent `s):ident $(mkIdent `hs):ident)))) []
    let gs ← gs.foldlM (fun acc g => do
      return acc ++ (← runTac g (← `(tactic| try simp only [Set.mem_ofPred_eq])))) []
    return ← gs.foldlM (fun acc g => do
      let saved ← saveState
      try
        let gs ← runTac g (← `(tactic| rg_vcgen))
        -- The environment within a callee's rely, from where the specification put it.
        return acc ++ (← gs.foldlM (fun acc g => do
          return acc ++ (← runTac g (← `(tactic| try (sl_rely; done))))) [])
      catch _ =>
        saved.restore
        return acc ++ [g]) []
  -- An assertion on the left defined, reducibly, as an existential or a pure fact: unfolded,
  -- so that its variable is introduced before the right's witnesses are chosen.
  for a in xa do
    if a.isAppOf ``SepAlg.pureA || a.isAppOf ``iSup then continue
    let some c := a.getAppFn.constName? | continue
    let a' ← whnfR a
    unless a'.isAppOf ``iSup || a'.isAppOf ``SepAlg.pureA do continue
    let saved ← saveState
    if let [g'] ← (try runTac g (← `(tactic| dsimp only [$(mkIdent c):ident]))
        catch _ => pure []) then
      if (← instantiateMVars (← g'.getType)) != t then return ← solve (fuel - 1) g'
    saved.restore
  -- A pure fact on the left: a hypothesis.
  if let some (_, Y, e) ← focusBy X (fun a => return a.isAppOf ``SepAlg.pureA) then
    let gs ← runTac g (← `(tactic| refine SepRG.le_of_pure_left (Y := $(← Term.exprToSyntax Y))
      $(← Term.exprToSyntax e) fun hφ => ?_))
    let gs ← gs.foldlM (fun acc g => return acc ++ (← runTac g (← `(tactic| try subst hφ)))) []
    return ← again gs
  -- An existential on the left: a variable.
  if let some (_, Y, e) ← focusBy X (fun a => return a.isAppOf ``iSup) then
    let gs ← runTac g (← `(tactic| refine SepRG.le_of_iSup_left (Y := $(← Term.exprToSyntax Y))
      $(← Term.exprToSyntax e) fun _ => ?_))
    return ← again gs
  -- A pure fact on the right: shown once what it mentions is known.
  if let some (_, G, e) ← focusBy Q (fun a => return a.isAppOf ``SepAlg.pureA) then
    let _ := G
    let gs ← runTac g (← `(tactic| refine SepRG.le_pure_sep $(← Term.exprToSyntax e) ?_ ?_))
    if let [hφ, h] := gs then
      let rest ← solve (fuel - 1) h
      return (← closeFacts [hφ]) ++ rest
    return gs
  -- An existential on the right: a witness, found by matching.
  if let some (_, G, e) ← focusBy Q (fun a => return a.isAppOf ``iSup) then
    let gs ← runTac g (← `(tactic| refine SepRG.le_iSup_right (G := $(← Term.exprToSyntax G))
      $(← Term.exprToSyntax e) ?_ ?_))
    let (props, data) ← gs.partitionM fun g => do isProp (← g.getType)
    -- The witness is found by matching, component by component.
    for d in data do
      d.setKind .natural
      let rec split (d : MVarId) : MetaM Unit := do
        let ty ← whnf (← instantiateMVars (← d.getType))
        if ty.isAppOfArity ``Prod 2 then
          let x ← mkFreshExprMVar ty.appFn!.appArg!
          let y ← mkFreshExprMVar ty.appArg!
          d.assign (← mkAppM ``Prod.mk #[x, y])
          split x.mvarId!
          split y.mvarId!
      split d
    return (← again props) ++ (← data.filterM fun d => not <$> d.isAssigned)
  -- A part of a structure asked for, the structure held: split it. The whole asked for, a part
  -- held beside the rest: join them.
  let ptLens? (e : Expr) : Option Expr :=
    if e.isAppOfArity ``SepAlg.pt 6 then some (e.getArg! 4) else none
  let xs₀ ← sepAtoms X
  let qs₀ ← sepAtoms Q
  let heldOn (L : Expr) : MetaM Bool := xs₀.anyM fun a => do
    let some La := ptLens? a | return false
    withTransparency .instances (isDefEq La L)
  for b in qs₀ do
    let some Lb := ptLens? b | continue
    if ← heldOn Lb then continue
    -- Split: `Lb` is a part `lensComp l m`, and `l` is held.
    if Lb.isAppOfArity ``SepAlg.lensComp 5 then
      let l := Lb.getArg! 3
      let m := Lb.getArg! 4
      for a in xs₀ do
        let some La := ptLens? a | continue
        unless ← withTransparency .instances (isDefEq La l) do continue
        let some (_, _, e) ← focusBy X (fun c => return c == a) | continue
        let gs ← runTac g (← `(tactic| refine SepRG.le_of_split $(← Term.exprToSyntax m)
          $(← Term.exprToSyntax e) ?_))
        return ← again gs
      -- Or the rest of `l` is held, outside other parts: split the rest, if the part is
      -- independent of them.
      for rr in xs₀ do
        unless rr.isAppOfArity ``SepAlg.rest 6 do continue
        unless ← withTransparency .instances (isDefEq (rr.getArg! 3) l) do continue
        let some (_, _, e) ← focusBy X (fun c => return c == rr) | continue
        let saved ← saveState
        let hle? ← try
            match ← runTac g (← `(tactic| refine SepRG.le_of_rest_split
                $(← Term.exprToSyntax m) ?_ $(← Term.exprToSyntax e) ?_)) with
            | [hind, hle] =>
              if (← runTac hind (← `(tactic| (sl_indep; done)))).isEmpty then pure (some hle)
              else pure none
            | _ => pure none
          catch _ => pure none
        match hle? with
        | some hle => return ← again [hle]
        | none => saved.restore
    -- Join: a part of `Lb` beside the rest of `Lb` is held. A rest outside several parts is
    -- joined one part at a time.
    for rr in xs₀ do
      unless rr.isAppOfArity ``SepAlg.rest 6 do continue
      unless ← withTransparency .instances (isDefEq (rr.getArg! 3) Lb) do continue
      let P := rr.getArg! 4
      let several := P.isAppOfArity ``SepAlg.LensRes.prodLens 6
      let part ← mkAppM ``SepAlg.lensComp #[rr.getArg! 3, if several then P.getArg! 3 else P]
      for p in xs₀ do
        let some Lp := ptLens? p | continue
        unless ← withTransparency .instances (isDefEq Lp part) do continue
        let some (_, F₁, e₁) ← focusBy X (fun c => return c == p) | continue
        let some (_, _, e₂) ← focusBy F₁ (fun c => return c == rr) | continue
        let gs ← if several then
            runTac g (← `(tactic| refine SepRG.le_of_rest_join $(← Term.exprToSyntax e₁)
              $(← Term.exprToSyntax e₂) ?_))
          else
            runTac g (← `(tactic| refine SepRG.le_of_join $(← Term.exprToSyntax e₁)
              $(← Term.exprToSyntax e₂) ?_))
        return ← again gs
  -- Cancel the conjuncts common to both sides, then points-to through the same setter, leaving
  -- equations of their values: the generic cancellation, with one hint.
  for tac in [← `(tactic| ac_cancel), ← `(tactic| ac_cancel [SepAlg.pt_le_of_eq])] do
    let saved ← saveState
    let gs? ← try pure (some (← runTac g tac)) catch _ => saved.restore; pure none
    if let some gs := gs? then
      let (les, facts) ← gs.partitionM fun g => do
        return (← instantiateMVars (← g.getType)).isAppOfArity ``LE.le 4
      return (← closeFacts facts) ++ (← again les)
  return [g]

/-! #### The precondition, backwards -/

/-- A hypothesis with premises before its frame, `∀ x, φ x → ∀ y R, T …`, as one with the
premises asserted in its precondition, `∀ x y R, T (embed ((⌜φ x⌝ * P) * R)) …`
(`fTripleS_pure_imp` and its kinds), one premise at a time; a hypothesis with none as it is. -/
partial def premisesAsserted (h : Expr) : MetaM (List Expr) := do
  let some h' ← assertOne h | return [h]
  premisesAsserted h'
where
  assertOne (h : Expr) : MetaM (Option Expr) := do
    let ty ← instantiateMVars (← inferType h)
    forallTelescope ty fun xs body => do
      let some rule := (if body.isAppOf ``Comp.FTripleS then some ``SepRG.fTripleS_pure_imp
          else if body.isAppOf ``Comp.FTriple then some ``SepRG.fTriple_pure_imp
          else if body.isAppOf ``Comp.RGTriple then some ``SepRG.rgTriple_pure_imp
          else if body.isAppOf ``Comp.RGPTriple then some ``SepRG.rgpTriple_pure_imp
          else none : Option Name) | return none
      -- The frame: the last binder.
      let some R := xs.back? | return none
      let tArgs := body.getAppArgs
      let pre := tArgs[tArgs.size - (if body.isAppOf ``Comp.FTripleS then 4 else 3)]!
      unless pre.isAppOf ``PointedResource.embed && pre.appArg!.isAppOfArity ``HMul.hMul 6 &&
          pre.appArg!.appArg! == R do
        return none
      -- The first premise before the frame that nothing later mentions.
      let some i ← (List.range (xs.size - 1)).findM? fun i => do
          let x := xs[i]!
          unless ← isProp (← inferType x) do return false
          let later ← (xs.extract (i + 1) xs.size).mapM fun y => inferType y
          return !later.any (·.containsFVar x.fvarId!) && !body.containsFVar x.fvarId!
        | return none
      let p := xs[i]!
      let between := xs.extract (i + 1) (xs.size - 1)
      let before := xs.extract 0 i
      let inner ← mkLambdaFVars #[p] (← mkLambdaFVars #[R] (mkAppN h xs))
      let some lem ← observing? (mkAppM rule #[inner]) | return none
      let some lem ← observing? (mkLambdaFVars (before ++ between) lem) | return none
      return some lem

/-- A specification of `m` from `c`, a lemma or a hypothesis: a family of triples over frames,
`∀ R, T ρ g (embed (P * R)) m …`, as a family over what the program does not fix and the frame
(`SLVCGen.familyOf`), and its kind of triple: total (`Comp.RGTriple`), partial
(`Comp.RGPTriple`), of a family (`Comp.FTriple`), or of a family, stepping (`Comp.FTripleS`). -/
def specFamilyOf? (c m fam : Expr) : TacticM (Option (Expr × Name)) := do
  let saved ← saveState
  let r? ← observing? do
    let (args, bis, ty) ← forallMetaTelescope (← inferType c)
    let stepping := ty.isAppOf ``Comp.FTripleS
    unless stepping || ty.isAppOf ``Comp.RGTriple || ty.isAppOf ``Comp.RGPTriple ||
        ty.isAppOf ``Comp.FTriple do
      failure
    let tArgs := ty.getAppArgs
    -- The program: before the postcondition, and the steps if any.
    let prog := tArgs[tArgs.size - (if stepping then 3 else 2)]!
    unless ← withTransparency .instances (isDefEq prog m) do failure
    -- Of the goal's family, if one of a family.
    if stepping || ty.isAppOf ``Comp.FTriple then
      let F := tArgs[tArgs.size - (if stepping then 8 else 6)]!
      unless ← isDefEq F fam do failure
    -- The frame: beside the precondition.
    let pre ← instantiateMVars tArgs[tArgs.size - (if stepping then 4 else 3)]!
    unless pre.isAppOf ``PointedResource.embed && pre.appArg!.isAppOfArity ``HMul.hMul 6 do
      failure
    let frame := pre.appArg!.appArg!
    unless frame.isMVar && args.contains frame do failure
    for a in args, bi in bis do
      if bi.isInstImplicit && !(← a.mvarId!.isAssigned) then
        if let some inst ← synthInstance? (← instantiateMVars (← inferType a)) then
          a.mvarId!.assign inst
    let ms ← args.filterM fun a => return a != frame && !(← a.mvarId!.isAssigned)
    return (← familyOf c args ms frame, ty.getAppFn.constName!)
  if r?.isNone then saved.restore
  return r?

/-- The separation-logic specification of a program: from a hypothesis first, so that a program
known only by its specification (a code fetched from the state, say) is taken by it, and then
from the registered lemmas (`@[rg_spec]`), the latest first, so a user's specification of a
program comes before the library's, as a protocol on a write before the write's small axiom.
A hypothesis whose premises come before its frame, `∀ x, φ x → ∀ R, …`, is used with the premises
asserted in its precondition (`SepRG.fTriple_of_imp` and its kinds). -/
def specFamily? (m fam : Expr) : TacticM (Option (Expr × Name)) := do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    for h in ← premisesAsserted d.toExpr do
      if let some r ← specFamilyOf? h m fam then return some r
  for thm in (← labelled `rg_spec).reverse do
    if let some r ← specFamilyOf? (← mkConstWithFreshMVarLevels thm) m fam then return some r
  return none

/-- Goals left under a binder since abstracted: each now stands for a new one over the binder,
which is the goal. -/
def reopen (gs : List MVarId) : MetaM (List MVarId) :=
  gs.foldlM (fun acc g => do
    unless ← g.isAssigned do return acc ++ [g]
    let tag ← g.getTag
    let ms ← (← getMVars (← instantiateMVars (mkMVar g))).toList.filterM
      fun m => return !(← m.isAssigned)
    for m in ms do m.setTag tag
    return acc ++ ms) []

/-- A registered specification as a stepping one of the goal's family: a total one is one of
any, and one not said to step steps nowhere. -/
def famArg : Expr × Name → TacticM Term
  | (fam, kind) => do
    let fam ← Term.exprToSyntax fam
    if kind == ``Comp.RGTriple then `(fun i R => SepRG.fTripleS_of_rgTriple ($fam i R))
    else if kind == ``Comp.RGPTriple then `(fun i R => SepRG.fTripleS_of_rgpTriple ($fam i R))
    else if kind == ``Comp.FTriple then `(fun i R => SepRG.fTripleS_of_fTriple ($fam i R))
    else pure fam

mutual

/-- Prove a triple from its given precondition. -/
partial def prove (invs : IO.Ref (List Term)) (fuel : Nat) (g : MVarId) :
    TacticM (List MVarId) := g.withContext do
  if ← g.isAssigned then return []
  let g ← toFlagged g
  g.withContext do
  let t := (← instantiateMVars (← g.getType)).consumeMData
  let some pt := parts? t | return [g]
  unless pt.pre.isAppOf ``PointedResource.embed do return [g]
  let gs ← applyRule g ``SepRG.fTripleS_of_le
  let (triples, others) ← splitTriples gs
  let les ← others.filterM fun g => return (← instantiateMVars (← g.getType)).isAppOfArity ``LE.le 4
  let flags ← others.filterM fun g => return (← flagCond? (← g.getType)).isSome
  let mut out := #[]
  for h in triples do out := out ++ (← wpGoal invs fuel h)
  for le in les do
    for le' in ← runTac le (← `(tactic| try dsimp only)) do
      out := out ++ (← solve 200 le')
  for h in flags do out := out ++ (← closeFlagCond h)
  return out.toList

/-- Compute the precondition of a triple whose precondition is not yet known. -/
partial def wpGoal (invs : IO.Ref (List Term)) (fuel : Nat) (g : MVarId) :
    TacticM (List MVarId) := g.withContext do
  if ← g.isAssigned then return []
  if fuel == 0 then throwError "rg_vcgen: too many steps"
  let t ← instantiateMVars (← g.getType)
  let some pt := parts? t | return [g]
  let m := pt.prog.headBeta
  -- Whether a step is taken before, for the rules applied by elaboration.
  let fl ← Term.exprToSyntax pt.flag
  -- The goals a rule leaves: triples, computed in turn, and side conditions.
  let sub (gs : List MVarId) : TacticM (List MVarId) := do
    let (triples, others) ← splitTriples gs
    let mut out := #[]
    for h in triples.reverse do out := out ++ (← wpGoal invs (fuel - 1) h)
    for o in others do
      if ← o.isAssigned then continue
      if (← flagCond? (← o.getType)).isSome then
        out := out ++ (← closeFlagCond o)
      else if ← isProp (← o.getType) then
        -- A written cell the environment fixes.
        for o' in ← runTac o (← `(tactic| try (sl_fixes; done))) do
          for o'' in ← runTac o' (← `(tactic| intros)) do out := out ++ (← closeSide o'')
      else out := out.push o
    return out.toList
  -- Returning.
  if m.isAppOfArity ``Pure.pure 4 then
    return ← sub (← applyRule g ``SepRG.wp_pure)
  -- Conditionals.
  if m.isAppOf ``ite then
    return ← sub (← applyRule g ``SepRG.wp_ite)
  if m.isAppOf ``dite then
    let gs ← applyRule g ``SepRG.wp_dite
    let (triples, others) ← gs.partitionM fun g => do
      return (← instantiateMVars (← g.getType)).isForall
    let mut out := #[]
    for h in triples do
      let hs ← runTac h (← `(tactic| intro $(mkIdent `hc):ident))
      for h' in hs do out := out ++ (← wpGoal invs (fuel - 1) h')
    return out.toList ++ others
  -- A `match` on a variable, a value read say: the precondition is the same case analysis
  -- (`RGVCGen.casesPre`); split on the variable and continue in each case.
  let discr? : Option Expr ← do
    if let some app ← matchMatcherApp? m then pure (app.discrs.find? (·.isFVar))
    else pure ((← recMajor? m).filter (·.isFVar))
  if let some x := discr? then
    let W := pt.pre.appArg!
    if W.getAppFn.isMVar then
      let saved ← saveState
      let ok ← (do
        let some pre ← RGVCGen.casesPre x (← inferType W) | return false
        unless ← isDefEq W pre do return false
        -- The flag likewise, where it is still to be found.
        let s ← instantiateMVars pt.flag
        if s.getAppFn.isMVar then
          let some sPre ← RGVCGen.casesPre x (mkConst ``Bool) | return false
          return ← isDefEq s sPre
        return true : TacticM Bool)
      if ok then
        let mut out := #[]
        for sg in ← g.cases x.fvarId! do
          for g' in ← RGVCGen.reduceCases sg.mvarId do
            out := out ++ (← wpGoal invs (fuel - 1) g')
        return out.toList
      saved.restore
  if m.isAppOfArity ``Bind.bind 6 then
    -- `load` is a read, by its definition.
    let m₁ ← whnfR (m.getArg! 4)
    -- A read of a cell, and the rest at each value it may hold.
    if m₁.isAppOf ``Comp.read then
      if let some l := readLens? m₁.appArg! then
        let k := m.getArg! 5
        let aTy := (← whnfR (← inferType l)).appArg!
        let assnTy ← inferType pt.pre.appArg!
        let embedFn := pt.pre.appFn!
        -- The rest's flag is its own, so that a case analysis on the value can reach it.
        let (h, s', rest) ← withLocalDeclD `v aTy fun v => do
          let Wv ← mkFreshExprMVar assnTy
          let sv ← mkFreshExprMVar (mkConst ``Bool)
          let hv ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``Comp.FTripleS
            #[pt.fam, sv, pt.rely, pt.guar, mkApp embedFn Wv, (mkApp k v).headBeta, pt.steps,
              pt.post])
          let rest ← wpGoal invs (fuel - 1) hv.mvarId!
          -- A flag the rest left free is the read's.
          if let .mvar m ← instantiateMVars sv then
            unless ← m.isAssigned do m.assign pt.flag
          return (← mkLambdaFVars #[v] (← instantiateMVars hv),
            ← mkLambdaFVars #[v] (← instantiateMVars sv), rest)
        let rest ← reopen rest
        let gs ← runTac g (← `(tactic| refine SepRG.wp_read_flag (l := $(← Term.exprToSyntax l))
          (s := $(← Term.exprToSyntax pt.flag)) (s' := $(← Term.exprToSyntax s'))
          $(← Term.exprToSyntax h) ?_))
        let mut out := rest
        for o in gs do out := out ++ (← closeFlagCond o)
        return out
    -- Reassociate.
    if m₁.isAppOfArity ``Bind.bind 6 || m₁.isAppOfArity ``Pure.pure 4 then
      if let [g'] ← runTac g (← `(tactic| simp only [bind_assoc, pure_bind])) then
        return ← wpGoal invs (fuel - 1) g'
    -- The rest first, at a result, then the first part at the rest's precondition, asked for
    -- the step the rest owes.
    let k := m.getArg! 5
    let β ← inferType (m.getArg! 4)
    let βw ← whnfR β
    unless βw.isApp do return [g]
    let βr := βw.appArg!
    let aTy ← inferType pt.pre.appArg!
    let embedFn := pt.pre.appFn!
    -- The rest's flag at each result, so that a case analysis on the result can reach it.
    let (W', h₂, S₁, rest) ← withLocalDeclD `res βr fun res => do
      let Wr ← mkFreshExprMVar aTy
      let sr ← mkFreshExprMVar (mkConst ``Bool)
      let h ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``Comp.FTripleS
        #[pt.fam, sr, pt.rely, pt.guar, mkApp embedFn Wr, (mkApp k res).headBeta, pt.steps,
          pt.post])
      let rest ← wpGoal invs (fuel - 1) h.mvarId!
      -- A flag the rest left free asks no step of what comes before.
      let pending ← rest.mapM fun g => do instantiateMVars (← g.getType)
      for m in ← getMVars (← instantiateMVars sr) do
        if ← m.isAssigned then continue
        if pending.any fun e => (e.findMVar? (· == m)).isSome then continue
        let none' ← forallTelescope (← instantiateMVars (← m.getType)) fun xs b => do
          unless b.isConstOf ``Bool do return none
          return some (← mkLambdaFVars xs (mkConst ``Bool.false))
        if let some v := none' then m.assign v
      return (← mkLambdaFVars #[res] (← instantiateMVars Wr),
        ← mkLambdaFVars #[res] (← instantiateMVars h),
        ← mkLambdaFVars #[res] (← instantiateMVars sr), rest)
    let rest ← reopen rest
    -- The rule needs a result to exist: a specification with no possible result rules out
    -- running forever.
    let γ := (← whnfR (← inferType pt.post)).bindingDomain!
    for ty in [βr, γ] do
      if (← synthInstance? (← mkAppM ``Nonempty #[ty])).isNone then
        throwError "rg_vcgen: the result type `{ty}` needs a `Nonempty` instance (add \
          `deriving Nonempty`), for the rule for bind at{indentExpr m}"
    let q₁ ← withLocalDeclD `b βr fun b => do
      mkLambdaFVars #[b] (mkApp embedFn (mkApp W' b).headBeta)
    let h₁ ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``Comp.FTripleS
      #[pt.fam, pt.flag, pt.rely, pt.guar, pt.pre, m.getArg! 4, S₁, q₁])
    g.assign (← mkAppM ``SepRG.wp_bind #[h₂, h₁])
    return rest ++ (← wpGoal invs (fuel - 1) h₁.mvarId!)
  -- A read on its own: followed by returning.
  if m.isAppOf ``Comp.read then
    return ← sub (← applyRule g ``Comp.FTripleS.of_bind_pure)
  -- A loop, by its invariant.
  if m.isAppOfArity ``ForIn.forIn 8 then
    let some inv ← invs.modifyGet fun l => (l.head?, l.drop 1) |
      throwError "rg_vcgen: a loop needs an invariant, given as `rg_vcgen [I]`{indentExpr m}"
    let ρ := m.getArg! 1
    let b := m.getArg! 6
    let aTy ← inferType pt.pre.appArg!
    let γ ← inferType b
    if ρ.isAppOf ``List then
      let ty ← mkArrow ρ (← mkArrow γ aTy)
      let I ← instantiateMVars (← Term.elabTermEnsuringType inv ty)
      Term.synthesizeSyntheticMVarsNoPostponing
      let gs ← runTac g (← `(tactic|
        refine SepRG.wp_forIn (s := $fl) $(← Term.exprToSyntax I) ?_ ?_))
      let [body, hs] := gs | throwError "rg_vcgen: unexpected goals at a loop"
      let mut out := #[]
      let ids := #[mkIdent `done, mkIdent `x, mkIdent `rest, mkIdent `acc, mkIdent `hsplit]
      for b' in ← runTac body (← `(tactic| intro $ids*)) do
        for b'' in ← runTac b' (← `(tactic| beta_reduce)) do
          out := out ++ (← prove invs (fuel - 1) b'')
      return out.toList ++ (← closeFlagCond hs)
    if ρ.isConstOf ``Lean.Loop then
      let σ := aTy.appArg!.appArg!
      -- The annotation, if it elaborates as one of type `ty`.
      let annot? (ty : Name) : TacticM (Option Expr) := do
        let saved ← saveState
        try
          let W ← Term.withoutErrToSorry <|
            Term.elabTermEnsuringType inv (← mkAppM ty #[γ, σ])
          Term.synthesizeSyntheticMVarsNoPostponing
          pure (some (← instantiateMVars W))
        catch _ => saved.restore; pure none
      let body (b : MVarId) (ids : Array Ident) : TacticM (List MVarId) := do
        let mut out := #[]
        for b' in ← runTac b (← `(tactic| intro $ids*)) do
          for b'' in ← runTac b' (← `(tactic| try dsimp only)) do
            out := out ++ (← prove invs (fuel - 1) b'')
        return out.toList
      -- A variant on the accumulator.
      if let some W ← annot? ``SepRG.WhileInv then
        let gs ← runTac g (← `(tactic|
          refine SepRG.wp_while (s := $fl) $(← Term.exprToSyntax W) ?_ ?_ ?_))
        let [hdec, b', hs] := gs | throwError "rg_vcgen: unexpected goals at a loop"
        let decs ← runTac hdec (← `(tactic| try ((try dsimp only); rg_variant; done)))
        return decs.append ((← body b' #[mkIdent `acc]).append (← closeFlagCond hs))
      -- No variant, for partial correctness: each iteration that continues steps. An
      -- annotation of a bound may elaborate as one too, so a failure here falls through.
      let saved ← saveState
      if let some W ← annot? ``SepRG.PWhileInv then
        let gs? ← try
            pure (some (← runTac g (← `(tactic| refine SepRG.wp_while_partial
              (s := $fl) $(← Term.exprToSyntax W) ?_ ?_))))
          catch _ => pure none
        if let some [b', hs] := gs? then
          return (← body b' #[mkIdent `acc]) ++ (← closeFlagCond hs)
      saved.restore
      -- An invariant indexed by a bound in the state.
      let W ← instantiateMVars
        (← Term.elabTermEnsuringType inv (← mkAppM ``SepRG.WhileBound #[γ, σ]))
      Term.synthesizeSyntheticMVarsNoPostponing
      let gs ← runTac g (← `(tactic|
        refine SepRG.wp_while_bound (s := $fl) $(← Term.exprToSyntax W) ?_ ?_))
      let [b', hs] := gs | throwError "rg_vcgen: unexpected goals at a loop"
      return (← body b' #[mkIdent `k, mkIdent `acc]) ++ (← closeFlagCond hs)
  -- Threads in parallel, each with a registered specification.
  if m.isAppOf ``Comp.par then
    if let some f₁ ← specFamily? (m.getArg! (m.getAppNumArgs - 2)) pt.fam then
      if let some f₂ ← specFamily? m.appArg! pt.fam then
        let saved ← saveState
        try
          let h₁ ← famArg f₁
          let h₂ ← famArg f₂
          return ← sub (← runTac g (← `(tactic|
            refine SepRG.wp_par_fam (s := $fl) (B₁ := ?_) (B₂ := ?_) $h₁ $h₂
              ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)))
        catch _ => saved.restore
  -- A call of a program with a registered specification, as a family over what the call
  -- does not fix; a total one is one of any family.
  if let some f ← specFamily? m pt.fam then
    let saved ← saveState
    try
      let h ← famArg f
      let gs ← runTac g (← `(tactic| refine SepRG.wp_call_fam (s := $fl) $h ?_ ?_ ?_))
      let [hr, hg, hs] := gs | return ← sub gs
      -- The rely and guarantee fit from every state; otherwise, from where the call is made,
      -- for a member relying on the environment keeping its frame.
      let fit ← sub [hr, hg]
      if fit.isEmpty then return ← sub [hs]
      let unguarded ← saveState
      saved.restore
      let guarded? ← (do pure (some (← runTac g (← `(tactic|
          refine SepRG.wp_call_fam_guarded (s := $fl) $(← famArg f) ?_)))))
        <|> pure none
      match guarded? with
      | some gs => return ← sub gs
      | none =>
        unguarded.restore
        return fit ++ (← sub [hs])
    catch _ => saved.restore
  -- Unfold: the models of the classes at programs, or a definition.
  let gs ← runTac g (← `(tactic| try simp only [rg_unfold, bind_assoc, pure_bind]))
  if let [g'] := gs then
    if (← instantiateMVars (← g'.getType)) != t then return ← wpGoal invs (fuel - 1) g'
  if let some c := m.getAppFn.constName? then
    unless c == ``Comp.read || c == ``Comp.pstep || c == ``Comp.atomic ||
        c == ``Comp.atomicRel || c == ``Comp.atomicRelAssert || c == ``Comp.spec ||
        c == ``Comp.idle || c == ``Comp.seqL || c == ``Comp.par || c == ``ForIn.forIn do
      let saved ← saveState
      let unfolded ← try
          match ← runTac g (← `(tactic| unfold $(mkIdent c):ident)) with
          | [g'] => pure (if (← instantiateMVars (← g'.getType)) != t then some g' else none)
          | _ => pure none
        catch _ => pure none
      if let some g' := unfolded then return ← wpGoal invs (fuel - 1) g'
      saved.restore
  -- Anything else: its exact relational condition.
  sub (← applyRule g ``SepRG.wp_any)

end

end SLWp

namespace SLWp

open Lean Meta Elab Tactic

/-- A triple whose precondition is an assertion, `embed X`. -/
def isAssertionTriple (t : Expr) : Bool :=
  let args := t.getAppArgs
  let pre? := if t.isAppOf ``Comp.FTripleS then args[args.size - 4]?
    else if t.isAppOf ``Comp.RGTriple || t.isAppOf ``Comp.RGPTriple || t.isAppOf ``Comp.FTriple
    then args[args.size - 3]? else none
  pre?.any (·.isAppOf ``PointedResource.embed)

/-- Prove a separation-logic goal backwards, with the given loop invariants: a family of triples
over frames (the member at a frame `R`), or a triple from an assertion. -/
def run (invs : List Term) (g : MVarId) : TacticM (List MVarId) := do
  let invRef ← IO.mkRef invs
  let t := (← instantiateMVars (← g.getType)).consumeMData
  let family ← forallBoundedTelescope t (some 1) fun xs body =>
    return xs.size == 1 && isAssertionTriple body.consumeMData
  let gs ← if family then
      SLVCGen.runTac g (← `(tactic| intro_frame $(mkIdent `R):ident $(mkIdent `rely):ident
        $(mkIdent `hrely):ident $(mkIdent `hR):ident))
    else pure [g]
  let mut out := []
  for g in gs do out := out ++ (← prove invRef 1000 g)
  -- Values in a branch not taken are unconstrained: any will do.
  let left ← out.filterM fun g => not <$> g.isAssigned
  for m in ← getMVars (← instantiateMVars (mkMVar g)) do
    if left.contains m || (← m.isAssigned) then continue
    unless (← m.getKind).isNatural do continue
    let ty ← instantiateMVars (← m.getType)
    if ← isProp ty then continue
    if let some inst ← synthInstance? (← mkAppM ``Inhabited #[ty]) then
      m.assign (← mkAppOptM ``Inhabited.default #[ty, inst])
  left.filterM fun g => not <$> g.isAssigned

/-- Whether a goal is one for separation logic: a family of triples over frames, or a triple,
from an assertion. -/
def isGoal (t : Expr) : MetaM Bool := do
  if isAssertionTriple t then return true
  forallBoundedTelescope t (some 1) fun xs body =>
    return xs.size == 1 && isAssertionTriple body.consumeMData

end SLWp

open Lean Meta Elab Tactic in
/-- `rg_vcgen` on a separation-logic goal: a specification, a family of triples over frames
`∀ R, Comp.RGTriple (frameRely r R) g (embed (P * R)) m fun b => embed (Q b * R)` (or with a
rely not depending on the frame, as without interference), or a triple
`Comp.RGTriple r g (embed X) m q`. The precondition is computed backwards, kept an assertion:
a call of a program with such a specification, a write among them (`lensWrite_sl`,
`setterWrite_sl`), is its precondition beside the stable wand from its postcondition, the frame;
a read through a lens is the cell beside the wand; and where no rule applies, the exact
relational precondition, which the entailment turns back by the adjunction of `embed` and
`pull`. What is left is one entailment from the given precondition, closed by cancellation and
the wand adjunction: what it does not close is left, as are equations of values, pure facts, and
relational conditions. Partial ones, `Comp.RGPTriple`, the same; a `while` loop then needs no
variant (`SepRG.PWhileInv`), and an iteration that continues without a step is left as
`progress`. Specifications that step, `Comp.FTripleS Fm false … S …`, are proved and used the
same way. Loops take invariants, given in order as `rg_vcgen [I, ...]`, and `rg_vcgen with tac`
closes what `tac` closes. Any other goal is `rg_vcgen`'s relational one. -/
@[tactic RGAlgebra.rgVcgen] def evalRgVcgenSL : Tactic := fun stx => do
  let g ← getMainGoal
  unless ← g.withContext (SLWp.isGoal (← instantiateMVars (← g.getType)).consumeMData) do
    throwUnsupportedSyntax
  let opt := stx[1]
  let invs : List Term :=
    if opt.getNumArgs == 3 then (opt[1].getSepArgs.map (⟨·⟩)).toList else []
  let rest := (← getGoals).drop 1
  let saved ← saveState
  let mut out ← try SLWp.run invs g
    catch e =>
      -- The relational rules take any triple; if they do not reduce it either, the error is
      -- this one, not theirs. (Thrown, it would be lost: Lean would try the relational
      -- elaborator next, and report its failure instead.)
      saved.restore
      let relational ← try
          setGoals [g]
          RGAlgebra.evalRgVcgen stx
          pure (some (← getGoals))
        catch _ => pure none
      if let some gs := relational then
        setGoals (gs ++ rest)
        return
      saved.restore
      -- As Lean does for a tactic that fails: the error, and the goal closed by `sorry`.
      logException e
      admitGoal g
      setGoals rest
      return
  -- The closing tactic, on each condition left.
  if stx[2].getNumArgs == 2 then
    let tac : TSyntax ``Lean.Parser.Tactic.tacticSeq := ⟨stx[2][1]⟩
    let mut closed := []
    for g in out do
      setGoals [g]
      evalTactic (← `(tactic| try (($tac); done)))
      closed := closed ++ (← getGoals)
    out := closed
  setGoals (out ++ rest)

end SepRG
