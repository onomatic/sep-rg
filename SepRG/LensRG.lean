import SepAlg.RelResource
import RGAlgebra.RGVCGen

/-!
# Relies and guarantees from lenses

A thread that owns the focus of a lawful lens `l` may change it, and nothing else. Owning it
under a protocol `ρ` (only decrease it, say) narrows that to moving the focus by `ρ`:

    lensMoves l ρ = {(s, t) | ∃ b, ρ (l.get s) b ∧ t = l.set s b}

These are the relational lifts `RelLens.over l ρ` of the separation logic, so they lie in the
footprint of `l` (`lensMoves_mem_footprint`): the guarantee of a thread is what its ownership
allows. A preorder for a protocol gives a reflexive and transitive guarantee, from the lens laws
alone (`instIsReflLensMoves`, `instIsTransLensMoves`), so it serves as a rely too: the rely of
one thread is the guarantee of the others.

Writing a function `f` of the focus is such a move when `f` keeps to the protocol
(`lensWrite_subset_lensMoves`). So the guarantee side conditions `rg_vcgen` leaves for a write are
closed by `rg_guar`, leaving the protocol at the level of values: `∀ v, ρ v (f v)`.

For functions, each coordinate is a lens (`funLens`), and a move of one coordinate fixes the
others (`mem_lensMoves_funLens`). What must hold before a write through a lens is the condition
at the written state (`mem_relResid_lensWrite`): with no interference, verification conditions
come out by substitution.

A thread may own several foci of a family of independent lenses (`famMoves`): those it owns move
by the protocol, the others stay. Owners may share foci. For a preorder protocol, moves of two
owners one after the other are moves of the union (`famMoves_comp_subset`): a shared focus moved
twice has moved once. This is sharing without fractions for writes, generalising the shared
reads of `SepRG.Sharing`, whose protocol is equality. Membership of each element is such a
family on sets (`memLens`), and owning `D` under "only decreases" is removing elements of `D`,
and nothing else (`mem_famMoves_memLens`).
-/

namespace SepRG

open Optics SepAlg RGAlgebra
open scoped SetRel

variable {σ a : Type} (l : LawfulLens σ a)

/-- The steps that move only the focus of `l`, by `ρ`. -/
def lensMoves (ρ : a → a → Prop) : Set (σ × σ) := {x | RelLens.over l ρ x.1 x.2}

variable {l}

theorem mem_lensMoves {ρ : a → a → Prop} {x : σ × σ} :
    x ∈ lensMoves l ρ ↔ ∃ b, ρ (l.get x.1) b ∧ x.2 = l.set x.1 b := Iff.rfl

variable (l) in
/-- Moving the focus by a protocol is in the footprint of the lens: it is what owning the focus
allows. -/
theorem lensMoves_mem_footprint (ρ : a → a → Prop) :
    (fun s t => (s, t) ∈ lensMoves l ρ) ∈ RelLens.footprint l :=
  ⟨ρ, rfl⟩

/-- Any move: the protocol of a thread owning the focus outright. -/
def anyMove {b : Type} (_ _ : b) : Prop := True

instance {b : Type} : Std.Refl (@anyMove b) := ⟨fun _ => trivial⟩

instance {b : Type} : IsTrans b anyMove := ⟨fun _ _ _ _ _ => trivial⟩

@[simp] theorem anyMove_apply {b : Type} (u v : b) : anyMove u v := trivial

instance instIsReflLensMoves {ρ : a → a → Prop} [Std.Refl ρ] : SetRel.IsRefl (lensMoves l ρ) :=
  ⟨fun s => ⟨l.get s, Std.Refl.refl _, (l.set_get s).symm⟩⟩

instance instIsTransLensMoves {ρ : a → a → Prop} [IsTrans a ρ] :
    SetRel.IsTrans (lensMoves l ρ) :=
  ⟨fun s t u ⟨b, hb, ht⟩ ⟨b', hb', hu⟩ => by
    change t = l.set s b at ht
    change u = l.set t b' at hu
    change ρ (l.get t) b' at hb'
    subst ht
    subst hu
    rw [l.get_set] at hb'
    exact ⟨b', _root_.trans hb hb', by rw [l.set_set]⟩⟩

variable (l) in
/-- Writing a function of the focus. -/
def lensWrite (f : a → a) : Set (σ × σ) := {x | x.2 = l.set x.1 (f (l.get x.1))}

theorem mem_lensWrite {f : a → a} {x : σ × σ} :
    x ∈ lensWrite l f ↔ x.2 = l.set x.1 (f (l.get x.1)) := Iff.rfl

/-- What must hold before a write through a lens: substitution. -/
theorem mem_relResid_lensWrite {f : a → a} {q : Set (σ × σ)} {x : σ × σ} :
    x ∈ relResid q (lensWrite l f) ↔ (x.1, l.set x.2 (f (l.get x.2))) ∈ q := by
  rw [mem_relResid]
  refine ⟨fun h => h _ rfl, fun h y hy => ?_⟩
  change y = _ at hy
  rw [hy]
  exact h

/-- After a write through a lens, the condition holds of the written state: substitution, the
weakest precondition of the write. -/
@[rg_vc] theorem forall_mem_lensWrite {f : a → a} {x : σ} {K : σ → Prop} :
    (∀ y, (x, y) ∈ lensWrite l f → K y) ↔ K (l.set x (f (l.get x))) :=
  ⟨fun h => h _ rfl, fun h y hy => by
    change y = _ at hy
    rw [hy]
    exact h⟩

/-- A write keeping to the protocol is a move by it. -/
theorem lensWrite_subset_lensMoves {ρ : a → a → Prop} {f : a → a} (h : ∀ v, ρ v (f v)) :
    lensWrite l f ⊆ lensMoves l ρ :=
  fun _ hx => ⟨_, h _, hx⟩

/-- A padded write keeping to the protocol is guaranteed. -/
theorem diagonal_union_lensWrite_subset {ρ : a → a → Prop} [Std.Refl ρ] {f : a → a}
    (h : ∀ v, ρ v (f v)) : Set.diagonal σ ∪ lensWrite l f ⊆ lensMoves l ρ :=
  Set.union_subset (diagonal_subset _) (lensWrite_subset_lensMoves h)

/-! ### Coordinates of functions -/

variable {ι : Type} [DecidableEq ι]

/-- The lens on one coordinate of a function. -/
def funLens (i : ι) : LawfulLens (ι → a) a where
  get s := s i
  set s v := Function.update s i v
  get_set s v := Function.update_self i v s
  set_get s := Function.update_eq_self i s
  set_set s v w := Function.update_idem v w s

/-- A move of one coordinate, by the protocol, fixes the others. -/
theorem mem_lensMoves_funLens {ρ : a → a → Prop} {i : ι} {x : (ι → a) × (ι → a)} :
    x ∈ lensMoves (funLens i) ρ ↔ ρ (x.1 i) (x.2 i) ∧ ∀ k, k ≠ i → x.2 k = x.1 k := by
  constructor
  · rintro ⟨b, hb, h⟩
    refine ⟨?_, fun k hk => ?_⟩
    · rw [h]
      change ρ (x.1 i) (Function.update x.1 i b i)
      rwa [Function.update_self]
    · rw [h]
      exact Function.update_of_ne hk b x.1
  · rintro ⟨hb, h⟩
    refine ⟨x.2 i, hb, funext fun k => ?_⟩
    by_cases hk : k = i
    · subst hk
      exact (Function.update_self k (x.2 k) x.1).symm
    · rw [h k hk]
      exact (Function.update_of_ne hk (x.2 i) x.1).symm

@[simp] theorem funLens_get (i : ι) (s : ι → a) : (funLens i).get s = s i := rfl

@[simp] theorem funLens_set (i : ι) (s : ι → a) (v : a) :
    (funLens i).set s v = Function.update s i v := rfl

theorem mem_lensWrite_funLens {f : a → a} {i : ι} {x : (ι → a) × (ι → a)} :
    x ∈ lensWrite (funLens i) f ↔ x.2 = Function.update x.1 i (f (x.1 i)) := Iff.rfl

/-! ### Owning several coordinates, shared -/

variable {ι : Type}

/-- A family of lenses whose foci are independent: setting one leaves the others. -/
class IndepFamily (l : ι → LawfulLens σ a) : Prop where
  get_set_ne : ∀ {k c : ι}, k ≠ c → ∀ s v, (l k).get ((l c).set s v) = (l k).get s

variable (l : ι → LawfulLens σ a)

/-- The steps of an owner of the foci `D` of a family of lenses, under the protocol `ρ`: those
in `D` move by `ρ`, the others stay. -/
def famMoves (D : Set ι) (ρ : a → a → Prop) : Set (σ × σ) :=
  {x | ∀ k, (k ∈ D → ρ ((l k).get x.1) ((l k).get x.2)) ∧
    (k ∉ D → (l k).get x.2 = (l k).get x.1)}

variable {l} {D D₁ D₂ : Set ι} {ρ : a → a → Prop}

instance instIsReflFamMoves [Std.Refl ρ] : SetRel.IsRefl (famMoves l D ρ) :=
  ⟨fun _ _ => ⟨fun _ => Std.Refl.refl _, fun _ => rfl⟩⟩

instance instIsTransFamMoves [IsTrans a ρ] : SetRel.IsTrans (famMoves l D ρ) :=
  ⟨fun _ _ _ h₁ h₂ k => ⟨fun hk => _root_.trans ((h₁ k).1 hk) ((h₂ k).1 hk),
    fun hk => ((h₂ k).2 hk).trans ((h₁ k).2 hk)⟩⟩

/-- Owning more foci allows more moves. -/
@[gcongr] theorem famMoves_mono [Std.Refl ρ] (h : D₁ ⊆ D₂) : famMoves l D₁ ρ ⊆ famMoves l D₂ ρ := by
  intro x hx k
  refine ⟨fun hk => ?_, fun hk => (hx k).2 fun h' => hk (h h')⟩
  by_cases hD : k ∈ D₁
  · exact (hx k).1 hD
  · rw [(hx k).2 hD]
    exact Std.Refl.refl _

/-- Doing nothing, or moving as a smaller owner, is a move. -/
theorem diagonal_union_famMoves_subset [Std.Refl ρ] (h : D₁ ⊆ D₂) :
    Set.diagonal σ ∪ famMoves l D₁ ρ ⊆ famMoves l D₂ ρ :=
  Set.union_subset (diagonal_subset _) (famMoves_mono h)

/-- Sharing without fractions: owners of overlapping foci under the same preorder protocol,
one after the other, move within the union of what they own. A focus both own moves by `ρ`
twice, which is a move by `ρ`. -/
theorem famMoves_comp_subset [Std.Refl ρ] [IsTrans a ρ] :
    famMoves l D₁ ρ ○ famMoves l D₂ ρ ⊆ famMoves l (D₁ ∪ D₂) ρ := by
  rintro ⟨s, u⟩ ⟨t, h₁, h₂⟩
  exact SetRel.trans _ (famMoves_mono Set.subset_union_left h₁)
    (famMoves_mono Set.subset_union_right h₂)

/-- Each owner's moves are moves of the union. -/
theorem famMoves_union_subset [Std.Refl ρ] :
    famMoves l D₁ ρ ∪ famMoves l D₂ ρ ⊆ famMoves l (D₁ ∪ D₂) ρ :=
  Set.union_subset (famMoves_mono Set.subset_union_left) (famMoves_mono Set.subset_union_right)

/-- Writing one owned focus, keeping to the protocol, is a move. -/
theorem lensWrite_subset_famMoves [Std.Refl ρ] [IndepFamily l] {c : ι} {f : a → a} (hc : c ∈ D)
    (hf : ∀ v, ρ v (f v)) : lensWrite (l c) f ⊆ famMoves l D ρ := by
  intro x hx k
  change x.2 = (l c).set x.1 (f ((l c).get x.1)) at hx
  by_cases hkc : k = c
  · subst hkc
    refine ⟨fun _ => ?_, fun hk => absurd hc hk⟩
    rw [hx, (l k).get_set]
    exact hf _
  · rw [hx, IndepFamily.get_set_ne hkc]
    exact ⟨fun _ => Std.Refl.refl _, fun _ => rfl⟩

/-- A padded write of one owned focus, keeping to the protocol, is guaranteed. -/
theorem diagonal_union_lensWrite_subset_famMoves [Std.Refl ρ] [IndepFamily l] {c : ι}
    {f : a → a} (hc : c ∈ D) (hf : ∀ v, ρ v (f v)) :
    Set.diagonal σ ∪ lensWrite (l c) f ⊆ famMoves l D ρ :=
  Set.union_subset (diagonal_subset _) (lensWrite_subset_famMoves hc hf)

/-! ### Membership -/

open Classical in
/-- Membership of one element, as a lens on sets. -/
noncomputable def memLens (c : ι) : LawfulLens (Set ι) Prop where
  get s := c ∈ s
  set s p := {x | if x = c then p else x ∈ s}
  get_set s p := by simp
  set_get s := by
    ext x
    by_cases h : x = c
    · subst h
      simp
    · simp [h]
  set_set s p q := by
    ext x
    by_cases h : x = c <;> simp [h]

instance : IndepFamily (memLens (ι := ι)) :=
  ⟨fun hkc s v => by simp [memLens, hkc]⟩

/-- Owning the membership of `D` under the protocol that it only decreases: removing elements
of `D`, and nothing else. -/
theorem mem_famMoves_memLens {x : Set ι × Set ι} :
    x ∈ famMoves memLens D (· ≥ ·) ↔ x.2 ⊆ x.1 ∧ x.1 \ x.2 ⊆ D := by
  constructor
  · intro h
    refine ⟨fun k hk => ?_, fun k ⟨h₁, h₂⟩ => by_contra fun hD => h₂ ?_⟩
    · by_cases hD : k ∈ D
      · exact (h k).1 hD hk
      · exact cast ((h k).2 hD) hk
    · exact cast ((h k).2 hD).symm h₁
  · rintro ⟨h₁, h₂⟩ k
    refine ⟨fun _ hk => h₁ hk, fun hD => propext ⟨fun hk => h₁ hk, fun hk => ?_⟩⟩
    by_contra hk'
    exact hD (h₂ ⟨hk, hk'⟩)

open Classical in
/-- Removing one element. -/
theorem mem_lensWrite_memLens_false {c : ι} {x : Set ι × Set ι} :
    x ∈ lensWrite (memLens c) (fun _ => False) ↔ x.2 = x.1 \ {c} := by
  change x.2 = {y | if y = c then False else y ∈ x.1} ↔ _
  rw [show {y | if y = c then False else y ∈ x.1} = x.1 \ {c} by
    ext y
    by_cases h : y = c <;> simp [h]]

/-- Removing one element, as the written state. -/
theorem memLens_set_false {c : ι} (s : Set ι) : (memLens c).set s False = s \ {c} :=
  (mem_lensWrite_memLens_false (x := (s, (memLens c).set s False))).mp rfl

/-! ### Loads and stores

A program reads and writes the state through lenses. A load is a read, a test of the state; a
store is one program step, the environment free to act around it (`Comp.pstep`). They are
abbreviations, so `rg_vcgen` sees the read and the write: a store's specification is the small
axiom of its cell (`SepRG.lensWrite_sl`). -/

section LoadStore

variable {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set σ)] [SyncSteps C σ]

/-- Load what a lens focuses on. -/
noncomputable abbrev load (x : LawfulLens σ a) : Comp C a := Comp.read x.get

/-- Store `v` into a lens's focus. -/
noncomputable abbrev store (x : LawfulLens σ a) (v : a) : Comp C Unit :=
  Comp.pstep (lensWrite x fun _ => v)

/-- Store into a lens's focus a function of what it held. -/
noncomputable abbrev storeWith (x : LawfulLens σ a) (f : a → a) : Comp C Unit :=
  Comp.pstep (lensWrite x f)

end LoadStore

end SepRG

/-- Close a guarantee side condition for a padded write through a lens, or an inclusion between
owners, leaving the protocol on values, `∀ v, ρ v (f v)`, to `simp`. `rg_vcgen` tries it on its
side conditions (`rg_side`). -/
macro "rg_guar" : tactic => `(tactic| first
  | exact RGAlgebra.diagonal_subset _
  | exact RGAlgebra.diagonal_union_subset_self _
  | exact SepRG.famMoves_union_subset
  | (apply SepRG.diagonal_union_lensWrite_subset; intro; simp)
  | (refine (SepRG.diagonal_union_lensWrite_subset ?_).trans Set.subset_union_left; intro; simp)
  | (refine (SepRG.diagonal_union_lensWrite_subset ?_).trans Set.subset_union_right; intro; simp)
  | (apply SepRG.diagonal_union_lensWrite_subset_famMoves <;> (try intro) <;> simp)
  | (apply SepRG.famMoves_mono; intro _ _; simp_all)
  | (apply SepRG.diagonal_union_famMoves_subset; intro _ _; simp_all))

macro_rules
  | `(tactic| rg_side) => `(tactic| rg_guar)
