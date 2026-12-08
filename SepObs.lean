import Obs.IndexedObs
import SepAlg.PartialMonoid

/-!
# Separating conjunction from a span of states

`⊛` is parallel composition over a span in the state slot instead of the agent slot, for
observations indexed by states and labels (`Obs.IndexedObs`). A pair of threads sees compatible
parts `σ₁ ## σ₂` of each state, and the merged view sees the combined state `σ₁ · σ₂`.
Observations of pairs are those whose states are compatible pairs (`Pair S`), and the span maps
their states to each part and to the combination (`sepSpan`):

  `c ⊛ d = ∃_· (p₁* c ⋒ p₂* d)`.

The labels of steps are left alone, so both parts take each step together. The relabellings map
states (`IndexedObs.restate`), and each hypothesis of `Obs.Par` comes from the separation
algebra:

* units make every map from pairs and triples onto its target surjective, which gives the
  lifting conditions and `g*` commuting with `⋒`;
* commutativity of the separation algebra gives the swap, and is needed only for that;
* associativity of compatibility (`d_assoc`) makes both bracketings pullbacks of states, and
  associativity of composition makes them agree.

## Main results

* `Cmd.sep_comm`, `Cmd.sep_assoc` : `⊛` is commutative and associative.
* `Cmd.sep_conj` : `(c ⊛ d) ⋒ e = ∃_· (p₁* c ⋒ p₂* d ⋒ ·* e)`.
-/

namespace Obs

open Set partial_semigroup IndexedObs

/-! ### Pairs and triples of states -/

section States

variable (S : Type) [partial_semigroup S]

/-- Compatible pairs of states: two parts that combine into one state. -/
abbrev Pair : Type := {p : S × S // D p.1 p.2}

/-- Triples of states that combine, bracketed `(12)3`. -/
abbrev Triple : Type := {t : S × S × S // D t.1 t.2.1 ∧ D (mul t.1 t.2.1) t.2.2}

variable {S}

namespace Pair

/-- The first part. -/
def fst (p : Pair S) : S := p.1.1

/-- The second part. -/
def snd (p : Pair S) : S := p.1.2

/-- The combined state. -/
def merge (p : Pair S) : S := mul p.1.1 p.1.2

/-- Swap the parts. -/
def swap [commutative_partial_semigroup S] (p : Pair S) : Pair S :=
  ⟨(p.1.2, p.1.1), commutative_partial_semigroup.D_commutative.mp p.2⟩

theorem swap_swap [commutative_partial_semigroup S] (p : Pair S) : swap (swap p) = p := rfl

theorem merge_swap [commutative_partial_semigroup S] (p : Pair S) : merge (swap p) = merge p :=
  (commutative_partial_semigroup.mul_commutative p.2).symm

variable [partial_monoid S]

theorem fst_surjective : Function.Surjective (fst (S := S)) := fun x =>
  let ⟨_, _, he⟩ := partial_monoid.unit_existR (x := x)
  ⟨⟨(x, _), he⟩, rfl⟩

theorem snd_surjective : Function.Surjective (snd (S := S)) := fun x =>
  let ⟨_, _, he⟩ := partial_monoid.unit_existL (x := x)
  ⟨⟨(_, x), he⟩, rfl⟩

theorem merge_surjective : Function.Surjective (merge (S := S)) := fun x =>
  let ⟨_, hE, he⟩ := partial_monoid.unit_existR (x := x)
  ⟨⟨(x, _), he⟩, partial_monoid.unit_addR hE he⟩

end Pair

namespace Triple

theorem tail_D (t : Triple S) : D t.1.2.1 t.1.2.2 ∧ D t.1.1 (mul t.1.2.1 t.1.2.2) :=
  d_assoc.mpr t.2

/-- The first two parts. -/
def init (t : Triple S) : Pair S := ⟨(t.1.1, t.1.2.1), t.2.1⟩

/-- The first two parts combined, and the third. -/
def initRest (t : Triple S) : Pair S := ⟨(mul t.1.1 t.1.2.1, t.1.2.2), t.2.2⟩

/-- The last two parts. -/
def tail (t : Triple S) : Pair S := ⟨(t.1.2.1, t.1.2.2), (tail_D t).1⟩

/-- The first part, and the last two combined. -/
def headTail (t : Triple S) : Pair S := ⟨(t.1.1, mul t.1.2.1 t.1.2.2), (tail_D t).2⟩

theorem left_pullback (a z : Pair S) (h : a.merge = z.fst) :
    ∃ q, init q = a ∧ initRest q = z := by
  obtain ⟨⟨x, y⟩, hxy⟩ := a
  obtain ⟨⟨τ, w⟩, hτw⟩ := z
  change mul x y = τ at h
  subst h
  exact ⟨⟨(x, y, w), hxy, hτw⟩, rfl, rfl⟩

theorem right_pullback (a z : Pair S) (h : a.merge = z.snd) :
    ∃ q, tail q = a ∧ headTail q = z := by
  obtain ⟨⟨y, w⟩, hyw⟩ := a
  obtain ⟨⟨x, τ⟩, hxτ⟩ := z
  change mul y w = τ at h
  subst h
  exact ⟨⟨(x, y, w), d_assoc.mp ⟨hyw, hxτ⟩⟩, rfl, rfl⟩

theorem merge_initRest (t : Triple S) : (initRest t).merge = (headTail t).merge :=
  (partial_semigroup.mul_assoc t.2.1 (tail_D t).2).symm

variable [partial_monoid S]

theorem init_surjective : Function.Surjective (init (S := S)) := by
  rintro ⟨⟨x, y⟩, hxy⟩
  obtain ⟨_, _, he⟩ := partial_monoid.unit_existR (x := mul x y)
  exact ⟨⟨(x, y, _), hxy, he⟩, rfl⟩

theorem initRest_surjective : Function.Surjective (initRest (S := S)) := by
  rintro ⟨⟨τ, w⟩, hτw⟩
  obtain ⟨_, hE, he⟩ := partial_monoid.unit_existR (x := τ)
  have hu := partial_monoid.unit_addR hE he
  exact ⟨⟨(τ, _, w), he, by rw [hu]; exact hτw⟩, Subtype.ext (Prod.ext hu rfl)⟩

theorem tail_surjective : Function.Surjective (tail (S := S)) := by
  rintro ⟨⟨y, w⟩, hyw⟩
  obtain ⟨_, hE, he⟩ := partial_monoid.unit_existL (x := y)
  have hu := partial_monoid.unit_addL hE he
  exact ⟨⟨(_, y, w), he, by rw [hu]; exact hyw⟩, rfl⟩

theorem headTail_surjective : Function.Surjective (headTail (S := S)) := by
  rintro ⟨⟨x, w⟩, hxw⟩
  obtain ⟨_, hE, he⟩ := partial_monoid.unit_existR (x := w)
  have hu := partial_monoid.unit_addR hE he
  exact ⟨⟨(x, w, _), d_assoc.mp ⟨he, by rw [hu]; exact hxw⟩⟩, Subtype.ext (Prod.ext rfl hu)⟩

end Triple

end States

/-! ### The span -/

variable (P : Type → Type → Type*) [∀ S L, SeqObs S (P S L)] [IndexedObs P] (L S : Type)
  [partial_semigroup S] [partial_monoid S]

/-- The span for separating conjunction: each part, and the combination. -/
def sepSpan : Span (Flagged.fails (P S L)) (Flagged.fails (P (Pair S) L)) :=
  ⟨restate _ Pair.fst_surjective L, restate _ Pair.snd_surjective L,
    restate _ Pair.merge_surjective L⟩

/-- Three parts, bracketed `(12)3`. -/
def sepLeftAssoc : (sepSpan P L S).LeftAssoc (Flagged.fails (P (Triple S) L)) where
  inner := restate _ Triple.init_surjective L
  outer := restate _ Triple.initRest_surjective L
  square := restate_restate (hf := Pair.merge_surjective) (hf' := Pair.fst_surjective) fun _ => rfl
  bc := beckChevalley_restate (hf := Pair.merge_surjective) (hg := Pair.fst_surjective)
    Triple.left_pullback
  lifts := lifts_restate _
  resp := resp_restate _
  wlift := wlift_restate _

/-- Three parts, bracketed `1(23)`. -/
def sepRightAssoc : (sepSpan P L S).RightAssoc (Flagged.fails (P (Triple S) L)) where
  inner := restate _ Triple.tail_surjective L
  outer := restate _ Triple.headTail_surjective L
  square := restate_restate (hf := Pair.merge_surjective) (hf' := Pair.snd_surjective) fun _ => rfl
  bc := beckChevalley_restate (hf := Pair.merge_surjective) (hg := Pair.snd_surjective)
    Triple.right_pullback
  lifts := lifts_restate _
  resp := resp_restate _
  wlift := wlift_restate _

namespace Cmd

variable {P L S}

/-- Separating conjunction of commands: `c ⊛ d = ∃_· (p₁* c ⋒ p₂* d)`. -/
abbrev sep (c d : Cmd (Flagged.fails (P S L))) : Cmd (Flagged.fails (P S L)) :=
  par (sepSpan P L S) c d

/-- `⊛` is commutative, for a commutative separation algebra. -/
theorem sep_comm [commutative_partial_semigroup S] (c d : Cmd (Flagged.fails (P S L))) :
    sep c d = sep d c :=
  Cmd.par_comm (sepSpan P L S)
    (σ := restate Pair.swap (Function.Involutive.surjective Pair.swap_swap) L)
    (restate_involutive Pair.swap_swap) (resp_restate _)
    (restate_restate_of (hf := Pair.fst_surjective) (hk := Pair.snd_surjective) fun _ => rfl)
    (restate_restate_of (hf := Pair.merge_surjective) (hk := Pair.merge_surjective)
      Pair.merge_swap) c d

/-- `⊛` is associative. -/
theorem sep_assoc (c d e : Cmd (Flagged.fails (P S L))) : sep (sep c d) e = sep c (sep d e) :=
  Cmd.par_assoc (sepSpan P L S) (sepLeftAssoc P L S) (sepRightAssoc P L S)
    (restate_restate (hf := Pair.merge_surjective) (hg := Triple.initRest_surjective)
      (hf' := Pair.merge_surjective) (hg' := Triple.headTail_surjective) Triple.merge_initRest)
    (restate_restate (hf := Pair.fst_surjective) (hg := Triple.init_surjective)
      (hf' := Pair.fst_surjective) (hg' := Triple.headTail_surjective) fun _ => rfl)
    (restate_restate (hf := Pair.snd_surjective) (hg := Triple.init_surjective)
      (hf' := Pair.fst_surjective) (hg' := Triple.tail_surjective) fun _ => rfl)
    (restate_restate (hf := Pair.snd_surjective) (hg := Triple.initRest_surjective)
      (hf' := Pair.snd_surjective) (hg' := Triple.tail_surjective) fun _ => rfl) c d e

/-- A weak conjunct of a separating conjunction moves inside. -/
theorem sep_conj (c d e : Cmd (Flagged.fails (P S L))) :
    sep c d ⋒ e = push (sepSpan P L S).merge
      (pull (sepSpan P L S).fst c ⋒ pull (sepSpan P L S).snd d ⋒ pull (sepSpan P L S).merge e) :=
  Cmd.par_conj (sepSpan P L S) (lifts_restate Pair.merge_surjective) c d e

end Cmd

end Obs
