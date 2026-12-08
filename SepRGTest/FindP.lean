import RGAlgebra
import Obs
import SepRG.LensRG

/-!
# Finding the first index satisfying a predicate

A port of `Examples/findP` of the Isabelle rg-algebra development: two threads search the even
and the odd indices below `N` for the least satisfying `Pr`, each stopping early once the other
has found a smaller one. The least index at or above which `P` holds (`P i := N ≤ i ∨ Pr i`)
is the result.

Each thread (`FindP.search`) carries its next index as a loop value, and returns what it found,
or `N`. To let the other thread stop early, it also publishes its find in its own slot of the
shared state, which the other reads each iteration. Each slot is a lens (`SepRG.funLens`), and
each thread owns its own under the protocol that it only decreases: its guarantee is the moves
that ownership allows (`FindP.G`, `SepRG.lensMoves`), and its rely is the other thread's
guarantee (`FindP.R`). So the relations are reflexive and transitive by the lens laws, and a
write keeps to the guarantee when it only lowers the slot (`rg_guar`).
Its specification (`FindP.Spec`) says what it returns: an index where `P` holds, below which
`P` fails on its own indices up to the other's final slot; and that its own slot ends at most
the result.

Each thread refines its specification as a program (`FindP.search_le`), by a loop annotated
with its specification (`Comp.loopInv`), whose invariant on the carried index (`FindP.Inv`) is a
fact about a value, not the state, and whose variant is the distance to `N`. That is
`rg_vcgen`, which proves the variant itself (`rg_variant`), leaving the guarantees and what each
iteration establishes. The two threads in parallel, after setting both slots to `N`, and
returning the lesser result, refine the specification of returning the least index where `P`
holds (`FindP.findP_le`). That is `rg_vcgen` too: each thread by its registered specification
(`@[rg_spec]`), and the rely conditions of the parallel rule hold because each thread's rely
is the other's guarantee. What is left is that the two results give the least index
(`FindP.isLeast_min`).
-/

open RGAlgebra SeqAlgebra SeqTests RelyGuaranteeAlgebra SyncSteps
open SepRG (lensMoves lensWrite funLens mem_lensMoves_funLens mem_lensWrite_funLens)
open scoped SetRel

set_option linter.unusedSectionVars false

namespace FindP

/-! ### The problem -/

variable (N : ℕ) (Pr : ℕ → Prop) [DecidablePred Pr]

/-- The predicate searched for: `Pr`, or past the end. -/
def P (i : ℕ) : Prop := N ≤ i ∨ Pr i

/-- The state: each thread's slot, where it publishes what it has found. -/
abbrev S := Bool → ℕ

/-- Thread `j` owns its slot and only decreases it. -/
abbrev G (j : Bool) : Set (S × S) := lensMoves (funLens j) (· ≥ ·)

/-- Thread `j` relies on the other owning its slot and only decreasing it. -/
abbrev R (j : Bool) : Set (S × S) := G (!j)

/-- The other coordinate of a pair of slots. -/
theorem forall_ne_bool {p : Bool → Prop} {j : Bool} : (∀ k, k ≠ j → p k) ↔ p (!j) := by
  cases j <;> simp

/-- A move in thread `j`'s rely: its slot stays, and the other's only decreases. -/
theorem mem_R {j : Bool} {x : S × S} : x ∈ R j ↔ x.2 (!j) ≤ x.1 (!j) ∧ x.2 j = x.1 j := by
  rw [R, G, mem_lensMoves_funLens, forall_ne_bool, Bool.not_not]

/-- Thread `j` returns `r`: `P r` holds, below it `P` fails on `j`'s indices up to the other's
slot, and `j`'s slot ends at most `r`. -/
def Q (j : Bool) (r : ℕ) : Set (S × S) :=
  {x | r ≤ N ∧ P N Pr r ∧ min (x.1 j) r ≤ x.2 j ∧
    ∀ i, i % 2 = j.toNat → i < r → i < x.2 (!j) → ¬ P N Pr i}

variable {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set S)] [SyncSteps C S]
  [InfiniteSync C S]

/-- The specification of thread `j`. -/
def Spec (j : Bool) (r : ℕ) : C := rgt (R j) (G j) (Q N Pr j r)

/-! ### A thread -/

/-- Publish `c` in slot `j`, unless something smaller is there. -/
abbrev write (j : Bool) (c : ℕ) : Set (S × S) := lensWrite (funLens j) (min · c)

/-- One iteration at index `c`: idle, then read the other's slot. If `c` is below it and below
`N`, return `c` after publishing it if `Pr c` holds, or continue with `c + 2` if not; otherwise
return `N`. -/
noncomputable def body (j : Bool) (c : ℕ) : Comp C (ℕ ⊕ ℕ) :=
  Comp.idle (α := S) >>= fun _ => Comp.read (fun s : S => s (!j)) >>= fun o =>
    if c < o ∧ c < N then
      if Pr c then Comp.pstep (write j c) >>= fun _ => pure (.inr c)
      else pure (.inl (c + 2))
    else pure (.inr N)

/-- Below `c`, `P` fails on `j`'s indices, and `c` is one of them. -/
def Inv (j : Bool) (c : ℕ) : Prop :=
  c % 2 = j.toNat ∧ ∀ i, i % 2 = j.toNat → i < c → ¬ P N Pr i

omit [DecidablePred Pr] in
theorem inv_start (j : Bool) : Inv N Pr j j.toNat :=
  ⟨by cases j <;> rfl, fun i hi hlt => by cases j <;> simp at hlt hi; omega⟩

omit [DecidablePred Pr] in
theorem inv_next {j : Bool} {c : ℕ} (h : Inv N Pr j c) (hc : c < N) (hP : ¬ Pr c) :
    Inv N Pr j (c + 2) := by
  refine ⟨by rw [Nat.add_mod_right]; exact h.1, fun i hi hlt => ?_⟩
  rcases Nat.lt_or_ge i c with hic | hic
  · exact h.2 i hi hic
  · have := h.1
    obtain rfl : i = c := by omega
    rintro (h' | h')
    · omega
    · exact hP h'

/-- Thread `j` searches its indices, starting from `j`. From an iteration at `c` where the
invariant holds, the rest of the search returns what `Q` says; and the distance to `N`
decreases. -/
noncomputable def search (j : Bool) : Comp C ℕ :=
  Comp.loopInv (fun c r => rgt (R j) (G j) {x | Inv N Pr j c → x ∈ Q N Pr j r})
    (fun c => N - c) (body N Pr j) j.toNat

/-- A thread meets its specification, whatever it returns. -/
@[rg_spec]
theorem search_le (j : Bool) : (search N Pr j : Comp C ℕ) ≤ Comp.spec (Spec N Pr j) := by
  rg_vcgen
  case step =>
    intro s y hy
    refine ⟨fun h₁ => ⟨fun h₂ => ?_, fun h₂ => ?_⟩, fun h₁ => ?_⟩
    · -- Found: publish the index and return it.
      intro v hsv z hvz hinv
      simp only [SepRG.funLens_get, SepRG.funLens_set] at hvz
      rel_grind [Inv, Q, P, mem_R]
    · -- Not found: continue two further on.
      rintro r z ⟨-, hz⟩ hinv
      have := hz (inv_next N Pr hinv h₁.2 h₂)
      rel_grind [Q, mem_R]
    · -- Passed the other's find, or the end: return `N`.
      intro hinv
      rel_grind [Inv, Q, P, mem_R]
  case vc =>
    -- The invariant holds at the start.
    rintro s r y ⟨-, h⟩
    exact h (inv_start N Pr j)

/-! ### Both threads -/

/-- Set both slots to `N`. -/
def init : Set (S × S) := {x | x.2 = fun _ => N}

/-- Set both slots to `N`, search both halves in parallel, and return the lesser find. -/
noncomputable def findP : Comp C ℕ :=
  Comp.pstep (init N) >>= fun _ =>
    Comp.par (search N Pr false) (search N Pr true) >>= fun p => pure (min p.1 p.2)

omit [DecidablePred Pr] in
/-- From both slots at `N`, the lesser of the threads' results is the least index where `P`
holds. -/
theorem isLeast_min {a b : ℕ} {x : S × S} (hx : x.1 = fun _ => N)
    (ha : x ∈ Q N Pr false a) (hb : x ∈ Q N Pr true b) : IsLeast {i | P N Pr i} (min a b) := by
  obtain ⟨haN, hPa, hamin, hlowa⟩ := ha
  obtain ⟨hbN, hPb, hbmin, hlowb⟩ := hb
  rw [hx] at hamin hbmin
  simp only [min_eq_right haN, min_eq_right hbN] at hamin hbmin
  refine ⟨by rcases min_choice a b with h | h <;> rw [h] <;> assumption, fun i hi => ?_⟩
  by_contra hlt
  replace hlt := not_le.mp hlt
  rcases Nat.mod_two_eq_zero_or_one i with h | h
  · exact hlowa i h (by omega) (by simp only [Bool.not_false]; omega) hi
  · exact hlowb i h (by omega) (by simp only [Bool.not_true]; omega) hi

/-- Finding returns the least index where `P` holds. -/
theorem findP_le :
    (findP N Pr : Comp C ℕ) ≤
      Comp.spec fun r => rely (Set.diagonal S) ⋒ tspec {_x | IsLeast {i | P N Pr i} r} := by
  refine le_trans ?_ (Comp.spec_mono fun r => rgt_le_rely_tspec _ Set.univ _)
  unfold findP
  rg_vcgen
  -- After setting both slots to `N`, the threads' postconditions give the least index.
  rintro s y hy ⟨a, b⟩ z ⟨ha, hb⟩
  exact isLeast_min N Pr (x := (y, z)) hy ha hb

open Obs in
/-- And for commands over runs. -/
theorem findP_runs :
    (findP N Pr : Comp (Cmd (Flagged.fails (Runs S Agent))) ℕ) ≤
      Comp.spec fun r => rely (Set.diagonal S) ⋒ tspec {_x | IsLeast {i | P N Pr i} r} :=
  findP_le N Pr

end FindP
