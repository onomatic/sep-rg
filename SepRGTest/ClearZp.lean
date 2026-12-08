import RGAlgebra
import SepRG.SLWp

/-!
# Clearing the zero page, in separation logic

The loop that clears a 6502's zero page at reset (as in Pinobatch's NROM template):

```text
C02A  95 00    STA $00,X
C02C  E8       INX
C02D  D0 FB    BNE $C02A
```

lifted to a `repeat` loop over a state of the accumulator, the index register, the zero page and
a device register, and proved by `rg_vcgen`. The invariant owns the zero page, the registers it
uses, and nothing else; the device register is in no assertion. The environment is a device: it
may change its register and nothing of the processor's (`CpuFixed`), so the points-to of the
processor's cells are stable, and the frames are what it leaves alone.

The loop's progress is in the state, the index register, so the invariant is indexed by the
rounds left (`SepRG.WhileBound`), each round lowering it.

The device is also a thread, which owns its register and bumps it (`device`). The two run in
parallel from the processor's cells beside the device's register (`system_sl`): each thread
relies on the other leaving its cells alone, and each moves only within the cells it owns.
-/

open RGAlgebra SeqAlgebra RelyGuaranteeAlgebra SepRG SepAlg Optics PointedResource

namespace ClearZpExample

/-- The processor: two registers, the zero page and page one of RAM; and one device register. -/
structure Cpu where
  a : ℕ
  x : ℕ
  zp : ℕ → ℕ
  p1 : ℕ → ℕ
  dev : ℕ

/-- The accumulator. -/
def aL : LawfulLens Cpu ℕ where
  get s := s.a
  set s v := { s with a := v }
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

/-- The index register. -/
def xL : LawfulLens Cpu ℕ where
  get s := s.x
  set s v := { s with x := v }
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

/-- The zero page. -/
def zpL : LawfulLens Cpu (ℕ → ℕ) where
  get s := s.zp
  set s v := { s with zp := v }
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

/-- Page one. -/
def p1L : LawfulLens Cpu (ℕ → ℕ) where
  get s := s.p1
  set s v := { s with p1 := v }
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

/-- The device register. -/
def devL : LawfulLens Cpu ℕ where
  get s := s.dev
  set s v := { s with dev := v }
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

/-- Any move. -/
def AnyMove {α : Type} (_ _ : α) : Prop := True

instance {α : Type} : Std.Refl (@AnyMove α) := ⟨fun _ => trivial⟩

@[simp] theorem anyMove {α : Type} (a b : α) : AnyMove a b := trivial

/-- The processor's moves in the loop: of the index and the zero page, any way. -/
def CpuMoves : Set (Cpu × Cpu) := lensMoves xL AnyMove ∪ lensMoves zpL AnyMove

/-- The device changes only its register. -/
def CpuFixed : Set (Cpu × Cpu) :=
  {p | p.2.a = p.1.a ∧ p.2.x = p.1.x ∧ p.2.zp = p.1.zp ∧ p.2.p1 = p.1.p1}

/-- The processor leaves the device register alone. -/
def DevFixed : Set (Cpu × Cpu) := {p | p.2.dev = p.1.dev}

instance : SetRel.IsRefl CpuFixed := ⟨fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩
instance : SetRel.IsTrans CpuFixed :=
  ⟨fun _ _ _ ⟨a₁, x₁, z₁, p₁⟩ ⟨a₂, x₂, z₂, p₂⟩ =>
    ⟨a₂.trans a₁, x₂.trans x₁, z₂.trans z₁, p₂.trans p₁⟩⟩

theorem fixes_a {r : Set (Cpu × Cpu)} (h : r ⊆ CpuFixed) : ∀ p ∈ r, aL.get p.2 = aL.get p.1 :=
  fun _ hp => (h hp).1
theorem fixes_x {r : Set (Cpu × Cpu)} (h : r ⊆ CpuFixed) : ∀ p ∈ r, xL.get p.2 = xL.get p.1 :=
  fun _ hp => (h hp).2.1
theorem fixes_zp {r : Set (Cpu × Cpu)} (h : r ⊆ CpuFixed) :
    ∀ p ∈ r, zpL.get p.2 = zpL.get p.1 :=
  fun _ hp => (h hp).2.2.1
theorem fixes_p1 {r : Set (Cpu × Cpu)} (h : r ⊆ CpuFixed) :
    ∀ p ∈ r, p1L.get p.2 = p1L.get p.1 :=
  fun _ hp => (h hp).2.2.2

-- The device fixes the processor's cells.
macro_rules | `(tactic| sl_fixes) => `(tactic| exact ClearZpExample.fixes_a ‹_›)
macro_rules | `(tactic| sl_fixes) => `(tactic| exact ClearZpExample.fixes_x ‹_›)
macro_rules | `(tactic| sl_fixes) => `(tactic| exact ClearZpExample.fixes_zp ‹_›)
macro_rules | `(tactic| sl_fixes) => `(tactic| exact ClearZpExample.fixes_p1 ‹_›)

/-- The processor's writes leave the device register alone. -/
theorem write_devFixed {α : Type} {l : LawfulLens Cpu α} (hl : ∀ s v, (l.set s v).dev = s.dev)
    (f : α → α) : Set.diagonal Cpu ∪ lensWrite l f ⊆ DevFixed := by
  rintro ⟨s, t⟩ (h | h)
  · exact congrArg Cpu.dev h.symm
  · change t = l.set s (f (l.get s)) at h
    subst h
    exact hl _ _

/-- Moves of a processor cell leave the device register alone. -/
theorem moves_devFixed {α : Type} {l : LawfulLens Cpu α} (hl : ∀ s v, (l.set s v).dev = s.dev)
    (ρ : α → α → Prop) : lensMoves l ρ ⊆ DevFixed := by
  rintro ⟨s, t⟩ ⟨b, -, h⟩
  change t = l.set s b at h
  subst h
  exact hl _ _

theorem moves_fixes_dev {α : Type} {l : LawfulLens Cpu α} (hl : ∀ s v, (l.set s v).dev = s.dev)
    (ρ : α → α → Prop) : lensMoves l ρ ⊆ lensFixed devL :=
  moves_devFixed hl ρ

/-- The device's moves leave the processor's cells alone. -/
theorem devMoves_cpuFixed (ρ : ℕ → ℕ → Prop) : lensMoves devL ρ ⊆ CpuFixed := by
  rintro ⟨s, t⟩ ⟨b, -, h⟩
  change t = devL.set s b at h
  subst h
  exact ⟨rfl, rfl, rfl, rfl⟩

macro_rules
  | `(tactic| rg_side) => `(tactic| exact ClearZpExample.write_devFixed (fun _ _ => rfl) _)
macro_rules
  | `(tactic| rg_side) => `(tactic| exact (SepRG.diagonal_union_lensWrite_subset
      (fun _ => trivial)).trans Set.subset_union_left)
macro_rules
  | `(tactic| rg_side) => `(tactic| exact (SepRG.diagonal_union_lensWrite_subset
      (fun _ => trivial)).trans Set.subset_union_right)
macro_rules
  | `(tactic| sl_rely) => `(tactic| exact ClearZpExample.moves_devFixed (fun _ _ => rfl) _)
macro_rules
  | `(tactic| sl_rely) => `(tactic| exact ClearZpExample.moves_fixes_dev (fun _ _ => rfl) _)
macro_rules
  | `(tactic| sl_rely) => `(tactic| exact ClearZpExample.devMoves_cpuFixed _)

variable {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set Cpu)] [SyncSteps C Cpu]

/-- `STA $00,X; INX; BNE`, from the top: store the accumulator at the index, step the index,
and go round unless it wrapped to zero. -/
noncomputable def clearZp : Comp C Unit := do
  repeat
    let x ← load xL
    let a ← load aL
    storeWith zpL fun z => Function.update z x a
    storeWith xL fun x => (x + 1) % 256
    if (← load xL) = 0 then break

/-- The zero page with its first `n` bytes cleared. -/
def cleared (n : ℕ) (z : ℕ → ℕ) (i : ℕ) : ℕ := if i < n then 0 else z i

theorem cleared_zero (z : ℕ → ℕ) : cleared 0 z = z := by
  funext i
  simp [cleared]

theorem update_cleared (n : ℕ) (z : ℕ → ℕ) :
    Function.update (cleared n z) n 0 = cleared (n + 1) z := by
  funext i
  by_cases h : i = n
  · subst h
    simp [cleared]
  · rw [Function.update_of_ne h]
    simp only [cleared]
    split_ifs <;> omega

/-- From zero in the accumulator and the index, the zero page is cleared, under a device that
changes only its own register. Its steps move only the index and the zero page. -/
@[rg_spec]
theorem clearZp_sl (z : ℕ → ℕ) :
    ∀ R, Comp.RGTriple (frameRely CpuFixed R) CpuMoves
      (embed ((aL ↦ₐ 0) * (xL ↦ₐ 0) * (zpL ↦ₐ z) * R)) (clearZp : Comp C Unit)
      fun _ => embed ((aL ↦ₐ 0) * (xL ↦ₐ 0) * (zpL ↦ₐ cleared 256 z) * R) := by
  unfold clearZp
  rg_vcgen [⟨fun k _ => ⌜0 < k ∧ k ≤ 256⌝ * (aL ↦ₐ 0) * (xL ↦ₐ (256 - k)) *
      (zpL ↦ₐ cleared (256 - k) z),
    fun _ => (aL ↦ₐ 0) * (xL ↦ₐ 0) * (zpL ↦ₐ cleared 256 z)⟩]
  -- What is left is arithmetic: the bounds the existentials are at, and the cleared bytes.
  case hle.refine_1 => exact 256
  case isFalse.refine_1 => exact k - 1
  all_goals first
    | omega
    | rfl
    | exact (cleared_zero z).symm
    -- The last round clears the last byte.
    | (obtain rfl : k = 1
       · omega
       exact update_cleared 255 z)
    | (rw [update_cleared]
       congr 1
       omega)

/-! ### One byte at a time

The same loop, storing one byte of the zero page through the composite lens
`lensComp zpL (funLens x)`, with the same specification of the whole page. The entailment splits
the page into the byte and the rest before the store, and joins them after
(`SepAlg.pt_split`, `SepAlg.pt_join`). -/

/-- `STA $00,X` as a store of one byte. -/
noncomputable def clearZpBytes : Comp C Unit := do
  repeat
    let x ← load xL
    let a ← load aL
    store (lensComp zpL (funLens x)) a
    storeWith xL fun x => (x + 1) % 256
    if (← load xL) = 0 then break

macro_rules
  | `(tactic| rg_side) => `(tactic| exact (SepRG.diagonal_union_lensWrite_comp_subset
      (fun _ => trivial)).trans Set.subset_union_right)

theorem clearZpBytes_sl (z : ℕ → ℕ) :
    ∀ R, Comp.RGTriple (frameRely CpuFixed R) CpuMoves
      (embed ((aL ↦ₐ 0) * (xL ↦ₐ 0) * (zpL ↦ₐ z) * R)) (clearZpBytes : Comp C Unit)
      fun _ => embed ((aL ↦ₐ 0) * (xL ↦ₐ 0) * (zpL ↦ₐ cleared 256 z) * R) := by
  unfold clearZpBytes
  rg_vcgen [⟨fun k _ => ⌜0 < k ∧ k ≤ 256⌝ * (aL ↦ₐ 0) * (xL ↦ₐ (256 - k)) *
      (zpL ↦ₐ cleared (256 - k) z),
    fun _ => (aL ↦ₐ 0) * (xL ↦ₐ 0) * (zpL ↦ₐ cleared 256 z)⟩]
  -- The same arithmetic as for the whole page: a byte stored is the page updated.
  case hle.refine_1 => exact 256
  case isFalse.refine_1 => exact k - 1
  all_goals first
    | omega
    | rfl
    | exact (cleared_zero z).symm
    | (obtain rfl : k = 1
       · omega
       exact update_cleared 255 z)
    | (change Function.update _ _ 0 = _
       rw [update_cleared]
       congr 1
       omega)

/-- Clear the zero page, then mark page one: the call's moves are within the caller's
guarantee. -/
noncomputable def reset : Comp C Unit := do
  clearZp
  storeWith p1L fun p => Function.update p 0 7

/-- The call by `clearZp`'s specification, page one its frame: it is in no assertion of
`clearZp`'s, and the device leaves it alone. -/
example (z p : ℕ → ℕ) :
    ∀ R, Comp.RGTriple (frameRely CpuFixed R) DevFixed
      (embed ((aL ↦ₐ 0) * (xL ↦ₐ 0) * (zpL ↦ₐ z) * (p1L ↦ₐ p) * R)) (reset : Comp C Unit)
      fun _ => embed ((aL ↦ₐ 0) * (xL ↦ₐ 0) * (zpL ↦ₐ cleared 256 z) *
        (p1L ↦ₐ Function.update p 0 7) * R) := by
  unfold reset
  rg_vcgen

/-! ### Beside a device

The device is a thread too: it bumps its register, twice. Its specification owns the register,
and relies on the processor leaving it alone; the processor's relies on the device leaving the
processor's cells alone. In parallel, from the processor's cells beside the device's register,
each thread ends in its postcondition: the threads own separate footprints, and each moves
within its own (`SepRG.rgTriple_par_sep`). For that, the processor's guarantee is its moves of the
index and the zero page (`CpuMoves`), not just that it leaves the device alone. -/

/-- One tick of the device. -/
noncomputable def tick : Comp C Unit := storeWith devL (· + 1)

/-- Two ticks. -/
noncomputable def device : Comp C Unit := do
  tick
  tick

@[rg_spec]
theorem tick_sl (d : ℕ) :
    ∀ R, Comp.RGTriple (frameRely (lensFixed devL) R) (lensMoves devL AnyMove)
      (embed ((devL ↦ₐ d) * R)) (tick : Comp C Unit) fun _ => embed ((devL ↦ₐ (d + 1)) * R) := by
  unfold tick
  rg_vcgen

@[rg_spec]
theorem device_sl (d : ℕ) :
    ∀ R, Comp.RGTriple (frameRely (lensFixed devL) R) (lensMoves devL AnyMove)
      (embed ((devL ↦ₐ d) * R)) (device : Comp C Unit) fun _ => embed ((devL ↦ₐ (d + 2)) * R) := by
  unfold device
  rg_vcgen

variable [InfiniteSync C Cpu]

/-- The processor clearing the zero page, beside the device. -/
noncomputable def system : Comp C (Unit × Unit) := Comp.par clearZp device

theorem system_sl (z : ℕ → ℕ) (d : ℕ) :
    ∀ R, Comp.RGTriple (Set.diagonal Cpu) Set.univ
      (embed ((aL ↦ₐ 0) * (xL ↦ₐ 0) * (zpL ↦ₐ z) * (devL ↦ₐ d) * R)) (system : Comp C (Unit × Unit))
      fun _ => embed ((aL ↦ₐ 0) * (xL ↦ₐ 0) * (zpL ↦ₐ cleared 256 z) * (devL ↦ₐ (d + 2)) * R) := by
  unfold system
  rg_vcgen

end ClearZpExample
