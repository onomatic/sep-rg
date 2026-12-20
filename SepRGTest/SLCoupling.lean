import SepRG.SLCoupling

/-!
# Couplings as separation-logic assertions: two counters

Concrete and abstract states hold two counters each, the second represented doubled
concretely. Each counter's operation is simulated under its own coupling, and both together
under their separating conjunction, by `LocalSim.sep`. A frame says something of nothing the
operations touch: the simulation holds beside it too.
-/

open SepAlg SepAlg.LensRes Optics RGAlgebra SepRG PointedResource closedResource

namespace SepRGTest.SLCoupling

/-- The first counter. -/
abbrev xL : LawfulLens (ℕ × ℕ) ℕ := fstLens ℕ ℕ

/-- The second counter. -/
abbrev yL : LawfulLens (ℕ × ℕ) ℕ := sndLens ℕ ℕ

/-- The first counters agree. -/
def Px : Coupling (ℕ × ℕ) (ℕ × ℕ) := cell xL xL id

/-- The concrete second counter is twice the abstract one. -/
def Py : Coupling (ℕ × ℕ) (ℕ × ℕ) := cell yL yL (2 * ·)

/-- Incrementing the first counter is simulated by incrementing the abstract one. -/
theorem sim_incX : LocalSim Px (lensWrite xL (· + 1)) := LocalSim.cell id fun _ => rfl

/-- Adding two to the doubled counter is simulated by incrementing the abstract one. -/
theorem sim_addY : LocalSim Py (lensWrite yL (· + 2)) :=
  LocalSim.cell (2 * ·) (g := (· + 1)) fun v => by omega

/-- **Both counters, each under its own coupling**, combined by ownership. -/
theorem sim_both : LocalSim (Px * Py) (lensWrite xL (· + 1) ∪ lensWrite yL (· + 2)) :=
  sim_incX.sep sim_addY

/-- Beside anything else: the frame rule. -/
example (F : Coupling (ℕ × ℕ) (ℕ × ℕ)) :
    LocalSim (Px * Py * F) (lensWrite xL (· + 1) ∪ lensWrite yL (· + 2)) :=
  sim_both.frame F

/-- From a coupled state, the simulation of data refinement: a matching abstract state. -/
example (c a : ℕ × ℕ) (h : (c, a) ∈ embed (Px * Py)) :
    ∃ a', ((c.1 + 1, c.2), a') ∈ embed (Px * Py) :=
  let ⟨a', h', _⟩ := sim_both.sim (c' := (c.1 + 1, c.2)) h (Or.inl (by rfl))
  ⟨a', h'⟩

end SepRGTest.SLCoupling
