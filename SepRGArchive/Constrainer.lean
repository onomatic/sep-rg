import SepRG.BehaviourSpec
import SepAlgArchive.Liberation

/-!
# The constrainer reading, over runs

In the *mover* reading (`SepRG.Interference`, `SepRG.BehaviourSpec`), a resource's steps change
only its own part, so two resources never change their parts in the same step, and `∥` cannot
rebuild a joint step. In the *constrainer* reading, a resource constrains only its own part of
each step and leaves the rest free, and resources are combined by weak conjunction: both take
every step, and each constrains its own part of it.

A resource `x` specifies, in assumption–commitment form:

* assumption: every environment step is in its rely `⋃ basis′` (the environment leaves its
  part alone);
* commitment: every program step is in `⋃ basis ; ⋃ basis′` (its part moves within the basis,
  anything else is free), and the run relates its endpoints by `tol x = point ; rely*`.

Weak conjunction of two such specifications assumes both assumptions and commits to both
commitments: a broken assumption on either side aborts the whole (`wconj`).

## Main results

* `wconj_cspec` : weak conjunction of the specifications of `y` and `z` is the specification
  of `y ∗ z`, whenever relies, step commitments and end-to-end relations intersect to those of
  the merge.
* `cspec_mul` : for the owner of a lens focus and the owner of the rest, all three conditions
  hold, so `⟦y⟧ ⋒ ⟦r⟧ = ⟦y ∗ r⟧` exactly, over runs.
* `local_le`, `local_eq` : the local variable law of Meinicke and Hayes. Liberating the focus
  (state by state, `libT`) in the merge, with the environment demanded to leave the focus
  alone, refines the rest-owner, and gives exactly the rest-owner when the focus is
  unconstrained: liberation drops the focus conjunct.
* `par_le_wconj` : threads in the mover reading, interleaved, meet the constrainer
  specification of their merge. Interleaving is a special case of joint steps.
-/

namespace SepRG.Constrainer

open SepAlg SepAlg.RelLens SepRG.Interference SepRG.BehaviourSpec Optics Endorel

variable {σ : Type}

/-! ### Assumption–commitment specifications and weak conjunction -/

/-- The runs that meet commitment `C` whenever they meet assumption `A`. -/
def AC2 (A C : Trace σ → Prop) : Set (Trace σ) := {t | A t → C t}

/-- Weak conjunction of two assumption–commitment specifications: if either assumption fails
the whole aborts (anything goes); otherwise both commitments hold. -/
def wconj (A₁ C₁ A₂ C₂ : Trace σ → Prop) : Set (Trace σ) :=
  AC2 (fun t => A₁ t ∧ A₂ t) (fun t => C₁ t ∧ C₂ t)

/-! ### Resources as constrainers -/

/-- The step commitment: the resource's part moves within its basis, anything else is free. -/
def cylG (x : relResource σ) : Set (σ × σ) :=
  {e | comp (topRel x.basis) (topRel (complBasis x.basis)) e.1 e.2}

/-- The assumption: the environment keeps to the rely. -/
def cA (x : relResource σ) (t : Trace σ) : Prop := EnvIn (relyRel x) t

/-- The commitment: program steps within `cylG`, endpoints related by `tol`. -/
def cC (x : relResource σ) (t : Trace σ) : Prop :=
  (∀ i < t.len, t.prog i → t.step i ∈ cylG x) ∧ (t.st 0, t.st t.len) ∈ tol x

/-- The constrainer specification of a resource. -/
def cspec (x : relResource σ) : Set (Trace σ) := AC2 (cA x) (cC x)

theorem envIn_inter {r₁ r₂ : Set (σ × σ)} {t : Trace σ} :
    EnvIn r₁ t ∧ EnvIn r₂ t ↔ EnvIn (r₁ ∩ r₂) t :=
  ⟨fun ⟨h₁, h₂⟩ j hj hp => ⟨h₁ j hj hp, h₂ j hj hp⟩,
    fun h => ⟨fun j hj hp => (h j hj hp).1, fun j hj hp => (h j hj hp).2⟩⟩

/-- Weak conjunction of constrainer specifications is the specification of the merge, when
everything intersects to the merge's. -/
theorem wconj_cspec {y z : relResource σ}
    (hr : relyRel y ∩ relyRel z = relyRel (partial_semigroup.mul y z))
    (hg : cylG y ∩ cylG z = cylG (partial_semigroup.mul y z))
    (ht : tol y ∩ tol z = tol (partial_semigroup.mul y z)) :
    wconj (cA y) (cC y) (cA z) (cC z) = cspec (partial_semigroup.mul y z) := by
  ext t
  simp only [wconj, cspec, AC2, Set.mem_ofPred_eq, cA, cC]
  rw [envIn_inter, hr]
  refine imp_congr_right fun _ => ?_
  constructor
  · rintro ⟨⟨g₁, e₁⟩, ⟨g₂, e₂⟩⟩
    refine ⟨fun i hi hp => ?_, ht ▸ ⟨e₁, e₂⟩⟩
    rw [← hg]
    exact ⟨g₁ i hi hp, g₂ i hi hp⟩
  · rintro ⟨g, e⟩
    rw [← hg] at g
    rw [← ht] at e
    exact ⟨⟨fun i hi hp => (g i hi hp).1, e.1⟩, ⟨fun i hi hp => (g i hi hp).2, e.2⟩⟩

/-! ### The focus of a lens and the rest -/

variable {a : Type} {l : LawfulLens σ a}

section Complement

set_option linter.unusedSectionVars false

variable {y r : relResource σ} (hy : y.basis = basis l) (hr : r.basis = restBasis l)
include hy hr

theorem D_of : y ## r := by
  rw [relResource.D_def, hy, hr]
  exact basis_D_restBasis

theorem mul_carrier : (partial_semigroup.mul y r).basis.carrier = Set.univ := by
  show (partial_semigroup.mul y.basis r.basis).carrier = _
  rw [hy, hr]
  exact basis_mul_polar

/-- The focus-owner's rely never changes the focus. -/
theorem rely_get {e : σ × σ} (he : e ∈ relyRel y) : l.get e.2 = l.get e.1 := by
  obtain ⟨q, hq, hqe⟩ := he
  rw [hy] at hq
  exact (ignores_of_mem_polar_basis hq).get_eq hqe

/-- The rest-owner's rely never changes the rest. -/
theorem rely_havoc {e : σ × σ} (he : e ∈ relyRel r) : havoc l e.1 e.2 := by
  obtain ⟨q, hq, hqe⟩ := he
  rw [hr, restBasis_carrier, (basis l).closed] at hq
  exact havoc_of_mem_basis hq hqe

theorem rely_inter :
    relyRel y ∩ relyRel r = relyRel (partial_semigroup.mul y r) := by
  refine Set.Subset.antisymm (fun e ⟨h₁, h₂⟩ => ?_) (fun e he =>
    ⟨rely_mul_subset_left y r he, rely_mul_subset_right y r he⟩)
  have hget := rely_get hy hr h₁
  have hrest : e.2 = l.set e.1 (l.get e.2) := rely_havoc hy hr h₂
  have : e.2 = e.1 := by rw [hrest, hget, l.set_get]
  exact ⟨idRel, idRel_mem_polar, this.symm⟩

theorem cylG_mul : cylG (partial_semigroup.mul y r) = Set.univ := by
  refine Set.eq_univ_of_forall fun e => ?_
  refine ⟨e.2, ⟨fun u v => u = e.1 ∧ v = e.2, ?_, rfl, rfl⟩, topRel_id _ _⟩
  rw [mul_carrier hy hr]
  trivial

theorem cylG_left : cylG y = Set.univ := by
  refine Set.eq_univ_of_forall fun e => ?_
  refine ⟨l.set e.1 (l.get e.2), ⟨havoc l, hy ▸ havoc_mem_basis, havoc_set _ _⟩, ?_⟩
  refine ⟨restTo l e.2, ?_, ?_⟩
  · rw [hy, complBasis_basis, restBasis_carrier]
    exact mem_polar_basis_of_ignores (restTo_ignores _)
  · show l.set e.1 (l.get e.2) |> fun u => e.2 = l.set e.2 (l.get u)
    simp only [l.get_set, l.set_get]

theorem cylG_right : cylG r = Set.univ := by
  refine Set.eq_univ_of_forall fun e => ?_
  refine ⟨l.set e.2 (l.get e.1), ⟨restTo l e.2, ?_, rfl⟩, ?_⟩
  · rw [hr, restBasis_carrier]
    exact mem_polar_basis_of_ignores (restTo_ignores _)
  · refine ⟨havoc l, ?_, havoc_set' _ _⟩
    rw [hr, complBasis_restBasis]
    exact havoc_mem_basis

theorem cylG_inter : cylG y ∩ cylG r = cylG (partial_semigroup.mul y r) := by
  rw [cylG_left hy hr, cylG_right hy hr, cylG_mul hy hr, Set.univ_inter]

/-- Steps of the focus-owner's rely, iterated, keep the focus. -/
theorem rely_star_get {u v : σ}
    (h : Relation.ReflTransGen (fun a b => (a, b) ∈ relyRel y) u v) : l.get v = l.get u := by
  induction h with
  | refl => rfl
  | tail _ hs ih => exact (rely_get hy hr hs).trans ih

/-- Steps of the rest-owner's rely, iterated, keep the rest. -/
theorem rely_star_havoc {u v : σ}
    (h : Relation.ReflTransGen (fun a b => (a, b) ∈ relyRel r) u v) : havoc l u v := by
  induction h with
  | refl => exact havoc_refl _
  | tail _ hs ih => exact havoc_trans ih (rely_havoc hy hr hs)

theorem tol_inter : tol y ∩ tol r = tol (partial_semigroup.mul y r) := by
  have hrI : Ignores l r.point := by
    refine ignores_of_mem_polar_basis ?_
    have := r.point_mem_basis
    rwa [hr, restBasis_carrier] at this
  refine Set.Subset.antisymm (fun e ⟨⟨u₁, hy₁, hs₁⟩, ⟨u₂, hr₂, hs₂⟩⟩ => ?_) (fun e he => ?_)
  · -- both parts reach `e.2`: stitch them into one merged step
    have hget : l.get e.2 = l.get u₁ := rely_star_get hy hr hs₁
    have hsm : u₁ = l.set e.1 (l.get u₁) := havoc_of_mem_basis (hy ▸ y.point_mem_basis) hy₁
    have hmt : e.2 = l.set u₂ (l.get e.2) := rely_star_havoc hy hr hs₂
    have hr' := hrI.set (l.get e.2) hr₂
    rw [hget, ← hsm, ← hget, ← hmt] at hr'
    exact ⟨e.2, ⟨u₁, hy₁, hr'⟩, Relation.ReflTransGen.refl⟩
  · obtain ⟨u, ⟨k, hyk, hrk⟩, hs⟩ := he
    have hD := D_of hy hr
    have mono₁ := Relation.ReflTransGen.mono (fun a b h => rely_mul_subset_left y r h) _ _ hs
    have mono₂ := Relation.ReflTransGen.mono (fun a b h => rely_mul_subset_right y r h) _ _ hs
    refine ⟨⟨k, hyk, Relation.ReflTransGen.head ?_ mono₁⟩, ?_⟩
    · exact ⟨r.point, SymmRel.subset_polar_comm.mp hD r.point_mem_basis, hrk⟩
    · -- the points commute, so the rest-part can go first
      have hc : comp y.point r.point = comp r.point y.point :=
        rel_mem_polar.mp (SymmRel.subset_polar_comm.mp hD r.point_mem_basis) _
          y.point_mem_basis
      have : comp y.point r.point e.1 u := ⟨k, hyk, hrk⟩
      rw [hc] at this
      obtain ⟨k', hrk', hyk'⟩ := this
      refine ⟨k', hrk', Relation.ReflTransGen.head ?_ mono₂⟩
      exact ⟨y.point, hD y.point_mem_basis, hyk'⟩

/-- Over runs, the focus-owner and the rest-owner, conjoined weakly, are exactly their merge:
the constrainer reading turns separating conjunction into weak conjunction. -/
theorem cspec_mul :
    wconj (cA y) (cC y) (cA r) (cC r) = cspec (partial_semigroup.mul y r) :=
  wconj_cspec (rely_inter hy hr) (cylG_inter hy hr) (tol_inter hy hr)

end Complement


/-! ### Liberation over runs: local variables

Meinicke and Hayes define a local variable block as `E_x(demand id(x) ∩ c) ∩ guar id(x)`:
inside the block the environment may not change `x`, and then `x` is liberated. Liberation
of a set of runs is state by state (`libT`): a run is liberated if some run agrees with it
everywhere except on the focus, with the same program and environment steps.

In the constrainer reading, the body is the merge of an owner of `x` with an owner of the
rest, and the demand is the focus-owner's rely. Liberating gives at most the rest-owner's
specification (`local_le`), and exactly it when the focus is unconstrained (`local_eq`):
liberation drops the focus conjunct. Without the demand this fails, because liberating a
rely uses the universal dual, which turns "the environment changes nothing" into "every
environment step aborts". -/

section Local

set_option linter.unusedSectionVars false

variable (l) in
/-- Liberation of runs, state by state. -/
def libT (S : Set (Trace σ)) : Set (Trace σ) :=
  {t | ∃ t' ∈ S, t'.len = t.len ∧ (∀ i, t'.prog i ↔ t.prog i) ∧ ∀ i, havoc l (t.st i) (t'.st i)}

variable {y r : relResource σ} (hy : y.basis = basis l) (hr : r.basis = restBasis l)
include hy hr

/-- The merge of the focus and the rest relies on nothing changing. -/
theorem rely_mul_eq {e : σ × σ} (he : e ∈ relyRel (partial_semigroup.mul y r)) :
    e.2 = e.1 := by
  obtain ⟨q, hq, hqe⟩ := he
  have hT : (fun u v => u = v ∧ u = e.1) ∈ (partial_semigroup.mul y r).basis.carrier := by
    rw [mul_carrier hy hr]
    trivial
  have hc := rel_mem_polar.mp hq _ hT
  have : comp (fun u v => u = v ∧ u = e.1) q e.1 e.2 := ⟨e.1, ⟨rfl, rfl⟩, hqe⟩
  rw [hc] at this
  obtain ⟨m, -, h₁, h₂⟩ := this
  exact h₁.symm.trans h₂

theorem rely_mul_star {u v : σ}
    (h : Relation.ReflTransGen (fun a b => (a, b) ∈ relyRel (partial_semigroup.mul y r)) u v) :
    u = v := by
  induction h with
  | refl => rfl
  | tail _ hs ih => exact ih.trans (rely_mul_eq hy hr hs).symm

theorem havoc_mem_rely_r {u v : σ} (h : havoc l u v) : (u, v) ∈ relyRel r :=
  ⟨havoc l, by rw [hr, restBasis_carrier, (basis l).closed]; exact havoc_mem_basis, h⟩

/-- A local block over a focus-owner and a rest-owner refines the rest-owner. -/
theorem local_le :
    libT l {t | EnvIn (relyRel y) t ∧ t ∈ cspec (partial_semigroup.mul y r)} ⊆ cspec r := by
  rintro t ⟨t', ⟨hdem, hc⟩, hlen, hprog, hst⟩ henv
  refine ⟨fun i _ _ => by rw [cylG_right hy hr]; trivial, ?_⟩
  have hrI : Ignores l r.point := by
    refine ignores_of_mem_polar_basis ?_
    have := r.point_mem_basis
    rwa [hr, restBasis_carrier] at this
  -- inside the block, environment steps change nothing
  have henv' : EnvIn (relyRel (partial_semigroup.mul y r)) t' := by
    intro j hj hnp
    have hget : l.get (t'.st (j + 1)) = l.get (t'.st j) := rely_get hy hr (hdem j hj hnp)
    have hj' : j < t.len := hlen ▸ hj
    have hrest := rely_havoc hy hr (henv j hj' (by rwa [← hprog]))
    have h₁ : havoc l (t'.st j) (t'.st (j + 1)) :=
      havoc_trans (havoc_symm (hst j)) (havoc_trans hrest (hst (j + 1)))
    have heq : t'.st (j + 1) = t'.st j := by
      rw [h₁, hget, l.set_get]
    exact ⟨idRel, idRel_mem_polar, heq.symm⟩
  obtain ⟨-, u, ⟨m, hym, hrm⟩, hs⟩ := hc henv'
  have hu := rely_mul_star hy hr hs
  subst hu
  dsimp only at hym hrm
  rw [hlen] at hrm
  have hm : havoc l (t.st 0) m :=
    havoc_trans (hst 0) (havoc_of_mem_basis (hy ▸ y.point_mem_basis) hym)
  have hr' := hrI.set (l.get (t.st 0)) hrm
  rw [set_of_havoc hm, l.set_get] at hr'
  refine ⟨_, hr', Relation.ReflTransGen.single (havoc_mem_rely_r hy hr ?_)⟩
  show t.st t.len = l.set (l.set (t'.st t.len) (l.get (t.st 0))) (l.get (t.st t.len))
  rw [l.set_set, set_of_havoc (hst t.len), l.set_get]

end Local

/-- With the focus unconstrained, the local block is exactly the rest-owner: liberation drops
the focus conjunct. -/
theorem local_eq {r : relResource σ} (hr : r.basis = restBasis l) :
    libT l {t | EnvIn (relyRel (havocRes l)) t ∧ t ∈ cspec (partial_semigroup.mul (havocRes l) r)} =
      cspec r := by
  have hy : (havocRes l).basis = basis l := rfl
  refine Set.Subset.antisymm (local_le hy hr) fun t ht => ?_
  have hrI : Ignores l r.point := by
    refine ignores_of_mem_polar_basis ?_
    have := r.point_mem_basis
    rwa [hr, restBasis_carrier] at this
  let c := l.get (t.st 0)
  let t' : Trace σ := ⟨t.len, fun i => l.set (t.st i) c, t.prog⟩
  refine ⟨t', ⟨fun j _ _ => ?_, fun henv' => ⟨fun i _ _ => ?_, ?_⟩⟩, rfl, fun _ => Iff.rfl,
    fun i => havoc_set _ _⟩
  · -- the focus stays at `c`, so environment steps keep it
    refine ⟨restTo l (l.set (t.st (j + 1)) c), ?_, ?_⟩
    · exact mem_polar_basis_of_ignores (restTo_ignores _)
    · show l.set (t.st (j + 1)) c = l.set (l.set (t.st (j + 1)) c) (l.get (l.set (t.st j) c))
      rw [l.get_set, l.set_set]
  · rw [cylG_mul hy hr]
    trivial
  · -- environment steps of `t'` change nothing, so those of `t` keep the rest
    have henv : EnvIn (relyRel r) t := by
      intro j hj hnp
      have heq : l.set (t.st (j + 1)) c = l.set (t.st j) c := rely_mul_eq hy hr (henv' j hj hnp)
      refine havoc_mem_rely_r hy hr ?_
      show t.st (j + 1) = l.set (t.st j) (l.get (t.st (j + 1)))
      rw [← l.set_set (t.st j) c, ← heq, l.set_set, l.set_get]
    obtain ⟨-, u, hpu, hs⟩ := ht henv
    have hut := rely_star_havoc hy hr hs
    refine ⟨_, ⟨l.set (t.st 0) c, havoc_refl _, ?_⟩, Relation.ReflTransGen.refl⟩
    have := hrI.set c hpu
    show r.point (l.set (t.st 0) c) (l.set (t.st t.len) c)
    dsimp only at this hut
    rwa [← set_of_havoc hut] at this

/-! ### Interleaving is a special case of joint steps -/

/-- Threads in the mover reading, interleaved, meet the constrainer specification of their
merge: interleaving is a special case of weak conjunction. -/
theorem par_le_wconj {y r : relResource σ} (hy : y.basis = basis l) (hr : r.basis = restBasis l) :
    par (bspec y) (bspec r) ⊆ wconj (cA y) (cC y) (cA r) (cC r) := by
  rw [cspec_mul hy hr]
  refine (par_bspec (D_of hy hr) (tol_inter hy hr).subset).trans ?_
  rintro t ⟨-, hend⟩ henv
  exact ⟨fun i _ _ => by rw [cylG_mul hy hr]; trivial, hend henv⟩

end SepRG.Constrainer
