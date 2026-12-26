import SepRG.SLSplit

/-!
# Separation logic: tactic support

What `rg_vcgen` needs for separation logic: its backward engine for assertions is
`SepRG.SLWp`, and its relational one uses separation-logic specifications through a bridge.

Side conditions are closed where they follow from the shape of the specifications: the
environment fixing a written cell (`sl_fixes`); local parts, made of points-to on such cells
and pure facts (`sl_local`); the environment within a callee's rely (`sl_rely`); for threads,
footprints, idempotence and moves within footprints (`sl_footprint`, `sl_idem`); loop variants
(`rg_variant`); and guarantees (`rg_side`). Assertions are taken apart into their conjuncts and
put back together up to associativity and commutativity (`SLVCGen.sepAtoms`, `SLVCGen.focusBy`).

`rg_vcgen` uses separation-logic specifications through `rg_spec_bridge`, implemented here: the
family of a specification over what a call does not fix and the frame (`SLVCGen.familyOf`)
gives its relational precondition (`SepRG.le_wp_of_frames`), under total or partial
specifications. Where the callee's rely and guarantee are not shown to fit the caller's from
every state, the call is made from a phase they keep, as for relational calls
(`SepRG.le_wp_of_frames_const_phase`). One registry, `@[rg_spec]`, holds specifications of both
shapes.
-/


namespace SepRG

open SepAlg Optics RGAlgebra PointedResource closedResource

/-- Close `∀ x ∈ r, l.get x.2 = l.get x.1`: the environment fixes the cell, from the rely's
being within one fixing it. Libraries extend it with `macro_rules`. -/
syntax "sl_fixes" : tactic

theorem mem_of_subset_of_mem' {α : Type*} {r a : Set α} (h : r ⊆ a) (x : α) (hx : x ∈ r) :
    x ∈ a := h hx

theorem mem_left_of_subset_inter {α : Type*} {r a b : Set α} (h : r ⊆ a ∩ b) (x : α)
    (hx : x ∈ r) : x ∈ a := (h hx).1

theorem mem_right_of_subset_inter {α : Type*} {r a b : Set α} (h : r ⊆ a ∩ b) (x : α)
    (hx : x ∈ r) : x ∈ b := (h hx).2

macro_rules
  | `(tactic| sl_fixes) => `(tactic| exact fun x hx => SepRG.mem_of_subset_of_mem' ‹_› x hx)
macro_rules
  | `(tactic| sl_fixes) => `(tactic| exact fun x hx => SepRG.mem_left_of_subset_inter ‹_› x hx)
macro_rules
  | `(tactic| sl_fixes) => `(tactic| exact fun x hx => SepRG.mem_right_of_subset_inter ‹_› x hx)
-- A part of a structure the environment fixes.
macro_rules
  | `(tactic| sl_fixes) => `(tactic| (apply SepRG.fixes_lensComp; sl_fixes))

theorem subset_lensFixed_of {σ a : Type} {l : LawfulLens σ a} {r : Set (σ × σ)}
    (h : ∀ x ∈ r, l.get x.2 = l.get x.1) : r ⊆ lensFixed l := h

/-- Close `MovesWithin B g` for `g` made of moves of lenses, or writes through setters, whose
footprints `B` is made of. -/
syntax "sl_moves" : tactic

/-- Close `MovesWithin B g` for `g` the moves of one lens or the writes through one setter,
solving `B`. -/
macro "sl_moves1" : tactic => `(tactic| first
  | exact SepRG.movesWithin_setterWrite _ _
  | exact SepRG.movesWithin_lensWrite _ _
  | exact SepRG.movesWithin_lensMoves _ _)

/-- Close `r' ⊆ r`, an environment within a callee's rely, from the hypothesis that it is within
the caller's. Libraries extend it with `macro_rules`. -/
syntax "sl_rely" : tactic

/-- Close `Local r A` for an assertion `A` a library defines, the environment fixing what it
describes. Libraries extend it with `macro_rules`. -/
syntax "sl_local_atom" : tactic

macro_rules | `(tactic| sl_local_atom) => `(tactic| fail)

/-- Close `Local r A` for `A` made of points-to on cells, or foci of setters, the environment
fixes, and pure facts. -/
macro "sl_local" : tactic => `(tactic| repeat (first
  | exact SepRG.local_emp
  | exact SepRG.local_pureA _
  | apply SepRG.local_sep
  | (apply SepRG.local_pt; sl_fixes)
  | (apply SepRG.local_pt_setter; sl_rely)
  | (apply SepRG.local_rest; sl_fixes)
  | sl_local_atom))

macro_rules
  | `(tactic| sl_rely) => `(tactic| first
      | exact ‹(_ : Set _) ⊆ _›
      | exact Set.Subset.trans ‹(_ : Set _) ⊆ _› Set.inter_subset_left
      | exact Set.Subset.trans ‹(_ : Set _) ⊆ _› Set.inter_subset_right
      | exact Set.Subset.trans ‹(_ : Set _) ⊆ _›
          (Set.inter_subset_left.trans Set.inter_subset_left)
      | exact Set.Subset.trans ‹(_ : Set _) ⊆ _›
          (Set.inter_subset_left.trans Set.inter_subset_right)
      | exact Set.Subset.trans ‹(_ : Set _) ⊆ _› (RGAlgebra.diagonal_subset _)
      -- A cell fixed, checked first by shape: elaborating the rule against another fails slowly.
      | (with_reducible refine Set.subset_union_right.trans (?_ : _ ⊆ SepRG.lensFixed _)
         first
           | exact SepRG.cell_moves_fixes ‹_›
           | exact SepRG.cell_moves_fixes (Ne.symm ‹_›))
      | (apply SepRG.subset_lensFixed_of; sl_fixes)
      | exact SepRG.lensMoves_subset_lensFixed (by first | exact fun _ _ _ => rfl | exact ‹_›) _
      | exact SepRG.diagonal_subset_setterFixed _
      | exact SepRG.setterWrite_subset_setterFixed ‹_›
      | exact SepRG.setterWrite_subset_setterFixed (SepAlg.LensRes.Independent.symm ‹_›)
      | exact Set.Subset.trans ‹(_ : Set _) ⊆ _› (SepRG.lensFixed_subset_setterFixed _)
      -- Moves within a footprint separate from the one owned: left alone.
      | exact (SepRG.movesWithin_outside (by sl_moves1) ‹_›).trans
          (SepRG.outside_basis_subset_setterFixed _)
      | exact (SepRG.movesWithin_outside (by sl_moves1) ‹_›).trans
          (SepRG.outside_basis_subset_lensFixed _)
      | exact SepRG.movesWithin_outside (by sl_moves1) ‹_›
      | exact (SepRG.movesWithin_outside' (by sl_moves1) ‹_›).trans
          (SepRG.outside_basis_subset_setterFixed _)
      | exact (SepRG.movesWithin_outside' (by sl_moves1) ‹_›).trans
          (SepRG.outside_basis_subset_lensFixed _)
      | exact SepRG.movesWithin_outside' (by sl_moves1) ‹_›
      | (apply Set.union_subset <;> sl_rely))

/-- Close `Footprint B A` for `A` made of points-to, pure facts and existentials, solving `B`. -/
macro "sl_footprint1" : tactic => `(tactic| repeat (first
  | exact SepRG.footprint_pt _ _
  | exact SepRG.footprint_rest _ _ _
  | apply SepRG.footprint_pureA_sep
  | apply SepRG.footprint_sep
  | (apply SepRG.footprint_iSup; intro)))

/-- Close `Footprint B A`, or the same for every result. A footprint asked for as a function
of a parameter, `B i`, is found first and then equated. -/
macro "sl_footprint" : tactic => `(tactic| first
  | (sl_footprint1; done)
  | (intro _; sl_footprint1; done)
  | (apply SepRG.footprint_of_eq; sl_footprint1; rfl)
  | (intro _; apply SepRG.footprint_of_eq; sl_footprint1; rfl))


macro_rules | `(tactic| sl_moves) => `(tactic| exact SepRG.movesWithin_lensMoves _ _)
macro_rules | `(tactic| sl_moves) => `(tactic| exact SepRG.movesWithin_setterWrite _ _)
macro_rules | `(tactic| sl_moves) => `(tactic| exact SepRG.movesWithin_lensWrite _ _)
macro_rules | `(tactic| sl_moves) => `(tactic| exact SepRG.movesWithin_diagonal)
macro_rules | `(tactic| sl_moves) => `(tactic| (apply SepRG.movesWithin_mul_right; sl_moves))
macro_rules | `(tactic| sl_moves) => `(tactic| (apply SepRG.movesWithin_mul_left; sl_moves))
macro_rules | `(tactic| sl_moves) => `(tactic| (apply SepRG.movesWithin_union <;> sl_moves))

/-- Close `Idem A` for `A` made of points-to, pure facts and existentials. -/
macro "sl_idem1" : tactic => `(tactic| repeat (first
  | exact SepRG.idem_pt _ _
  | exact SepRG.idem_rest _ _ _
  | exact SepRG.idem_pureA _
  | apply SepRG.idem_sep
  | (apply SepRG.idem_iSup; intro)))

/-- Close `Idem A`, or the same for every result. -/
macro "sl_idem" : tactic => `(tactic| first
  | (sl_idem1; done)
  | (intro _; sl_idem1; done))

/-- A pure fact of the postcondition: it holds, and the rest is entailed. -/
theorem le_pure_sep {σ : Type} {X Q G : Assertion (closedResource σ)} {φ : Prop}
    (e : Q = ⌜φ⌝ * G) (hφ : φ) (h : X ≤ G) : X ≤ Q := by
  rw [e, pureA_sep_of hφ]
  exact h

namespace SLVCGen

open Lean Meta Elab Tactic

/-- The conjuncts of a separating conjunction of assertions. -/
partial def sepAtoms (e : Expr) : MetaM (Array Expr) := do
  let e ← instantiateMVars e
  if e.isAppOfArity ``HMul.hMul 6 then
    if (← inferType e).isAppOf ``SepAlg.Assertion then
      return (← sepAtoms e.appFn!.appArg!) ++ (← sepAtoms e.appArg!)
  return #[e]

/-- The separating conjunction of `atoms`, `emp` if none. -/
def mkSep (ty : Expr) (atoms : Array Expr) : TacticM Expr := do
  match atoms.back? with
  | none => Term.elabTermEnsuringType (← `(SepAlg.emp)) ty
  | some last => atoms.pop.foldrM (fun x acc => mkAppM ``HMul.hMul #[x, acc]) last

/-- A proof of `X = A ∗ B` by associativity and commutativity. -/
def acEq (X A B : Expr) : TacticM (Option Expr) := do
  let target ← mkEq X (← mkAppM ``HMul.hMul #[A, B])
  for tac in [← `(tactic| ac_rfl), ← `(tactic| (simp only [SepAlg.sep_emp, SepAlg.emp_sep]; done)),
      ← `(tactic| (simp only [SepAlg.sep_emp, SepAlg.emp_sep]; ac_rfl))] do
    let saved ← saveState
    -- At a new depth: the proof rearranges, and assigns nothing outside.
    let r? ← try
        withNewMCtxDepth do
          let pf ← mkFreshExprMVar target
          let gs ← Tactic.run pf.mvarId! (evalTactic tac)
          if gs.isEmpty then return some (← instantiateMVars pf) else return none
      catch _ => pure none
    match r? with
    | some pf => return some pf
    | none => saved.restore
  return none

/-- `X` as `A ∗ F` for the first conjunct `A` of `X` satisfying `pick`: `A`, `F` and the proof. -/
def focusBy (X : Expr) (pick : Expr → MetaM Bool) : TacticM (Option (Expr × Expr × Expr)) := do
  let atoms ← sepAtoms X
  for h : i in [:atoms.size] do
    let atom := atoms[i]
    unless ← pick atom do continue
    let F ← mkSep (← inferType X) (atoms.eraseIdxIfInBounds i)
    if let some e ← acEq X atom F then return some (atom, F, e)
  return none

/-- The lens of `l.toLens`. -/
def lawful? (e : Expr) : Option Expr :=
  if e.isAppOfArity ``Optics.LawfulLens.toLens 3 then some e.appArg! else none

/-- The lens a read reads: `l.get`, possibly eta-expanded. -/
def readLens? (f : Expr) : Option Expr :=
  let f := f.eta
  if f.isAppOfArity ``Optics.Lens.get 3 then lawful? f.appArg! else none

/-- Run a tactic on the main goal, returning the goals it leaves. -/
def runTac (g : MVarId) (tac : TSyntax `tactic) : TacticM (List MVarId) := do
  if ← g.isAssigned then return []
  setGoals [g]
  evalTactic tac
  getGoals

/-- The frame: a hypothesis `StableFrame r R`, and `R`. -/
def frameHyp? : MetaM (Option (Expr × Expr)) := do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ty.isAppOf ``SepRG.StableFrame then return some (d.toExpr, ty.appArg!)
  return none

/-- Try to close a side condition: stability, without interference or from the frame and
local parts; the rely within the callee's, or within the environment keeping a frame;
guarantees. -/
partial def closeSide (g : MVarId) : TacticM (List MVarId) := g.withContext do
  if ← g.isAssigned then return []
  -- Within the environment keeping a frame: within its rely, and the frame stable.
  let t₀ := (← instantiateMVars (← g.getType)).consumeMData
  if (t₀.isAppOfArity ``HasSubset.Subset 4 || t₀.isAppOfArity ``LE.le 4) &&
      t₀.appArg!.consumeMData.isAppOfArity ``SepRG.frameRely 3 then
    let gs ← runTac g (← `(tactic| refine SepRG.subset_frameRely ?_ ?_))
    return ← gs.foldlM (fun acc g => return acc ++ (← closeSide g)) []
  -- A stable wand, or `⊤`, is a frame: matched by shape, since unifying can unfold far.
  if t₀.isAppOfArity ``SepRG.StableFrame 3 then
    let X := t₀.appArg!
    if X.isAppOf ``SepRG.stableWand then
      return ← runTac g (← `(tactic| exact SepRG.stableFrame_stableWand))
    if X.isAppOf ``Top.top then
      return ← runTac g (← `(tactic| exact SepRG.stableFrame_top))
  setGoals [g]
  evalTactic (← `(tactic| first
    | exact RGAlgebra.stable_diagonal _
    | exact SepRG.stable_of_subset_diagonal ‹_ ⊆ Set.diagonal _› _
    | exact SepRG.stableFrame_of_subset_diagonal subset_rfl
    | exact SepRG.stableFrame_of_subset_diagonal ‹_ ⊆ Set.diagonal _›
    | assumption
    | exact subset_rfl
    | exact Set.subset_univ _
    | exact Set.subset_union_left
    | exact Set.subset_union_right
    | (sl_rely; done)
    | (rg_side; done)
    | (sl_footprint; done)
    | (sl_idem; done)
    | exact SepRG.movesWithin_lensMoves _ _
    | (sl_moves; done)
    | skip))
  let [g] ← getGoals | return []
  let t ← instantiateMVars (← g.getType)
  -- What is pushed through a step: a local part and the frame.
  let some (hR, R) ← frameHyp? | return [g]
  let some X := (if t.isAppOf ``RGAlgebra.Stable then
      let p := t.appFn!.appArg!
      if p.isAppOf ``PointedResource.embed then some p.appArg! else none
    else if t.isAppOf ``SepRG.StableFrame then some t.appArg! else none) | return [g]
  if X == R then
    g.assign hR
    return []
  let some (_, A, _) ← focusBy X (fun a => return a == R) | return [g]
  -- The local part first, the frame last.
  let some e ← acEq X A R | return [g]
  let gs ← if t.isAppOf ``RGAlgebra.Stable then
      runTac g (← `(tactic| refine SepRG.stable_of_frame $(← Term.exprToSyntax hR)
        $(← Term.exprToSyntax e) ?_))
    else
      runTac g (← `(tactic| refine SepRG.stableFrame_sep $(← Term.exprToSyntax hR) ?_
        $(← Term.exprToSyntax e)))
  gs.foldlM (fun acc g => return acc ++ (← runTac g (← `(tactic| sl_local)))) []

/-- The family of a specification over what the program does not fix: its unassigned
arguments `ms`, as one parameter of a product type; and over the frame, the argument `frame`,
if given. -/
def familyOf (c : Expr) (args ms : Array Expr) (frame? : Option Expr := none) : MetaM Expr := do
  let close (i : Expr) : MetaM Expr := do
    match frame? with
    | none =>
      let body ← instantiateMVars (mkAppN c args)
      if body.hasExprMVar then failure
      mkLambdaFVars #[i] body
    | some frame =>
      withLocalDeclD `R (← instantiateMVars (← inferType frame)) fun R => do
        frame.mvarId!.assign R
        let body ← instantiateMVars (mkAppN c args)
        if body.hasExprMVar then failure
        mkLambdaFVars #[i, R] body
  if ms.isEmpty then
    return ← withLocalDeclD `i (mkConst ``Unit) close
  let tys ← ms.mapM fun m => do instantiateMVars (← inferType m)
  if tys.any (·.hasExprMVar) then failure
  let ι ← tys.pop.foldrM (fun t acc => mkAppM ``Prod #[t, acc]) tys.back!
  withLocalDeclD `i ι fun i => do
    let mut cur := i
    for k in [:ms.size] do
      let v ← if k + 1 == ms.size then pure cur else mkAppM ``Prod.fst #[cur]
      ms[k]!.mvarId!.assign v
      if k + 1 < ms.size then cur ← mkAppM ``Prod.snd #[cur]
    close i

end SLVCGen

open Lean Meta Elab Tactic in
/-- The bridge for `rg_vcgen`: a separation-logic specification of the program called, a family
of triples over frames, as a family over what the call does not fix and the frame, gives its
relational precondition (`SepRG.le_wp_of_frames`, `SepRG.le_wp_of_frames_const`). -/
elab_rules : tactic
  | `(tactic| rg_spec_bridge) => do
    let g ← getMainGoal
    g.withContext do
      let t := (← instantiateMVars (← g.getType)).consumeMData
      let (``LE.le, #[_, _, _, rhs]) := t.getAppFnArgs |
        throwError "rg_spec_bridge: not a precondition"
      unless rhs.isAppOf ``Comp.wp do throwError "rg_spec_bridge: not a precondition"
      let m := rhs.getArg! (rhs.getAppNumArgs - 2)
      -- The precondition's family, rely and guarantee are the postcondition's, and the call owes
      -- no step: so the precondition is the family's specification, `rgt` or `rgp`.
      let lhs := t.getArg! 2
      if lhs.isAppOfArity ``RGAlgebra.RGFamily.spec 10 then
        if let .lam _ _ body _ := (rhs.getArg! (rhs.getAppNumArgs - 1)).consumeMData then
          if body.isAppOfArity ``RGAlgebra.RGFamily.spec 10 then
            for k in [5, 7, 8] do
              let e := body.getArg! k
              unless e.hasLooseBVars do
                discard <| isDefEq (lhs.getArg! k) e
            let s := lhs.getArg! 6
            if (← instantiateMVars s).isMVar then
              discard <| isDefEq s (mkConst ``Bool.false)
      for thm in ← labelled `rg_spec do
        let saved ← saveState
        let r? ← observing? do
          let c ← mkConstWithFreshMVarLevels thm
          let (args, bis, ty) ← forallMetaTelescope (← inferType c)
          unless ty.isAppOf ``Comp.RGTriple do failure
          let tArgs := ty.getAppArgs
          unless ← withTransparency .instances (isDefEq tArgs[tArgs.size - 2]! m) do failure
          let pre ← instantiateMVars tArgs[tArgs.size - 3]!
          unless pre.isAppOf ``PointedResource.embed && pre.appArg!.isAppOfArity ``HMul.hMul 6 do
            failure
          let frame := pre.appArg!.appArg!
          unless frame.isMVar && args.contains frame do failure
          -- The member's rely: the environment keeping the frame, or one not depending on it.
          let rely ← instantiateMVars tArgs[tArgs.size - 5]!
          let keeps := rely.isAppOfArity ``SepRG.frameRely 3 && rely.appArg! == frame
          for a in args, bi in bis do
            if bi.isInstImplicit && !(← a.mvarId!.isAssigned) then
              if let some inst ← synthInstance? (← instantiateMVars (← inferType a)) then
                a.mvarId!.assign inst
          let ms ← args.filterM fun a => return a != frame && !(← a.mvarId!.isAssigned)
          return (← SLVCGen.familyOf c args ms frame, keeps)
        match r? with
        | some (h, keeps) =>
          let h ← Term.exprToSyntax h
          -- The goal's family: total or partial.
          let plain := if keeps then [``SepRG.le_wp_of_frames, ``SepRG.le_wp_of_frames_rgp]
            else [``SepRG.le_wp_of_frames_const, ``SepRG.le_wp_of_frames_const_rgp]
          let start ← saveState
          let mut left? : Option (List MVarId) := none
          for lem in plain do
            let s ← saveState
            try
              setGoals [g]
              evalTactic (← `(tactic| refine $(mkIdent lem) $h ?hr ?hg _))
              left? := some (← RGAlgebra.RGVCGen.trySides (← getGoals))
              break
            catch _ => s.restore
          let some left := left? | throwError "rg_spec_bridge: the specification does not fit"
          if left.isEmpty then
            setGoals []
            return
          -- The rely and guarantee not shown to fit from every state: from a phase they keep,
          -- the state in it before the call.
          let unconditional ← saveState
          unless keeps do
            for lem in [``SepRG.le_wp_of_frames_const_phase_rgp,
                ``SepRG.le_wp_of_frames_const_phase] do
              start.restore
              try
                setGoals [g]
                evalTactic (← `(tactic| refine $(mkIdent lem) (S := ?S) $h ?hS ?hr ?hg _))
                let mut rest := []
                let mut found := false
                for h' in ← getGoals do
                  if !found && (← RGAlgebra.RGVCGen.closeByPhase h') then found := true
                  else rest := rest ++ [h']
                rest ← rest.filterM fun h' => return !(← h'.isAssigned)
                unless found do failure
                setGoals (← RGAlgebra.RGVCGen.trySides rest)
                return
              catch _ => pure ()
          unconditional.restore
          setGoals left
          return
        | none => saved.restore
      throwError "rg_spec_bridge: no separation-logic specification of{indentExpr m}"

end SepRG
