module

public import WordRAM.Sep.TacticName
public meta import WordRAM.Sep.TacticName

/-!
# The tactics `sep_norm`, `sep_step` and `sep_run`

The dispatch on the first statement of an `SE` goal, with the helpers of
`WordRAM/Sep/TacticStep.lean`. The guide is in the header of `WordRAM/Sep/Tactic.lean`.
-/

public section

namespace WordRAM

namespace SepImpl

open Lean Meta Elab Tactic

/-- The result of a step: the goals that continue, or the reason why no step applies. -/
inductive StepOut where
  | goals (gs : List MVarId)
  | stuck (msg : MessageData)

/-- Prove a final entailment: clean it, run the entailment tactic, give the rest to the user.
If the entailment tactic leaves a value of a `⨆` open, the goal goes to the user as it is: the
atoms likely need a lemma first (`sep_apply`), and the value is then found by `sep_entail`. -/
meta def finalEnt (m : MVarId) : StepM Unit := do
  let m ← cleanGoal m
  let s ← (saveState : TacticM Tactic.SavedState)
  let gs ← entailGoal m
  for g in gs do
    unless ← g.withContext (isProp (← g.getType)) do
      (s.restore : TacticM Unit)
      pushUser [m]
      return
  pushUser gs

/-- The continuation of a step: remove the facts of the step and normalize. -/
meta def cont (P : Prep) (m : MVarId) : StepM (List MVarId) := do
  match ← normSE (← cleanup P m) with
  | some g => return [g]
  | none => return []

/-- The hypothesis `Meets w p f' S` for the procedure `f`. -/
meta def findMeets (f : Lean.Expr) : MetaM (Option (Lean.Expr × Lean.Expr × Lean.Expr)) := do
  for d in (← getLCtx).decls.toList.reverse do
    let some d := d | continue
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    unless t.isAppOfArity ``Meets 5 do continue
    let a := t.getAppArgs
    if ← isDefEq a[3]! f then return some (d.toExpr, a[0]!, a[4]!)
  return none

/-- The hypothesis `OMeets O w p f' S` for the oracle `O` and procedure `f`. -/
meta def findOMeets (O f : Lean.Expr) : MetaM (Option (Lean.Expr × Lean.Expr × Lean.Expr)) := do
  for d in (← getLCtx).decls.toList.reverse do
    let some d := d | continue
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    unless t.isAppOfArity ``OMeets 7 do continue
    let a := t.getAppArgs
    let s ← saveState
    if (← isDefEq a[5]! f) && (← isDefEq a[2]! O) then return some (d.toExpr, a[1]!, a[6]!)
    s.restore
  return none

/-- A value for a named value of a specification: a metavariable, or a tuple of them. -/
meta partial def mkVal (α : Lean.Expr) : MetaM Lean.Expr := do
  let α' ← whnfR α
  match_expr α' with
  | Prod a b => mkAppM ``Prod.mk #[← mkVal a, ← mkVal b]
  | _ => mkFreshExprMVar α

/-- The total size of a list of expressions. -/
meta def argsSizeOf (args : List Lean.Expr) : MetaM ℕ := do
  let mut n := 0
  for a in args do n := n + (← exprSize a)
  return n

/-- Intro a local named after register `r`. -/
meta def introReg (G : SEG) (r : ℕ) (m : MVarId) : MetaM (FVarId × MVarId) := m.withContext do
  let nm := (← getLCtx).getUnusedName (← regName G r)
  m.intro nm

/-- The values that the hypotheses of the context give to the unknowns of the pure goal `m`, by
unification at reducible transparency: `some h` if one hypothesis `h` matches, or several that
all give the same values to the unknowns `xs`; `none` if no hypothesis matches, or two give
different values. Nothing is assigned. -/
meta def uniqueHyp (m : MVarId) (xs : Lean.Expr) : MetaM (Option Lean.Expr) := m.withContext do
  let ty ← instantiateMVars (← m.getType)
  let mut found : Option (Lean.Expr × Lean.Expr) := none
  for d in (← getLCtx).decls.toList do
    let some d := d | continue
    if d.isImplementationDetail then continue
    unless ← isProp d.type do continue
    let s ← saveState
    let ok ← try withReducible (isDefEq ty d.type) catch _ => pure false
    let val ← instantiateMVars xs
    s.restore
    unless ok do continue
    match found with
    | none => found := some (d.toExpr, val)
    | some (_, v) => unless v == val do return none
  return found.map (·.1)

/-- The parts of the named value `x` of a call that the atoms did not fix, found from the
hypotheses: each pure goal of `gs` with unknowns is matched against the hypotheses (`uniqueHyp`).
The goals that are not plain arithmetic (a user predicate, such as `Limbs ?b xs`) are tried
first, the arithmetic ones (such as `1 ≤ ?b`) only when the others fix nothing, since many
hypotheses match those. This repeats while it fixes something. Then the goals whose unknowns are
now fixed go to the side condition discharger again. The result: the goals that are left. -/
meta def fillFromHyps (gs : List MVarId) (x : Lean.Expr) : StepM (List MVarId) := do
  let mut progress := true
  while progress && (← instantiateMVars x).hasExprMVar do
    progress := false
    for arith in [false, true] do
      for m in gs do
        if ← m.isAssigned then continue
        let ty ← instantiateMVars (← m.getType)
        unless ty.hasExprMVar do continue
        unless ← m.withContext (isProp ty) do continue
        if (← plainArithGoal ty) != arith then continue
        if let some h ← uniqueHyp m x then
          let ok ← m.withContext do
            if ← withReducible (isDefEq ty (← inferType h)) then
              m.assign h
              pure true
            else pure false
          if ok then progress := true
      if progress then break
  let mut out := []
  for m in gs do
    if ← m.isAssigned then continue
    let ty ← instantiateMVars (← m.getType)
    if !ty.hasExprMVar && (← m.withContext (isProp ty)) then
      if ← trySide m then continue
    out := out ++ [m]
  return out
where
  /-- Whether a goal is built from arithmetic only (see `plainArith`). -/
  plainArithGoal (t : Lean.Expr) : MetaM Bool := do
    let roots := [`Nat, `Int, `HAdd, `HSub, `HMul, `HDiv, `HMod, `HPow, `OfNat, `NatCast,
      `IntCast, `Neg, `LE, `LT, `List, `Eq, `Ne, `Not, `And, `Or, `True, `False]
    for c in t.getUsedConstants do
      if roots.contains c.getRoot || (← isInstance c) then continue
      return false
    return true

/-- The named value of a call given by the user (`sep_step from e`): `e` elaborated against the
type `α` of the value. Each `_` of `e` is an unknown, found as the other parts; an unknown of a
product type is split into its parts. -/
meta def userVal (stx : Syntax) (α : Lean.Expr) : TacticM Lean.Expr := do
  let e ← Term.withoutErrToSorry do
    let e ← Term.elabTermEnsuringType stx α
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e
  for m in (← getMVars e) do
    if ← m.isAssigned then continue
    let ty ← instantiateMVars (← m.getType)
    if (← whnfR ty).isAppOf ``Prod then m.assign (← mkVal ty)
  instantiateMVars e

/-- The step of a call `r := f(args)` followed by `t?`. The named value of the callee's
specification is `xStx` if it is given (with `_` for the parts to find). -/
meta def stepCall (g : MVarId) (r f args : Lean.Expr) (t? : Option Lean.Expr)
    (xStx : Option Syntax := none) : StepM StepOut := g.withContext do
  let some G0 ← getSEG? g | return .stuck m!"sep_step: not an `SE` goal"
  let some (hf, α, _) ← (match G0.oracle with
      | some (_, O, _) => findOMeets O f
      | none => findMeets f) |
    return .stuck (if G0.isOracle then
        m!"sep_step: no hypothesis `OMeets _ _ _ {f} _` for the called procedure"
      else
        m!"sep_step: no hypothesis `Meets _ _ {f} _` for the called procedure")
  let rN ← natOf r
  let g ← ensureLen g (rN + 1)
  let some argsL ← reduceList? args | return .stuck m!"sep_step: the arguments are not a list"
  let P ← prepare g argsL
  P.g.withContext do
  let some G ← getSEG? P.g | return .stuck m!"sep_step: not an `SE` goal"
  let (vs, hargs) ← evalArgsE P.ctx argsL
  let k := (← argsSizeOf argsL) + (if t?.isSome then 2 else 1)
  let n ← intLit k
  let x ← match xStx with
    | some s => userVal s α
    | none => mkVal α
  let c₁ ← mkFreshExprMVar (mkConst ``Int)
  let Hs₁ ← mkFreshExprMVar (← mkAppM ``List #[assnTy])
  let hr ← mkDecideProof (← mkAppM ``LT.lt #[r, ← mkAppM ``List.length #[G.l]])
  let fixed := [(`hf, hf), (`x, x), (`vs, vs), (`c₁, c₁), (`Hs₁, Hs₁), (`n, n)]
  let lem := G.lem (if t?.isSome then "call_seq" else "call")
  let find ← applyWith P.g lem fixed
  premAssign (← find `hargs) hargs
  premAssign (← find `hr) hr
  premAssign (← find `hn) (← mkEqRefl n)
  let hle ← premGoal (← find `hle)
  let left ← entailGoal hle
  -- the parts of the value that no atom fixed, from the hypotheses
  let left ← if (← instantiateMVars x).hasExprMVar then fillFromHyps left x else pure left
  let x' ← instantiateMVars x
  if x'.hasExprMVar then
    throwError "sep_step: the call does not fix the named value of the specification{indentExpr x'}\n\
      Give it, or its unknown parts, with `sep_step from e` (`_` for a part to find)."
  pushUser left
  if t?.isSome then
    let m ← premGoal (← find `h)
    let m ← cleanup P m
    -- the post may substitute only the locals that it makes, from the result on
    let minIdx := (← m.getDecl).lctx.decls.size
    let (rv, m) ← introReg G rN m
    let rName ← m.withContext do rv.getUserName
    let (dsName?, m) ← if G.isOracle then
        let (dsv, m) ← m.intro ((← m.getDecl).lctx.getUnusedName `ds)
        let nm ← m.withContext do dsv.getUserName
        pure (some nm, m)
      else pure (none, m)
    match ← normSE m minIdx with
    | some g =>
      let g ← match dsName? with
        | some nm => g.withContext do
          match (← getLCtx).findFromUserName? nm with
          | some d => substLocal g d.fvarId
          | none => pure g
        | none => pure g
      let g ← g.withContext do
        match (← getLCtx).findFromUserName? rName with
        | some d => substLocal g d.fvarId
        | none => pure g
      return .goals [← nameValue g rN]
    | none => return .goals []
  else
    let m ← premGoal (← find `hQ)
    let (_, m) ← introReg G rN m
    let m ← if G.isOracle then
        pure (← m.intro ((← m.getDecl).lctx.getUnusedName `ds)).2
      else pure m
    finalEnt m
    return .goals []

/-- One step on an `SE` goal. `xStx` is the named value of a call (`sep_step from e`). -/
meta partial def stepSE (g : MVarId) (xStx : Option Syntax := none) : StepM StepOut := do
  let some g ← normSE g | return .goals []
  g.withContext do
  let some G ← getSEG? g | return .stuck m!"sep_step: not an `SE` goal"
  let s ← whnfHead isStmtHead G.s
  let (first, t?) ← match s.getAppFnArgs with
    | (``Stmt.seq, #[a, t]) => pure (← whnfHead isStmtHead a, some t)
    | _ => pure (s, none)
  let s' ← match t? with
    | some t => mkAppM ``Stmt.seq #[first, t]
    | none => pure first
  let g ← if s' == G.s then pure g else g.replaceTargetDefEq { G with s := s' }.expr
  let G := { G with s := s' }
  let seqd := t?.isSome
  let extra := if seqd then 2 else 1
  let tFix := match t? with | some t => [(`t, t)] | none => []
  if xStx.isSome && !first.isAppOfArity ``Stmt.call 3 then
    throwError "sep_step: `from` gives the value of a call, but the first statement is not a \
      call{indentExpr first}"
  match first.getAppFnArgs with
  | (``Stmt.nop, _) =>
    let n ← intLit extra
    let (c', hc) ← poolSub G.c extra
    let find ← applyWith g (G.lem (if seqd then "nop_seq" else "nop"))
      ([(`n, n), (`c', c')] ++ tFix)
    premAssign (← find `hn) (← mkEqRefl n)
    premAssign (← find `hc) hc
    if seqd then
      match ← normSE (← premGoal (← find `h) (some { G with c := c', s := t?.get! }.expr)) with
      | some g => return .goals [g]
      | none => return .goals []
    finalEnt (← premGoal (← find `hQ))
    return .goals []
  | (``Stmt.assign, #[r, e]) =>
    let rN ← natOf r
    let g ← ensureLen g (rN + 1)
    let P ← prepare g [e]
    P.g.withContext do
    let some G ← getSEG? P.g | return .stuck m!"sep_step: not an `SE` goal"
    let ve ← evalE P.ctx e
    let k := (← exprSize e) + extra
    let n ← intLit k
    let (c', hc) ← poolSub G.c k
    let some regs ← reduceList? G.l | return .stuck m!"sep_step: no register list"
    let l' ← mkListLit natTy (regs.set rN ve.v)
    let hr ← mkDecideProof (← mkAppM ``LT.lt #[r, ← mkAppM ``List.length #[G.l]])
    let find ← applyWith P.g (G.lem (if seqd then "assign_seq" else "assign"))
      ([(`r, r), (`e, e), (`v, ve.v), (`l', l'), (`n, n), (`c', c')] ++ tFix)
    premAssign (← find `he) ve.pf
    premAssign (← find `hr) hr
    premAssign (← find `hl) (← mkEqRefl l')
    premAssign (← find `hn) (← mkEqRefl n)
    premAssign (← find `hc) hc
    if seqd then
      let m ← premGoal (← find `h) (some { G with l := l', c := c', s := t?.get! }.expr)
      match ← normSE (← cleanup P m) with
      | some g => return .goals [← nameValue g rN]
      | none => return .goals []
    finalEnt (← premGoal (← find `hQ))
    return .goals []
  | (``Stmt.store, #[a, e]) =>
    let P ← prepare g [a, e] (some a)
    P.g.withContext do
    let va ← evalE P.ctx a
    let ve ← evalE P.ctx e
    let some cell := P.ctx.cells.find? (·.x == va.v) |
      return .stuck m!"sep_step: no owned atom has the cell at{indentExpr va.v}"
    let k := (← exprSize a) + (← exprSize e) + extra
    let n ← intLit k
    let (c', hc) ← poolSub G.c k
    let atoms := P.ctx.atoms
    let pre := atoms.take cell.idx
    let post := atoms.drop (cell.idx + 1)
    let newA ← clean (cell.upd.beta #[ve.v]).headBeta
    let find ← applyWith P.g (G.lem (if seqd then "store_seq" else "store"))
      ([(`a, a), (`e, e), (`pre, ← atomsLit pre), (`post, ← atomsLit post), (`A, cell.A),
        (`x, cell.x), (`v₀, cell.v), (`v, ve.v), (`upd, cell.upd), (`n, n), (`c', c')] ++ tFix)
    premAssign (← find `hA) cell.pf
    premAssign (← find `ha) va.pf
    premAssign (← find `he) ve.pf
    premAssign (← find `hn) (← mkEqRefl n)
    premAssign (← find `hc) hc
    let Hs' ← atomsLit (pre ++ newA :: post)
    if seqd then
      let m ← premGoal (← find `h) (some { G with c := c', Hs := Hs', s := t?.get! }.expr)
      return .goals (← cont P m)
    finalEnt (← premGoal (← find `hQ))
    return .goals []
  | (``Stmt.rand, #[r]) =>
    let rN ← natOf r
    let g ← ensureLen g (rN + 1)
    g.withContext do
    let some G ← getSEG? g | return .stuck m!"sep_step: not an `SE` goal"
    let n ← intLit extra
    let (c', hc) ← poolSub G.c extra
    let hr ← mkDecideProof (← mkAppM ``LT.lt #[r, ← mkAppM ``List.length #[G.l]])
    let find ← applyWith g (G.lem (if seqd then "rand_seq" else "rand"))
      ([(`r, r), (`n, n), (`c', c')] ++ tFix)
    premAssign (← find `hr) hr
    premAssign (← find `hn) (← mkEqRefl n)
    premAssign (← find `hc) hc
    let nm := (← getLCtx).getUnusedName (← regName G rN)
    let m ← premGoal (← find (if seqd then `h else `hQ))
    let (_, m) ← m.intro nm
    let (_, m) ← m.intro (Name.mkSimple ("h" ++ nm.toString))
    if seqd then
      match ← normSE m with
      | some g => return .goals [g]
      | none => return .goals []
    finalEnt m
    return .goals []
  | (``Stmt.ret, #[e]) =>
    let P ← prepare g [e]
    P.g.withContext do
    let ve ← evalE P.ctx e
    let k := (← exprSize e) + extra
    let n ← intLit k
    let (c', hc) ← poolSub G.c k
    let find ← applyWith P.g (G.lem (if seqd then "ret_seq" else "ret"))
      ([(`e, e), (`v, ve.v), (`n, n), (`c', c')] ++ tFix)
    premAssign (← find `he) ve.pf
    premAssign (← find `hn) (← mkEqRefl n)
    premAssign (← find `hc) hc
    finalEnt (← premGoal (← find `hQ))
    return .goals []
  | (``Stmt.cond, #[e, s₁, s₂]) =>
    let P ← prepare g [e]
    P.g.withContext do
    let ve ← evalE P.ctx e
    let k := (← exprSize e) + 1
    let n ← intLit k
    let (c', hc) ← poolSub G.c k
    let find ← applyWith P.g (G.lem (if seqd then "cond_seq" else "cond"))
      ([(`e, e), (`s₁, s₁), (`s₂, s₂), (`v, ve.v), (`n, n), (`c', c')] ++ tFix)
    premAssign (← find `he) ve.pf
    premAssign (← find `hn) (← mkEqRefl n)
    premAssign (← find `hc) hc
    let mut out := []
    for nm in [`h₁, `h₂] do
      let m ← premGoal (← find nm)
      let m ← cleanup P m
      let m ← introTest m
      if ← tryContra m then continue
      if let some m ← normSE m then out := out ++ [m]
    return .goals out
  | (``Stmt.call, #[r, f, args]) => stepCall g r f args t? xStx
  | (``Stmt.seq, #[_, _]) =>
    let (c', hc) ← poolSub G.c 1
    let find ← applyWith g (G.lem "seq_assoc") [(`c', c')]
    premAssign (← find `hc) hc
    let m ← premGoal (← find `h)
    return .goals [← tidySE m]
  | (``Stmt.loop, _) => return .stuck m!"sep_step: a `while` loop; use `sep_while`"
  | (``forRange, _) => return .stuck m!"sep_step: a counter loop; use `sep_for`"
  | _ => return .stuck m!"sep_step: unknown statement{indentExpr first}"

/-- Step every goal of `gs` while a step applies. The result: the goals that are left. -/
meta partial def runAll (gs : List MVarId) : StepM (List MVarId) := do
  let mut out := []
  for g in gs do
    if ← g.isAssigned then continue
    match ← getSEG? g with
    | none => out := out ++ [g]
    | some _ =>
      let s ← (saveState : TacticM Tactic.SavedState)
      let u := (← get).user
      match ← stepSE g with
      | .goals gs' => out := out ++ (← runAll gs')
      | .stuck _ =>
        (s.restore : TacticM Unit)
        modify fun st => { st with user := u }
        match ← normSE g with
        | some g' => out := out ++ [g']
        | none => pure ()
  return out

end SepImpl

open Lean Elab Tactic SepImpl in
/-- Put the atoms of an `SE` goal in normal form. -/
elab "sep_norm" : tactic => do
  let g ← getMainGoal
  match ← normSE g with
  | some g => replaceMainGoal [g]
  | none => replaceMainGoal []

open Lean Elab Tactic SepImpl in
/-- Execute the first statement of an `SE` goal. For a call, `sep_step from e` gives the named
value of the callee's specification (or some parts of it, with `_` for the parts to find).
`sep_step with n₁ n₂ …` names the facts that the step adds (such as the facts of the post of a
call), in the order of the context; `_` keeps the free name. -/
syntax "sep_step" (" from " term:max)? (" with" (ppSpace colGt binderIdent)+)? : tactic

open Lean Elab Tactic SepImpl in
elab_rules : tactic
  | `(tactic| sep_step $[from $x]? $[with $ns*]?) => do
  let g ← getMainGoal
  let old ← localIds g
  let (out, st) ← (stepSE g (x.map (·.raw))).run {}
  match out with
  | .goals gs =>
    let gs ← gs.mapM fun m => renameFacts m old (ns.getD #[]) "sep_step"
    replaceMainGoal (gs ++ st.user.toList)
  | .stuck msg => throwError msg

open Lean Elab Tactic SepImpl in
/-- Execute statements while a step applies, in every goal that it makes. It stops at loops. -/
elab "sep_run" : tactic => do
  let g ← getMainGoal
  let (out, st) ← (runAll [g]).run {}
  replaceMainGoal (out ++ st.user.toList)

end WordRAM
