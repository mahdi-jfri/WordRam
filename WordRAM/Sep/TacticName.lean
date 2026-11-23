module

public import WordRAM.Sep.TacticStep
public meta import WordRAM.Sep.TacticStep

/-!
# Named values and tests

The part of a step of `WordRAM/Sep/TacticStep.lean` that names values and handles tests: a value
that is not small gets a local named after its register, with an equation (`nameValue`); a
test of an `if` or a loop comes in as a hypothesis (`introTest`); and an equation of a new
local is substituted (`substLocal`, `substLast`). `tryContra` closes a branch whose test
contradicts the context.
-/

@[expose] public section

open WordRAM.Sep

namespace WordRAM

namespace SepImpl

open Lean Meta Elab Tactic

/-! ### Named values and tests -/

/-- A value is small if it is a local, a numeral, a closed term, or one operation on such. -/
meta def isSmall (e : Lean.Expr) : MetaM Bool := do
  let e ← instantiateMVars e
  if e.isFVar || !e.hasFVar then return true
  if e.isApp then
    for a in e.getAppArgs do
      unless a.isFVar || !a.hasFVar || (← isProof a) do return false
    return true
  return false

/-- If register `r` of the goal holds a value that is not small, replace it by a new local named
after the register, with an equation. -/
meta def nameValue (g : MVarId) (r : ℕ) : MetaM MVarId := g.withContext do
  let some G ← getSEG? g | return g
  let some regs ← reduceList? G.l | return g
  let some v := regs[r]? | return g
  if ← isSmall v then return g
  let nm ← regName G r
  let nm := (← getLCtx).getUnusedName nm
  let goalAt (m : Lean.Expr) : MetaM Lean.Expr := do
    return { G with l := ← mkListLit natTy (regs.set r m) }.expr
  let F ← withLocalDeclD nm natTy fun m => do mkLambdaFVars #[m] (← goalAt m)
  let ty ← withLocalDeclD nm natTy fun m => do
    mkForallFVars #[m] (← mkArrow (← mkEq m v) (← goalAt m))
  let h ← mkFreshExprSyntheticOpaqueMVar ty
  g.assign (← mkAppOptM ``SE.name_val #[v, F, h])
  let hn := (← getLCtx).getUnusedName (Name.mkSimple ("h" ++ nm.toString))
  let (_, g1) ← h.mvarId!.intro nm
  let (_, g2) ← g1.intro hn
  -- reuse the plain names if the old locals of these names are an old value of this register
  -- (a local `x : ℕ` with its equation `hx : x = …`) and are no longer used; a hypothesis or a
  -- variable of the user is never cleared or renamed
  let base ← regName G r
  let hbase := Name.mkSimple ("h" ++ base.toString)
  if nm == base then return g2
  g2.withContext do
  let lctx ← getLCtx
  let some dOld := lctx.findFromUserName? base | return g2
  let some dH := lctx.findFromUserName? hbase | return g2
  unless dOld.type.isConstOf ``Nat do return g2
  let some (_, lhs, _) := (← instantiateMVars dH.type).eq? | return g2
  unless lhs == mkFVar dOld.fvarId do return g2
  -- if the old value is still used (in the goal or in another hypothesis), keep its equation:
  -- no fact about a value in use is lost
  let old := dOld.fvarId
  if (← instantiateMVars (← g2.getType)).containsFVar old then return g2
  for d in lctx do
    if d.fvarId != dH.fvarId && d.fvarId != old then
      if (← instantiateMVars d.type).containsFVar old then return g2
      if let some v := d.value? then
        if (← instantiateMVars v).containsFVar old then return g2
  let g3 ← g2.tryClear dH.fvarId
  if (← g3.getDecl).lctx.contains dH.fvarId then return g2
  let g3 ← g3.withContext do
    let some dHn := (← getLCtx).findFromUserName? hn | return g3
    g3.rename dHn.fvarId hbase
  let g4 ← g3.tryClear dOld.fvarId
  if (← g4.getDecl).lctx.contains dOld.fvarId then return g3
  g4.withContext do
  let some dNew := (← getLCtx).findFromUserName? nm | return g4
  g4.rename dNew.fvarId base

/-- Introduce the test of a branch as `hcond`, in the simple form of `x < y` or `x = y`. -/
meta def introTest (g : MVarId) : MetaM MVarId := do
  let nm := (← g.getDecl).lctx.getUnusedName `hcond
  let (h, g) ← g.intro nm
  g.withContext do
  let ty ← instantiateMVars (← h.getType)
  let (v, ne) ← match ty.not? with
    | some t => pure (t.eq?.map (·.2.1), true)
    | none =>
      if ty.isAppOfArity ``Ne 3 then pure (some (ty.getArg! 1), true)
      else pure (ty.eq?.map (·.2.1), false)
  let some v := v | return g
  unless v.isAppOfArity ``ite 5 do return g
  let cnd := v.getArg! 1
  let lem ← if let some (_, x, y) := cnd.eq? then
      pure (some (if ne then ``test_eq_ne else ``test_eq_eq, x, y))
    else if cnd.isAppOfArity ``LT.lt 4 then
      pure (some (if ne then ``test_lt_ne else ``test_lt_eq, cnd.getArg! 2, cnd.getArg! 3))
    else pure none
  let some (lem, x, y) := lem | return g
  try
    let iff ← mkAppM lem #[x, y]
    let pf ← mkAppM ``Iff.mp #[iff, mkFVar h]
    let g' ← (← g.assert nm (← inferType pf) pf).tryClear h
    return (← g'.intro nm).2
  catch _ => return g

/-- Substitute the local `x` by the hypothesis `h : x = e` or `h : e = x` (with `x` not in `e`)
of the context of `g`, the first one there is. -/
meta def substLocal (g : MVarId) (x : FVarId) : MetaM MVarId := g.withContext do
  unless (← getLCtx).contains x do return g
  for d in ← getLCtx do
    if d.isImplementationDetail || d.fvarId == x then continue
    let some (_, a, b) := (← instantiateMVars d.type).eq? | continue
    if a == mkFVar x && !(← exprDependsOn b x) then
      try return (← substCore g d.fvarId (symm := false)).2 catch _ => pure ()
    if b == mkFVar x && !(← exprDependsOn a x) then
      try return (← substCore g d.fvarId (symm := true)).2 catch _ => pure ()
  return g

/-- Substitute the last hypothesis of `g`, if it is `x = e` or `e = x` for a local `x` made at
the index `minIdx` or later. -/
meta def substLast (g : MVarId) (minIdx : ℕ) : MetaM MVarId := g.withContext do
  let some d := (← getLCtx).lastDecl | return g
  let some (_, a, b) := (← instantiateMVars d.type).eq? | return g
  for (x, e, symm) in [(a, b, false), (b, a, true)] do
    if ← isNewLocal minIdx x then
      unless ← exprDependsOn e x.fvarId! do
        try return (← substCore g d.fvarId (symm := symm)).2 catch _ => pure ()
  return g

/-- Close a goal whose context is contradictory, by `omega`. -/
meta def tryContra (g : MVarId) : TacticM Bool := do
  runTac g (← `(tactic| (exfalso; sep_omega)))

end SepImpl

end WordRAM
