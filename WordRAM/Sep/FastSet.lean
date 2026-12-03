module

public import Mathlib.Tactic.Set
public meta import Mathlib.Tactic.Set
public meta import Lean

/-!
# A faster `set`

Mathlib's `set a := t` adds `a : T := t` to the context, then runs
`try rewrite [show t = a from rfl] at *`. That elaborates the equation and runs `rewrite` once
for every local of the context, which is slow in the large contexts of proofs about programs.

This file does the same replacement directly: the target and the type of each local that has
an occurrence of `t` (as `rewrite` finds them: a local `x` as a term, another value up to
reducible unfolding) become the same terms with `a` for `t`. These are equal to the original ones by
unfolding `a`, so no equation is needed. The locals are processed as `rewrite … at *` processes
them (the target first, then the locals from the last to the first), and each changed local
moves after `a`, as it does there. A value with metavariables goes to Mathlib's `set`.
-/

public meta section

namespace WordRAM.FastSet

open Lean Elab Tactic Meta

/-- Replace the local `x` by the local `a` in the target of `g` and in the types of its locals,
in the order and the places of `rewrite [show x = a from rfl] at *`. -/
def replaceEverywhere (g : MVarId) (x a : FVarId) : MetaM MVarId := g.withContext do
  let xE := mkFVar x
  let aE := mkFVar a
  let mut g := g
  let t ← instantiateMVars (← g.getType)
  if t.containsFVar x then
    g ← g.replaceTargetDefEq (t.replaceFVar xE aE)
  let ids ← g.withContext do return (← getLCtx).getFVarIds
  for f in ids.reverse do
    if f == a then continue
    let some d := (← g.getDecl).lctx.find? f | continue
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless ty.containsFVar x do continue
    g ← g.withContext do
      return (← g.replaceLocalDecl f (ty.replaceFVar xE aE) (← mkEqRefl ty)).mvarId
  return g

/-- Replace the occurrences of `v` (up to reducible unfolding, as `kabstract` finds them for
`rewrite`) by the local `a` in the target of `g` and in the types of its locals, in the order and
the places of `rewrite [show v = a from rfl] at *`. -/
def replaceEverywhereAbst (g : MVarId) (v : Expr) (a : FVarId) : MetaM MVarId := g.withContext do
  let aE := mkFVar a
  let vTy ← inferType v
  let abst (t : Expr) : MetaM (Option Expr) := do
    let t ← instantiateMVars t
    let r ← withTransparency .reducible (kabstract t v)
    unless r.hasLooseBVars do return none
    -- as `rewrite`: no change where the abstracted term does not type-check (a term whose type
    -- has `v`, such as `i : Fin v`, stays as it is)
    try check (mkLambda `_a .default vTy r) catch _ => return none
    return some (r.instantiate1 aE)
  let mut g := g
  if let some t' ← abst (← g.getType) then
    g ← g.replaceTargetDefEq t'
  let ids ← g.withContext do return (← getLCtx).getFVarIds
  for f in ids.reverse do
    if f == a then continue
    let some d := (← g.getDecl).lctx.find? f | continue
    if d.isImplementationDetail then continue
    let some ty' ← g.withContext (abst d.type) | continue
    g ← g.withContext do
      return (← g.replaceLocalDecl f ty' (← mkEqRefl (← instantiateMVars d.type))).mvarId
  return g

/-- Faster `set` for large contexts. It defines the local and replaces occurrences of the value
directly in the target and hypotheses (instead of running `rewrite ... at *`), falling back to
Mathlib's `set` when `!` is given or the value has metavariables. It proves the same goals as
`set`, faster on large contexts. -/
syntax (name := wr_set) "wr_set" "!"? Mathlib.Tactic.setArgsRest : tactic

@[tactic_alt wr_set]
macro "wr_set!" rest:Mathlib.Tactic.setArgsRest : tactic =>
  `(tactic| wr_set ! $rest:setArgsRest)

@[tactic wr_set]
def evalSetFast : Tactic
  | `(tactic| wr_set%$tk $[!%$rw]? $rest:setArgsRest) => withMainContext do
    let fallback : TacticM Unit := do
      let std ← if rw.isSome then `(tactic| set%$tk ! $rest:setArgsRest)
        else `(tactic| set%$tk $rest:setArgsRest)
      evalTactic std
    if rw.isSome then
      fallback
      return
    match rest with
    | `(Mathlib.Tactic.setArgsRest| $a:binderIdent $[: $ty:term]? :=
        $val:term $[with $[←%$rev]? $h:binderIdent]?) =>
      let s ← saveState
      let a ← match a with
        | `(binderIdent| $a:ident) => `(ident| $a)
        | _ => `(ident| a)
      let h ← h.mapM fun h => match h with
        | `(binderIdent| $h:ident) => `(ident| $h)
        | _ => `(ident| h)
      let (ty, vale) ← match ty with
        | some ty =>
          let ty ← Term.elabType ty
          pure (ty, ← elabTermEnsuringType val ty)
        | none =>
          let val ← elabTerm val none
          pure (← inferType val, val)
      let vale ← instantiateMVars vale
      let general := !vale.isFVar
      if general && (vale.hasMVar || vale.getAppFn.isMVar) then
        s.restore
        fallback
        return
      let fvar ← liftMetaTacticAux fun goal => do
        let (fvar, goal) ← (← goal.define a.getId ty vale).intro1P
        pure (fvar, [goal])
      withMainContext <|
        Term.addTermInfo' (isBinder := true) a (mkFVar fvar)
      if general then
        liftMetaTactic1 fun g => some <$> replaceEverywhereAbst g vale fvar
      else
        liftMetaTactic1 fun g => some <$> replaceEverywhere g vale.fvarId! fvar
      match h, rev with
      | some h, some none =>
        evalTactic (← `(tactic| have%$tk
          $h : $a = ($(← Term.exprToSyntax vale) : $(← Term.exprToSyntax ty)) := rfl))
      | some h, some (some _) =>
        evalTactic (← `(tactic| have%$tk
          $h : ($(← Term.exprToSyntax vale) : $(← Term.exprToSyntax ty)) = $a := rfl))
      | _, _ => pure ()
    | _ => fallback
  | _ => throwUnsupportedSyntax

end WordRAM.FastSet
