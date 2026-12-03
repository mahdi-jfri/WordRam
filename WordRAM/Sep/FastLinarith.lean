module

public import Mathlib.Tactic.Linarith
public meta import Mathlib.Tactic.Linarith
public meta import Lean
public import WordRAM.Sep.FastOmega

/-!
# `linarith` and `nlinarith` on the facts linked to the goal, first

Without `only`, `linarith` uses every fact of the context. In the large contexts of proofs about
programs, most facts are about other quantities, and `linarith` still parses them, sorts them by
type, and runs its search on each type. The tactic `nlinarith` also multiplies every pair of facts, so its
cost grows with the square of the number of facts.

This file first runs `linarith only` on the facts linked to the goal: those that share an atom
with the goal, or with a fact so linked. If that fails, the full tactic runs, so no goal that
`linarith` proves is lost. An atom of many facts does not link them, since through it every fact
would be linked.
-/

public meta section

namespace WordRAM.FastLinarith

open Lean Elab Tactic Meta Mathlib.Tactic

/-- The atoms of `e` for `linarith`: its maximal subterms that are not sums, differences,
products, quotients, powers by numerals, negations, inverses, casts, numerals or
comparisons. -/
partial def linAtoms (e : Expr) (acc : Array Expr) : Array Expr :=
  let e := e.consumeMData
  let add (acc : Array Expr) (t : Expr) := if acc.contains t then acc else acc.push t
  let isNum (t : Expr) := t.isAppOfArity ``OfNat.ofNat 3 || t.isRawNatLit ||
    t.isAppOfArity ``OfScientific.ofScientific 5
  if e.isAppOfArity ``And 2 || e.isAppOfArity ``Or 2 || e.isAppOfArity ``Iff 2 then
    linAtoms e.appArg! (linAtoms e.appFn!.appArg! acc)
  else if e.isAppOfArity ``Not 1 then linAtoms e.appArg! acc
  else if e.isAppOfArity ``Eq 3 || e.isAppOfArity ``Ne 3 then
    linAtoms (e.getArg! 2) (linAtoms (e.getArg! 1) acc)
  else if e.isAppOfArity ``LE.le 4 || e.isAppOfArity ``LT.lt 4 || e.isAppOfArity ``GE.ge 4 ||
      e.isAppOfArity ``GT.gt 4 then
    linAtoms (e.getArg! 3) (linAtoms (e.getArg! 2) acc)
  else if e.isAppOfArity ``HAdd.hAdd 6 || e.isAppOfArity ``HSub.hSub 6 ||
      e.isAppOfArity ``HMul.hMul 6 || e.isAppOfArity ``HDiv.hDiv 6 then
    linAtoms (e.getArg! 5) (linAtoms (e.getArg! 4) acc)
  else if e.isAppOfArity ``HPow.hPow 6 then
    if isNum (e.getArg! 5) then linAtoms (e.getArg! 4) acc else add acc e
  else if e.isAppOfArity ``Neg.neg 3 || e.isAppOfArity ``Inv.inv 3 ||
      e.isAppOfArity ``Nat.cast 3 || e.isAppOfArity ``Int.cast 3 ||
      e.isAppOfArity ``Rat.cast 3 || e.isAppOfArity ``Nat.succ 1 then
    linAtoms e.appArg! acc
  else if isNum e || e.isConstOf ``True || e.isConstOf ``False then acc
  else add acc e

/-- Whether `linarith` can use a fact of type `e`: a comparison, the negation of one, or a
conjunction of such facts. -/
partial def isLinFact (e : Expr) : Bool :=
  let e := e.consumeMData
  e.isAppOfArity ``Eq 3 || e.isAppOfArity ``LE.le 4 || e.isAppOfArity ``LT.lt 4 ||
    e.isAppOfArity ``GE.ge 4 || e.isAppOfArity ``GT.gt 4 ||
    (e.isAppOfArity ``Not 1 && isLinFact e.appArg!) ||
    (e.isAppOfArity ``And 2 && (isLinFact e.appFn!.appArg! || isLinFact e.appArg!))

/-- The facts among `facts` (with their types) linked to the atoms `seed`. A fact is linked when
it shares an atom with `seed`, or with a linked fact. An atom of more than `hub` facts does not
link facts, but an atom of `seed` links the facts that have it when it is in at most `super`
facts. A fact all of whose atoms are such hub atoms is linked when all of them are linked. -/
def linked (facts : Array (Expr × Expr)) (seed : Array Expr) (hub : Nat := 5)
    (super : Nat := 12) : Array Expr := Id.run do
  let infos := facts.map fun (h, ty) => (h, linAtoms ty #[])
  let mut cnt : Std.HashMap Expr Nat := {}
  for (_, as) in infos do
    for a in as do cnt := cnt.insert a (cnt.getD a 0 + 1)
  let mut rel : Std.HashSet Expr := {}
  for a in seed do rel := rel.insert a
  let mut keep : Array Bool := infos.map fun (_, as) => as.isEmpty
  let mut changed := true
  while changed do
    changed := false
    for i in [:infos.size] do
      if keep[i]! then continue
      let as := infos[i]!.2
      let nonhub := as.filter fun a => cnt.getD a 0 ≤ hub
      let viaSeed := as.any fun a => seed.contains a && cnt.getD a 0 ≤ super
      let ok := viaSeed || (if nonhub.isEmpty then as.all rel.contains else nonhub.any rel.contains)
      if ok then
        keep := keep.set! i true
        changed := true
        for a in nonhub do rel := rel.insert a
  let mut out : Array Expr := #[]
  for i in [:infos.size] do
    if keep[i]! then out := out.push infos[i]!.1
  return out

/-- Run `linarith only` (with the `nlinarith` products when `nl`) on the facts linked to the goal
and the terms `args`. Throws if it fails, or if every fact is linked (then the full tactic does
the same work). -/
def runPruned (nl bang : Bool) (cfg : TSyntax ``Lean.Parser.Tactic.optConfig)
    (args : Array Expr) : TacticM Unit := withMainContext do
  let g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  let mut seed := linAtoms tgt #[]
  for a in args do seed := linAtoms (← instantiateMVars (← inferType a)) seed
  if seed.isEmpty then throwError "no atom"
  let mut facts : Array (Expr × Expr) := #[]
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if isLinFact ty then facts := facts.push (d.toExpr, ty)
  let kept := linked facts seed
  if kept.size == facts.size then throwError "all linked"
  let cfg := (← Mathlib.Tactic.elabLinarithConfig cfg).updateReducibility bang
  let cfg := if nl then { cfg with preprocessors := cfg.preprocessors.concat Linarith.nlinarithExtras }
    else cfg
  commitIfNoEx do liftMetaFinishingTactic <| Linarith.linarith true (kept.toList ++ args.toList) cfg

/-- Faster `linarith` for large contexts. It first runs `linarith only` on the hypotheses linked to
the goal, and falls back to `linarith` if that fails (or when `only` is given). It proves the same
goals as `linarith`, faster on large contexts. -/
syntax (name := wr_linarith) "wr_linarith" "!"? Mathlib.Tactic.linarithArgsRest : tactic

@[tactic_alt wr_linarith]
macro "wr_linarith!" rest:Mathlib.Tactic.linarithArgsRest : tactic =>
  `(tactic| wr_linarith ! $rest:linarithArgsRest)

/-- Faster `nlinarith` for large contexts. It first runs `nlinarith only` on the hypotheses linked
to the goal, and falls back to `nlinarith` if that fails (or when `only` is given). It proves the
same goals as `nlinarith`, faster on large contexts. -/
syntax (name := wr_nlinarith) "wr_nlinarith" "!"? Mathlib.Tactic.linarithArgsRest : tactic

@[tactic_alt wr_nlinarith]
macro "wr_nlinarith!" rest:Mathlib.Tactic.linarithArgsRest : tactic =>
  `(tactic| wr_nlinarith ! $rest:linarithArgsRest)

@[tactic wr_linarith]
def evalLinarithPruned : Tactic
  | `(tactic| wr_linarith $[!%$bang]? $rest:linarithArgsRest) => do
    let fallback : TacticM Unit := do
      let std ← if bang.isSome then `(tactic| linarith ! $rest:linarithArgsRest)
        else `(tactic| linarith $rest:linarithArgsRest)
      evalTactic std
    match rest with
    | `(linarithArgsRest| $cfg:optConfig $[only%$o]? $[[$args,*]]?) =>
      if o.isSome then
        fallback
        return
      let s ← saveState
      try
        withMainContext do
          let args ← ((args.map (Lean.Syntax.TSepArray.getElems)).getD {}).mapM
            (elabTermWithoutNewMVars `linarith)
          runPruned false bang.isSome cfg args
      catch _ =>
        s.restore
        fallback
    | _ => fallback
  | _ => throwUnsupportedSyntax

@[tactic wr_nlinarith]
def evalNlinarithPruned : Tactic
  | `(tactic| wr_nlinarith $[!%$bang]? $rest:linarithArgsRest) => do
    let fallback : TacticM Unit := do
      let std ← if bang.isSome then `(tactic| nlinarith ! $rest:linarithArgsRest)
        else `(tactic| nlinarith $rest:linarithArgsRest)
      evalTactic std
    match rest with
    | `(linarithArgsRest| $cfg:optConfig $[only%$o]? $[[$args,*]]?) =>
      if o.isSome then
        fallback
        return
      let s ← saveState
      try
        withMainContext do
          let args ← ((args.map (Lean.Syntax.TSepArray.getElems)).getD {}).mapM
            (elabTermWithoutNewMVars `nlinarith)
          runPruned true bang.isSome cfg args
      catch _ =>
        s.restore
        fallback
    | _ => fallback
  | _ => throwUnsupportedSyntax

end WordRAM.FastLinarith
