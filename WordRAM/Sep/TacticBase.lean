module

public import WordRAM.Sep.EntailRules
public import WordRAM.Sep.ExecLoopAny
public import WordRAM.Fit

/-!
# Helpers of the tactics of the second layer

Meta-level helpers shared by the entailment tactic (`WordRAM/Sep/Entail.lean`) and the stepping
tactics (`WordRAM/Sep/Tactic.lean`). Nothing here is a rule of the logic: the helpers only build
terms, which Lean's kernel checks.

* `applyWith`: apply a lemma to a goal, with some arguments given by their binder names.
* `listLit?`, `reduceList?`, `mkListLit`: lists literals in terms.
* `clean`: beta, projections, and the unfolding of a few definitions of the logic
  (`SInv.assn`, `outcomePost`, …) and of specifications, by `dsimp`.
* `runTac`, `trySide`: run a tactic on a goal, and the side condition discharger (point 8 of
  the guide in `WordRAM/Sep/Tactic.lean`).

It also defines three tactics for users: `sep_omega` (`omega` with the signs of quotients and of
powers of two, and `a * b = b * a`), `sep_omega_prods` (with the signs of products too) and
`sep_update` (rewrites `Function.update f a v b` when `sep_omega` decides `b = a`).
-/

public section

namespace WordRAM

/-- Every power of two is positive (stated here so that `2 ^ w` has the form that the lemmas of
the library use). -/
theorem SepFit.pow_pos (w : ℕ) : 0 < 2 ^ w := Nat.two_pow_pos w

/-- A quotient of natural numbers, read in `ℤ`, is not negative (`omega` reads `↑(a / b)` as the
atom `↑a / ↑b` and does not know this). -/
theorem SepFit.div_nonneg (a b : ℕ) : (0 : ℤ) ≤ (a : ℤ) / (b : ℤ) :=
  Int.ediv_nonneg (Int.natCast_nonneg a) (Int.natCast_nonneg b)

/-- The value of a return (the tactics rewrite `Outcome.value` only on constructors, so that
`o.value` of a variable `o` stays as it is). -/
theorem SepFit.value_returned (v : ℕ) : (Outcome.returned v).value = v := rfl

/-- The value of a normal end. -/
theorem SepFit.value_normal : Outcome.normal.value = 0 := rfl

attribute [sep_len] List.length_append List.length_replicate List.length_drop List.length_take
  List.length_set List.length_cons List.length_nil List.length_map List.length_range
  List.length_reverse List.length_merge List.length_mergeSort List.length_zipWith
  List.length_singleton List.length_flatMap List.length_modify List.length_insertIdx_of_le_length

namespace SepImpl

open Lean Meta Elab Tactic

/-! ### Applying lemmas -/

/-- The binder names of a `∀` type, without reducing it. -/
meta def binderNames : Lean.Expr → List Name
  | .forallE n _ b _ => n :: binderNames b
  | _ => []

/-- Apply the lemma `lem` to the goal `g`. The arguments in `fixed` are set first (by binder
name); then the conclusion is unified with the goal, and instance arguments are synthesized.
The goal is assigned. The result gives each argument by its binder name. -/
meta def applyWith (g : MVarId) (lem : Name) (fixed : List (Name × Lean.Expr) := []) :
    MetaM (Name → MetaM Lean.Expr) := g.withContext do
  let c ← mkConstWithFreshMVarLevels lem
  let t ← inferType c
  let (args, bis, concl) ← forallMetaTelescope t
  let names := (binderNames t).toArray
  let find : Name → MetaM Lean.Expr := fun n => do
    match names.findIdx? (· == n) with
    | some i =>
      if h : i < args.size then pure args[i] else throwError "sep: no argument {n} in {lem}"
    | none => throwError "sep: no argument {n} in {lem}"
  for (n, v) in fixed do
    let a ← find n
    unless ← isDefEq a v do
      throwError "sep: the argument {n} of {lem} does not fit:{indentExpr v}"
  unless ← isDefEq concl (← g.getType) do
    throwError "sep: {lem} does not apply to the goal{indentExpr (← g.getType)}"
  for a in args, bi in bis do
    if bi.isInstImplicit then
      let a' ← instantiateMVars a
      if a'.isMVar then
        let inst ← synthInstance (← inferType a')
        unless ← isDefEq a' inst do throwError "sep: an instance of {lem} does not fit"
  g.assign (mkAppN c args)
  return find

/-- Turn the premise `a` (a metavariable made by `applyWith`) into a new goal, with the type
`ty` (which must be definitionally equal to its type) if it is given. -/
meta def premGoal (a : Lean.Expr) (ty : Option Lean.Expr := none) (tag : Name := .anonymous) :
    MetaM MVarId := do
  let t ← match ty with
    | some t => pure t
    | none => instantiateMVars (← inferType a)
  let m ← mkFreshExprSyntheticOpaqueMVar t tag
  unless ← isDefEq a m do throwError "sep: a premise does not have the expected type{indentExpr t}"
  return m.mvarId!

/-- Assign the premise `a` with the proof `pr`. -/
meta def premAssign (a pr : Lean.Expr) : MetaM Unit := do
  unless ← isDefEq a pr do
    throwError "sep: a proof does not have the expected type{indentExpr (← inferType a)}"

/-! ### Lists -/

/-- The elements of a list literal (`[a, b]`, `l₁ ++ l₂` of literals), without reducing. -/
meta partial def listLit? (e : Lean.Expr) : MetaM (Option (List Lean.Expr)) := do
  let e ← instantiateMVars e
  match_expr e with
  | List.nil _ => return some []
  | List.cons _ a t => return (← listLit? t).map (a :: ·)
  | HAppend.hAppend _ _ _ _ l₁ l₂ =>
    let some a ← listLit? l₁ | return none
    let some b ← listLit? l₂ | return none
    return some (a ++ b)
  | List.append _ l₁ l₂ =>
    let some a ← listLit? l₁ | return none
    let some b ← listLit? l₂ | return none
    return some (a ++ b)
  | _ => return none

/-- The elements of a list, reducing it if needed. -/
meta partial def reduceList? (e : Lean.Expr) : MetaM (Option (List Lean.Expr)) := do
  let e ← instantiateMVars e
  if let some l ← listLit? e then return some l
  match_expr e with
  | List.cons _ a t => return (← reduceList? t).map (a :: ·)
  | HAppend.hAppend _ _ _ _ l₁ l₂ =>
    let some a ← reduceList? l₁ | return none
    let some b ← reduceList? l₂ | return none
    return some (a ++ b)
  | _ =>
    let e' ← whnfD e
    if e' == e then return none
    reduceList? e'

/-- A list literal with elements of type `α`. -/
meta def mkListLit (α : Lean.Expr) (xs : List Lean.Expr) : MetaM Lean.Expr := do
  let u ← getDecLevel α
  return xs.foldr (fun x acc => mkApp3 (mkConst ``List.cons [u]) α x acc)
    (mkApp (mkConst ``List.nil [u]) α)

/-- `pre ++ post` for two list literals, as a term with `++`. -/
meta def mkAppend (α : Lean.Expr) (pre post : List Lean.Expr) : MetaM Lean.Expr := do
  mkAppM ``HAppend.hAppend #[← mkListLit α pre, ← mkListLit α post]

/-- The type `Assn`. -/
meta def assnTy : Lean.Expr := mkConst ``WordRAM.Assn

/-- The type `ℕ`. -/
meta def natTy : Lean.Expr := mkConst ``Nat

/-- An integer numeral. -/
meta def intLit (n : ℕ) : MetaM Lean.Expr := mkNumeral (mkConst ``Int) n

/-- The value of a natural number or integer numeral. -/
meta partial def numVal? (e : Lean.Expr) : MetaM (Option ℕ) := do
  let e ← instantiateMVars e
  match_expr e with
  | OfNat.ofNat _ n _ => return n.rawNatLit?
  | Nat.cast _ _ n => numVal? n
  | _ => return e.rawNatLit?

/-- The locals of the context of `g`. -/
meta def localIds (g : MVarId) : MetaM (Std.HashSet FVarId) := do
  let mut s : Std.HashSet FVarId := {}
  for d in (← g.getDecl).lctx do s := s.insert d.fvarId
  return s

/-- Give the names `names` to the facts (hypotheses that are propositions) of `g` that are not
in `old`, in the order of the context. `_` keeps the name. The new facts are found by their
ids, not by their place in the context: a substitution puts later locals at earlier places. -/
meta def renameFacts (g : MVarId) (old : Std.HashSet FVarId)
    (names : Array (TSyntax ``binderIdent)) (tac : String) : MetaM MVarId := do
  if names.isEmpty then return g
  g.withContext do
  let mut facts : Array FVarId := #[]
  for d in (← getLCtx) do
    if old.contains d.fvarId || d.isImplementationDetail then continue
    if ← isProp d.type then facts := facts.push d.fvarId
  if names.size > facts.size then
    throwError "{tac}: {names.size} names for {facts.size} new facts"
  let mut g := g
  for i in [:names.size] do
    match names[i]! with
    | `(binderIdent| $n:ident) => g ← g.rename facts[i]! n.getId
    | _ => pure ()
  return g

/-! ### Cleaning terms -/

/-- The definitions that `clean` unfolds. -/
meta def cleanDecls : List Name :=
  [``SInv.assn, ``SInv.setReg, ``outcomePost, ``SE.loopPost, ``Spec.below]

/-- The heads of the specifications in `e` (in `Spec.pre S …` and `Spec.post S …`). -/
meta def specConsts (e : Lean.Expr) : MetaM (List Name) := do
  let e ← instantiateMVars e
  let rec go (t : Lean.Expr) (acc : List Name) : List Name :=
    match t with
    | .app f a =>
      let acc := go f (go a acc)
      if t.isAppOf ``Spec.pre || t.isAppOf ``Spec.post then
        match (t.getArg! 1).getAppFn with
        | .const n _ => if acc.contains n then acc else n :: acc
        | _ => acc
      else acc
    | .lam _ ty b _ => go ty (go b acc)
    | .forallE _ ty b _ => go ty (go b acc)
    | .mdata _ b => go b acc
    | .letE _ ty v b _ => go ty (go v (go b acc))
    | _ => acc
  return go e []

/-- The tail of a list term after its first elements `x :: …`. -/
meta partial def consTail (e : Lean.Expr) : Lean.Expr :=
  if e.isAppOfArity ``List.cons 3 then consTail (e.getArg! 2) else e

/-- `(x₁ :: ⋯ :: xₖ :: l).length` as `l.length + 1 + ⋯ + 1` when `l` is not `[]` (a length of a
list literal stays as it is). It holds by `rfl`. -/
meta partial def consLength (e : Lean.Expr) : Lean.Expr :=
  e.replace fun t =>
    if t.isAppOfArity ``List.length 2 && (t.getArg! 1).isAppOfArity ``List.cons 3 then
      let l := consTail (t.getArg! 1)
      if l.isAppOfArity ``List.nil 1 then none
      else
        let rec go (xs : Lean.Expr) : Lean.Expr :=
          if xs.isAppOfArity ``List.cons 3 then mkNatAdd (go (xs.getArg! 2)) (mkNatLit 1)
          else mkApp2 (mkConst ``List.length (t.getAppFn.constLevels!)) (t.getArg! 0)
            (consLength xs)
        some (go (t.getArg! 1))
    else none

/-- Beta, projections of structure literals, `match` on constructors, `[] ++ l = l`,
`(x :: l)[0] = x`, `(x :: l)[i + 1] = l[i]`, and the unfolding of the definitions of
`cleanDecls` and of `extra`, by `dsimp`. The specifications are unfolded again
while new ones appear (`S.withCost T` unfolds to a post of `S`, which is unfolded next). -/
meta def clean (e : Lean.Expr) (extra : List Name := []) : MetaM Lean.Expr := do
  let mut e ← instantiateMVars e
  let mut done : List Name := []
  for k in [:8] do
    let specs := (← specConsts e).filter (!done.contains ·)
    if k > 0 && specs.isEmpty then break
    done := done ++ specs
    let mut st : SimpTheorems := {}
    for d in cleanDecls ++ extra ++ done do
      st ← st.addDeclToUnfold d
    -- equations that hold by `rfl`: `[] ++ l`, the first cells of a list literal, the value of
    -- an outcome that is a constructor
    for d in [``List.nil_append, ``List.getElem_cons_zero, ``List.getElem_cons_succ,
        ``SepFit.value_returned, ``SepFit.value_normal] do
      st ← st.addConst d
    let ctx ← Simp.mkContext (config := {}) (simpTheorems := #[st])
      (congrTheorems := ← getSimpCongrTheorems)
    let (e', _) ← Lean.Meta.dsimp e ctx
    e := e'
  return consLength e


/-- Replace the target of `g` by its cleaned form. -/
meta def cleanGoal (g : MVarId) : MetaM MVarId := g.withContext do
  let t ← instantiateMVars (← g.getType)
  let t' ← clean t
  if t' == t then return g
  g.replaceTargetDefEq t'

/-! ### Running tactics -/

/-- The heartbeat budget (in thousands, as the option `maxHeartbeats`) of each tactic that the
side condition discharger runs. A side condition that is out of reach then fails fast, and stays
as a goal, instead of a time-out of the whole proof. -/
meta def sideBudget : ℕ := 20000

/-- Run `x` with its own heartbeat budget of `n` thousand heartbeats (no budget if `n = 0`). -/
meta def withBudget {α : Type} (n : ℕ) (x : TacticM α) : TacticM α := do
  if n == 0 then return ← x
  withCurrHeartbeats <|
    withTheReader Core.Context (fun c => { c with maxHeartbeats := n * 1000 }) x

/-- Run `tac` on `g` with the heartbeat budget `budget`; true if it closes `g`. On failure,
also by a time-out of the budget, nothing changes. -/
meta def runTac (g : MVarId) (tac : TSyntax `tactic) (budget : ℕ := sideBudget) :
    TacticM Bool := do
  let s ← saveState
  let act : TacticM Bool := withBudget budget do
    let gs ← Tactic.run g (Term.withoutErrToSorry (withoutRecover (evalTactic tac)))
    if gs.isEmpty then return true
    s.restore
    return false
  if budget == 0 then
    try act catch _ => s.restore; return false
  else
    tryCatchRuntimeEx act fun _ => do s.restore; return false

/-! ### `omega` with the signs of quotients and products -/

/-- The quotients `a / b` of natural numbers in `e` whose divisor is not a numeral, as the pair
`(a, b)`: those of `ℕ`, and those `↑a / ↑b` of `ℤ`. -/
meta partial def natDivs (e : Lean.Expr) (acc : Array (Lean.Expr × Lean.Expr) := #[]) :
    Array (Lean.Expr × Lean.Expr) :=
  match e with
  | .app f a =>
    let acc := natDivs f (natDivs a acc)
    let p? : Option (Lean.Expr × Lean.Expr) :=
      if e.isAppOfArity ``HDiv.hDiv 6 then
        let x := e.getArg! 4
        let y := e.getArg! 5
        if (e.getArg! 0).isConstOf ``Nat then
          if y.nat?.isNone && y.rawNatLit?.isNone then some (x, y) else none
        else if (e.getArg! 0).isConstOf ``Int && x.isAppOfArity ``Nat.cast 3 &&
            y.isAppOfArity ``Nat.cast 3 && (y.getArg! 2).nat?.isNone then
          some (x.getArg! 2, y.getArg! 2)
        else none
      else none
    match p? with
    | some p => if acc.any (fun q => q.1 == p.1 && q.2 == p.2) then acc else acc.push p
    | none => acc
  | .lam _ t b _ => natDivs t (natDivs b acc)
  | .forallE _ t b _ => natDivs t (natDivs b acc)
  | .mdata _ b => natDivs b acc
  | _ => acc

/-- The largest products of `ℤ` in `e` (a factor of a product is not taken again) whose
factors are not both numerals. -/
meta partial def intProds (e : Lean.Expr) (acc : Array Lean.Expr := #[]) : Array Lean.Expr :=
  if e.isAppOfArity ``HMul.hMul 6 && (e.getArg! 0).isConstOf ``Int then
    if ((e.getArg! 4).int?.isSome && (e.getArg! 5).int?.isSome) || acc.contains e then acc
    else acc.push e
  else
    match e with
    | .app f a => intProds f (intProds a acc)
    | .mdata _ b => intProds b acc
    | _ => acc

/-- The exponents `e` of the powers `2 ^ e` of natural numbers in `t` whose exponent is not a
numeral, added to `acc`. -/
meta partial def varPowExps (t : Lean.Expr) (acc : Array Lean.Expr) : Array Lean.Expr :=
  match t with
  | .app f a =>
    let acc := varPowExps f (varPowExps a acc)
    if t.isAppOfArity ``HPow.hPow 6 && (t.getArg! 0).isConstOf ``Nat &&
        (t.getArg! 4).nat? == some 2 && (t.getArg! 5).nat?.isNone &&
        (t.getArg! 5).rawNatLit?.isNone && !acc.contains (t.getArg! 5) then
      acc.push (t.getArg! 5)
    else acc
  | .lam _ ty b _ => varPowExps ty (varPowExps b acc)
  | .forallE _ ty b _ => varPowExps ty (varPowExps b acc)
  | .mdata _ b => varPowExps b acc
  | _ => acc

/-- Whether `e` is a product of natural numbers. -/
meta def isNatMul (e : Lean.Expr) : Bool :=
  e.isAppOfArity ``HMul.hMul 6 && (e.getArg! 0).isConstOf ``Nat

/-- Whether `e` is a numeral of `ℕ`. -/
meta def isNatNum (e : Lean.Expr) : Bool := e.nat?.isSome || e.rawNatLit?.isSome

/-- The products of natural numbers in `t` with no factor a numeral (the atoms of `omega`; a
factor of such a product is not taken again), added to `acc`. -/
meta partial def natMuls (t : Lean.Expr) (acc : Array Lean.Expr) : Array Lean.Expr :=
  if isNatMul t && !isNatNum (t.getArg! 4) && !isNatNum (t.getArg! 5) then
    if acc.contains t then acc else acc.push t
  else
    match t with
    | .app f a => natMuls f (natMuls a acc)
    | .lam _ ty b _ => natMuls ty (natMuls b acc)
    | .forallE _ ty b _ => natMuls ty (natMuls b acc)
    | .mdata _ b => natMuls b acc
    | _ => acc

/-- The factors of a product of natural numbers. -/
meta partial def mulFactors (e : Lean.Expr) : Array Lean.Expr :=
  if isNatMul e then mulFactors (e.getArg! 4) ++ mulFactors (e.getArg! 5) else #[e]

/-- The terms of `xs` in a fixed order. -/
meta def sortExprs (xs : Array Lean.Expr) : Array Lean.Expr := xs.qsort (fun a b => a.lt b)

/-- Put in the context of `g` the facts that `omega` misses: `0 ≤ ↑a / ↑b` for each quotient of
natural numbers of the goal (`SepFit.div_nonneg`; only those of the goal, since each fact makes
every call of `omega` slower, also the ones that fail); `0 < 2 ^ e` for each power with an
exponent that is not a numeral, and `a * b = b * a` for two products of the same factors in
another order, in the goal and the hypotheses (`omega` reads `2 ^ e` as an atom of no sign, and
two such products as two atoms); and `0 ≤ t` for each
product `t` of `ℤ` of the goal whose sign `positivity` proves (such as `↑t * ↑K * ↑k`), if
`prods`. -/
meta def addArithFacts (g : MVarId) (prods : Bool) : TacticM MVarId := g.withContext do
  let tgt ← instantiateMVars (← g.getType)
  let divs := natDivs tgt
  let mut g' := g
  for (a, b) in divs do
    let pf := mkApp2 (mkConst ``SepFit.div_nonneg) a b
    let (_, g'') ← (← g'.assert `hdiv (← inferType pf) pf).intro1
    g' := g''
  -- the powers `2 ^ e` and the products of natural numbers, in the goal and the hypotheses
  let mut hyps : Array Lean.Expr := #[tgt]
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ← isProp ty then hyps := hyps.push ty
  let mut pows : Array Lean.Expr := #[]
  let mut muls : Array Lean.Expr := #[]
  for t in hyps do
    pows := varPowExps t pows
    muls := natMuls t muls
  for e in pows do
    let pf := mkApp (mkConst ``SepFit.pow_pos) e
    let (_, g'') ← (← g'.assert `hpow (← inferType pf) pf).intro1
    g' := g''
  -- `a * b = b * a`: products with the same factors in another order
  let keyed := muls.map fun m => (m, sortExprs (mulFactors m))
  for i in [:keyed.size] do
    for j in [i + 1:keyed.size] do
      let (m₁, k₁) := keyed[i]!
      let (m₂, k₂) := keyed[j]!
      unless k₁ == k₂ do continue
      let ty ← mkEq m₁ m₂
      let m ← mkFreshExprSyntheticOpaqueMVar ty
      if ← runTac m.mvarId! (← `(tactic| ac_rfl)) then
        let (_, g'') ← (← g'.assert `hmul ty m).intro1
        g' := g''
  for t in (if prods then intProds tgt else #[]) do
    let ty ← mkAppM ``LE.le #[← mkNumeral (mkConst ``Int) 0, t]
    let m ← mkFreshExprSyntheticOpaqueMVar ty
    if ← runTac m.mvarId! (← `(tactic| positivity)) then
      let (_, g'') ← (← g'.assert `hprod ty m).intro1
      g' := g''
  return g'

end SepImpl

open Lean Elab Tactic SepImpl in
/-- `omega`, with the facts that it misses about quotients of natural numbers (`addArithFacts`).
The tactics run it for every side condition of arithmetic. -/
elab "sep_omega" : tactic => do
  let g ← addArithFacts (← getMainGoal) false
  replaceMainGoal [g]
  evalTactic (← `(tactic| omega))

/-- Rewrite `Function.update f a v b` in the goal to `v` or `f b`, when `sep_omega` proves
`b = a` or `b ≠ a` (`Function.update_self`, `Function.update_of_ne`). -/
macro "sep_update" : tactic => `(tactic|
  simp (disch := sep_omega) only [Function.update_self, Function.update_of_ne, ne_eq,
    not_false_eq_true])

open Lean Elab Tactic SepImpl in
/-- `sep_omega`, with the signs of the products of `ℤ` in the goal; the tactics run it after
`ring_nf` (`polySide`), where a credit goal is a sum of products of casts. -/
elab "sep_omega_prods" : tactic => do
  let g ← addArithFacts (← getMainGoal) true
  replaceMainGoal [g]
  evalTactic (← `(tactic| omega))

namespace SepImpl

open Lean Meta Elab Tactic

/-- The exponents `w` of the terms `2 ^ w` in `e`. -/
meta partial def powExps (e : Lean.Expr) (acc : Array Lean.Expr := #[]) : Array Lean.Expr :=
  match e with
  | .app f a =>
    let acc := powExps f (powExps a acc)
    if e.isAppOfArity ``HPow.hPow 6 && (e.getArg! 4).nat? == some 2 &&
        !acc.contains (e.getArg! 5) then acc.push (e.getArg! 5) else acc
  | .lam _ t b _ => powExps t (powExps b acc)
  | .forallE _ t b _ => powExps t (powExps b acc)
  | .mdata _ b => powExps b acc
  | _ => acc

/-- `omega` with the facts `0 < 2 ^ w` for the powers `2 ^ w` of the goal. -/
meta def omegaPow (g : MVarId) : TacticM Bool := g.withContext do
  let ws := powExps (← instantiateMVars (← g.getType))
  if ws.isEmpty then return false
  let s ← saveState
  let mut g' := g
  for w in ws do
    let pf := mkApp (mkConst ``SepFit.pow_pos) w
    let (_, g'') ← (← g'.assert `hpow (← inferType pf) pf).intro1
    g' := g''
  if ← runTac g' (← `(tactic| sep_omega)) then return true
  s.restore
  return false

/-- The truncated subtractions `a - b` of natural numbers in `e`. -/
meta partial def natSubs (e : Lean.Expr) (acc : Array (Lean.Expr × Lean.Expr) := #[]) :
    Array (Lean.Expr × Lean.Expr) :=
  match e with
  | .app f a =>
    let acc := natSubs f (natSubs a acc)
    if e.isAppOfArity ``HSub.hSub 6 && (e.getArg! 0).isConstOf ``Nat then
      let p := (e.getArg! 4, e.getArg! 5)
      if acc.any (fun q => q.1 == p.1 && q.2 == p.2) then acc else acc.push p
    else acc
  | .mdata _ b => natSubs b acc
  | _ => acc

/-- A goal over `ℕ` or `ℤ` with products (credits such as `X * (n - i) - X * (n - (i + 1))`):
each truncated subtraction `a - b` whose order `b ≤ a` `omega` proves is cast as `↑a - ↑b`, then
`push_cast`, `ring_nf` and `omega` (a product of variables is one atom for `omega`). -/
meta def polySide (g : MVarId) : TacticM Bool := g.withContext do
  let t ← instantiateMVars (← g.getType)
  let s ← saveState
  let mut g' := g
  let mut ids : Array Ident := #[]
  for (a, b) in natSubs t do
    let m ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``LE.le #[b, a])
    unless ← runTac m.mvarId! (← `(tactic| sep_omega)) do continue
    let pf ← mkAppOptM ``Nat.cast_sub #[mkConst ``Int, none, b, a, m]
    let nm := Name.mkSimple s!"sep_sub_{ids.size}"
    let (_, g'') ← (← g'.assert nm (← inferType pf) pf).intro1P
    g' := g''
    ids := ids.push (mkIdent nm)
  let tac ← if ids.isEmpty then `(tactic| (push_cast; ring_nf; try sep_omega_prods))
    else
      let lemmas : Array (TSyntax `Lean.Parser.Tactic.simpLemma) ←
        ids.mapM fun i => `(Lean.Parser.Tactic.simpLemma| $i:ident)
      `(tactic| (push_cast; (try simp only [$lemmas,*]); push_cast; ring_nf; try sep_omega_prods))
  if ← runTac g' tac then return true
  s.restore
  return false

/-- Whether `t` is `a ≤ b` or `a < b` of `ℕ` or `ℤ`. -/
meta def isNumOrder (t : Lean.Expr) : MetaM Bool := do
  unless t.isAppOfArity ``LE.le 4 || t.isAppOfArity ``LT.lt 4 do return false
  let α ← whnfR (t.getArg! 0)
  return α.isConstOf ``Nat || α.isConstOf ``Int

/-- Whether `e` is a numeral, maybe under a cast. -/
meta partial def isNumeral (e : Lean.Expr) : Bool :=
  e.nat?.isSome || e.int?.isSome || e.rawNatLit?.isSome ||
    (e.isAppOfArity ``Nat.cast 3 && isNumeral (e.getArg! 2))

/-- Whether `e` has a product of two factors that are not numerals. -/
meta partial def hasVarProduct (e : Lean.Expr) : Bool :=
  match e with
  | .app f a =>
    (e.isAppOfArity ``HMul.hMul 6 && !isNumeral (e.getArg! 4) && !isNumeral (e.getArg! 5)) ||
      hasVarProduct f || hasVarProduct a
  | .mdata _ b => hasVarProduct b
  | _ => false

/-- Whether `t` is `f a₁ … aₖ = f b₁ … bₖ` with a constant `f`, where each pair `aᵢ, bᵢ` is
equal or is a pair of numbers. -/
meta def numArgsDiffer (t : Lean.Expr) : MetaM Bool := do
  let some (_, a, b) := t.eq? | return false
  unless a.getAppFn.isConst && a.getAppFn == b.getAppFn &&
      a.getAppNumArgs == b.getAppNumArgs do return false
  let xs := a.getAppArgs
  let ys := b.getAppArgs
  for i in [:xs.size] do
    unless xs[i]! == ys[i]! || (← whnfR (← inferType xs[i]!)).isConstOf ``Nat do return false
  return true

/-- The side condition discharger: `assumption`, then `omega`, then `omega` after the length
lemmas of lists (the simp set `sep_len`, on the goal and its hypotheses), then `omega` with
`0 < 2 ^ w`; for an equation, `rfl`; for an equation (or `≠`), `simp`, then `simp [*]` (with
the hypotheses; for lists this is the last step); then, for an order or an equation of numbers,
`polySide` (products), and for an order `wram_fit_core`, then `nlinarith` if the goal has a
product of two unknowns. Each tactic has the heartbeat budget `sideBudget`, so a side condition
out of reach fails fast and stays as a goal. A side condition that fails costs the budgets of
the tactics that it reaches, so the costly ones (`wram_fit_core`, `nlinarith`) run only on the
goals that they are for. -/
meta def trySide (g : MVarId) : TacticM Bool := do
  let t ← instantiateMVars (← g.getType)
  if t.hasExprMVar then return false
  if ← runTac g (← `(tactic| assumption)) then return true
  if ← runTac g (← `(tactic| sep_omega)) then return true
  if ← runTac g (← `(tactic| (simp only [sep_len] at * <;> sep_omega))) then return true
  -- equations `x = e` of the context with a variable side (such as `ρ = ρ₀` of a rule's
  -- entailment) are substituted, then the goal is tried again
  if ← runTac g (← `(tactic| (subst_vars <;> first | assumption | sep_omega))) then return true
  -- a fact `d a₁ … aₖ` of a definition `d` (such as a relation by cases): unfolded once by its
  -- equations, then tried again
  if let some d := t.getAppFn.constName? then
    if (← getEnv).contains d && !(← isInstance d) &&
        !([``Eq, ``Ne, ``Not, ``And, ``Or, ``Iff, ``LE.le, ``LT.lt, ``True, ``False].contains d) &&
        ((← getConstInfo d).isDefinition) then
      let id := mkIdent d
      if ← runTac g (← `(tactic| (simp only [$id:ident] <;>
          first | assumption | sep_omega | simp [*]))) then return true
  -- a fact `∀ i < n, …` (such as `∀ j < R, u j = vals j` from `∀ j < R, u j = u' j` and
  -- `∀ j < R, u' j = vals j`): the facts of the context rewrite it, with bounds by `sep_omega`
  if t.isForall then
    if ← runTac g (← `(tactic| (intros; simp (disch := sep_omega) [*]))) then return true
  -- `Function.update f a v b` and `l.getD i d` are rewritten first (the facts `b ≠ a` and
  -- `i < l.length` by `sep_omega`), then the goal is tried again
  if t.containsConst (· == ``Function.update) then
    if ← runTac g (← `(tactic| (sep_update <;>
        first | assumption | sep_omega | (simp only [sep_len] at * <;> sep_omega) | simp [*]))) then
      return true
  if t.containsConst (· == ``List.getD) then
    if ← runTac g (← `(tactic| (simp (disch := sep_omega) only [List.getD_eq_getElem] <;>
        first | rfl | assumption | sep_omega | simp [*]))) then
      return true
  let eqTy? : Option Lean.Expr :=
    if let some (α, _, _) := t.eq? then some α
    else if t.isAppOfArity ``Ne 3 then some (t.getArg! 0)
    else if t.isAppOfArity ``Not 1 then (t.appArg!.eq?).map (·.1)
    else if t.isAppOfArity ``Iff 2 then some (mkSort .zero)
    else none
  if let some α := eqTy? then
    let num := (← whnfR α).isConstOf ``Nat || (← whnfR α).isConstOf ``Int
    -- an equation that holds by unfolding, such as `l = [] ++ l.drop 0`
    if t.isAppOfArity ``Eq 3 then
      if ← runTac g (← `(tactic| exact rfl)) then return true
    if ← runTac g (← `(tactic| simp)) then return true
    -- with the hypotheses, such as a length `h : l.length = n` for `l.take n = l`
    if ← runTac g (← `(tactic| simp [*])) then return true
    -- an equation `f a = f b` of terms that are not numbers (such as
    -- `List.replicate s.length 0 = List.replicate L 0`): the arguments by arithmetic
    let sameHead ← numArgsDiffer t
    if !num && sameHead then
      if ← runTac g (← `(tactic| (congr 1 <;> first | rfl | sep_omega |
          (simp only [sep_len] at * <;> sep_omega)))) then return true
    unless num do return false
  -- the last steps are for arithmetic: an order of `ℕ` or `ℤ`, or an equation of numbers
  let order ← isNumOrder t
  unless order || eqTy?.isSome do return false
  if ← polySide g then return true
  unless order do return false
  if ← runTac g (← `(tactic| wram_fit_core)) then return true
  -- `nlinarith` only where a product of two unknowns makes `omega` incomplete: on the other
  -- goals that are left it spends its whole budget and fails
  unless hasVarProduct t do return false
  runTac g (← `(tactic| nlinarith))

end SepImpl

end WordRAM
