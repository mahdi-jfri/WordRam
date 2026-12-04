module

public import WordRAM.Sep.EntailRules
public import WordRAM.Sep.ExecLoopAny
public import WordRAM.Sep.OracleExecLoop
public import WordRAM.Fit
public import WordRAM.Sep.FastOmega
public import WordRAM.Sep.FastLinarith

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
  -- with a given type, the proof keeps it (`@id t m`): the kernel then compares the premise and
  -- the proof of the new goal with it, not with each other. Two steps that write the same list
  -- of atoms as `pre ++ B :: post` with different `pre` would make the kernel compare different
  -- atoms of the same place, which can be slow.
  let v ← if ty.isSome then mkExpectedTypeHint m t else pure m
  unless ← isDefEq a v do throwError "sep: a premise does not have the expected type{indentExpr t}"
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

/-- `Hs.prod` for a list `Hs` of assertions (as `mkAppM` builds it, without searching for the
instances each time). -/
meta def assnProd (Hs : Lean.Expr) : MetaM Lean.Expr := do
  return mkApp4 (mkConst ``List.prod [0]) assnTy
    (← FastOmega.synthOnce (mkApp (mkConst ``Mul [0]) assnTy))
    (← FastOmega.synthOnce (mkApp (mkConst ``One [0]) assnTy)) Hs

/-- `A * B` for assertions `A` and `B` (as `mkAppM` builds it, without searching for the instance
each time). -/
meta def assnMul (A B : Lean.Expr) : MetaM Lean.Expr := do
  return mkApp6 (mkConst ``HMul.hMul [0, 0, 0]) assnTy assnTy assnTy
    (← FastOmega.synthOnce (mkApp3 (mkConst ``HMul [0, 0, 0]) assnTy assnTy assnTy)) A B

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
  [``SInv.assn, ``SInv.setReg, ``outcomePost, ``SE.loopPost, ``Spec.below,
   ``OSInv.assn, ``OSInv.setReg, ``outcomePostO, ``OSE.loopPost, ``OSpec.below]

/-- `cleanHeads`, once computed. -/
meta initialize cleanHeadsRef : IO.Ref (Option (List Name)) ← IO.mkRef none

/-- The constants that `clean` can act on: those of `cleanDecls`, the heads of the left sides of
its equations, and `Spec.pre`/`Spec.post`/`OSpec.pre`/`OSpec.post` (whose specifications it
unfolds). -/
meta def cleanHeads : MetaM (List Name) := do
  if let some hs ← cleanHeadsRef.get then return hs
  let mut hs := cleanDecls ++ [``Spec.pre, ``Spec.post, ``OSpec.pre, ``OSpec.post]
  for d in [``List.nil_append, ``List.getElem_cons_zero, ``List.getElem_cons_succ,
      ``SepFit.value_returned, ``SepFit.value_normal] do
    let ty ← inferType (← mkConstWithFreshMVarLevels d)
    let lhs ← forallTelescopeReducing ty fun _ b => do
      let b ← whnfR b
      return if b.isAppOfArity ``Eq 3 then some (b.getArg! 1) else none
    if let some lhs := lhs then
      if let some n := lhs.getAppFn.constName? then
        unless hs.contains n do hs := n :: hs
  cleanHeadsRef.set (some hs)
  return hs

/-- The heads of the specifications in `e` (in `Spec.pre`/`Spec.post` and
`OSpec.pre`/`OSpec.post`). -/
meta def specConsts (e : Lean.Expr) : MetaM (List Name) := do
  let e ← instantiateMVars e
  let rec go (t : Lean.Expr) (acc : List Name) : List Name :=
    match t with
    | .app f a =>
      let acc := go f (go a acc)
      if t.isAppOf ``Spec.pre || t.isAppOf ``Spec.post then
        match t.getArg? 1 with
        | some s =>
          match s.getAppFn with
          | .const n _ => if acc.contains n then acc else n :: acc
          | _ => acc
        | none => acc
      else if t.isAppOf ``OSpec.pre || t.isAppOf ``OSpec.post then
        match t.getArg? 2 with
        | some s =>
          match s.getAppFn with
          | .const n _ => if acc.contains n then acc else n :: acc
          | _ => acc
        | none => acc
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
meta def cleanCore (e : Lean.Expr) (extra : List Name := []) : MetaM Lean.Expr := do
  let mut e := e
  -- Nothing to do when no constant that the rewriting below can act on occurs in `e`.
  let heads ← cleanHeads
  let env ← getEnv
  -- what `dsimp` can rewrite: the constants above, and redexes of beta, eta, structure eta,
  -- `let`, projections (of a constructor), matchers and recursors
  let isCtorApp (y : Lean.Expr) : Bool :=
    match y.getAppFn with
    | .const c _ => (env.find? c).any (·.isCtor)
    | _ => false
  let isProjApp (y : Lean.Expr) : Bool :=
    y.isProj || match y.getAppFn with
      | .const m _ => (env.getProjectionFnInfo? m).isSome
      | _ => false
  let acts (x : Lean.Expr) : Bool :=
    x.isLet || (x.isApp && x.getAppFn.isLambda) || (x.isLambda && x.eta != x) ||
    (isCtorApp x && x.getAppArgs.any isProjApp) ||
    (match x with
      | .proj _ _ b => isCtorApp b
      | _ => false) ||
    (x.isApp && match x.getAppFn with
      | .const n _ =>
        match env.getProjectionFnInfo? n with
        | some info => (x.getArg? info.numParams).any isCtorApp
        | none => false
      | _ => false) ||
    match x with
    | .const n _ => heads.contains n || extra.contains n ||
        Meta.isMatcherCore env n || isCasesOnRecursor env n || isRecCore env n
    | _ => false
  unless (e.find? acts).isSome do
    return consLength e
  let mut done : List Name := []
  for k in [:8] do
    let specs := (← specConsts e).filter (!done.contains ·)
    if k > 0 && specs.isEmpty then break
    done := done ++ specs
    let names := cleanDecls ++ extra ++ done
    let ctx ←
      if let some c := (← WordRAM.FastOmega.cleanSets.get)[names]? then pure c
      else
        let mut st : SimpTheorems := {}
        for d in cleanDecls ++ extra ++ done do
          st ← st.addDeclToUnfold d
        -- equations that hold by `rfl`: `[] ++ l`, the first cells of a list literal, the value of
        -- an outcome that is a constructor
        for d in [``List.nil_append, ``List.getElem_cons_zero, ``List.getElem_cons_succ,
            ``SepFit.value_returned, ``SepFit.value_normal] do
          st ← st.addConst d
        let c ← Simp.mkContext (config := {}) (simpTheorems := #[st])
          (congrTheorems := ← getSimpCongrTheorems)
        WordRAM.FastOmega.cleanSets.modify (·.insert names c)
        pure c
    let (e', _) ← Lean.Meta.dsimp e ctx
    e := e'
  return consLength e


/-- Cached wrapper around `cleanCore`, keeping results by term for subsequent calls. -/
meta def clean (e : Lean.Expr) (extra : List Name := []) : MetaM Lean.Expr := do
  let e ← instantiateMVars e
  if e.hasMVar then
    return ← cleanCore e extra
  let key := (e, extra)
  if let some r := (← WordRAM.FastOmega.cleanCache.get)[key]? then
    return r
  let r ← cleanCore e extra
  WordRAM.FastOmega.cleanCache.modify fun m => (if m.size > 50000 then {} else m).insert key r
  return r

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

/-- The heartbeat budget of a side tactic, from the text of the tactic, so that a tactic that will
fail stops early. -/
meta def sideBudgetOf (t : String) : ℕ :=
  let t := String.intercalate " " ((t.splitOn " ").filter (· ≠ ""))
  if t == "rfl" || t == "exact rfl" then 1000
  else if t == "wr_nlinarith" then 1000
  else if t == "wram_fit_core" then 3000
  else if t.startsWith "( subst_vars" || t.startsWith "(subst_vars" then 4000
  else if (t.splitOn "sep_len").length > 1 && t.startsWith "(" then 8000
  else if (t.splitOn "List.getD_eq_getElem").length > 1 then 3000
  else if (t.splitOn "exfalso").length > 1 then 2000
  else if t.startsWith "( intros" || t.startsWith "(intros" then 3000
  else if (t.splitOn "rfl | sep_omega").length > 1 then 3000
  else if t.startsWith "( push_cast" || t.startsWith "(push_cast" then 8000
  else if t == "simp" || t == "simp [ * ]" || t == "simp [*]" then 5000
  else if t.startsWith "( congr" || t.startsWith "(congr" then 4000
  else if (t.splitOn "sep_update").length > 1 then 6000
  else if t == "ac_rfl" then 2000
  else sideBudget

/-- Run `tac` on `g` with the heartbeat budget `budget`; true if it closes `g`. On failure,
also by a time-out of the budget, nothing changes. -/
meta def runTac (g : MVarId) (tac : TSyntax `tactic) (budget : ℕ := sideBudget) :
    TacticM Bool := do
  let budget := if budget == sideBudget then
      sideBudgetOf ((toString tac.raw.prettyPrint).replace "\n" " ") else budget
  let s ← saveState
  let act : TacticM Bool := withBudget budget do
    let gs ← Tactic.run g (Term.withoutErrToSorry (withoutRecover (evalTactic tac)))
    if gs.isEmpty then return true
    s.restore
    return false
  if budget == 0 then
    try act catch _ => do s.restore; pure false
  else
    tryCatchRuntimeEx act fun _ => do s.restore; pure false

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

/-- A proof of `0 ≤ t` for a product `t` of `ℤ` whose factors are casts of natural numbers and
numerals that are not negative, built from `Int.mul_nonneg` and `Int.natCast_nonneg`. -/
meta partial def castProdNonneg? (t : Lean.Expr) : MetaM (Option Lean.Expr) := do
  if t.isAppOfArity ``HMul.hMul 6 then
    let a := t.getArg! 4
    let b := t.getArg! 5
    let some pa ← castProdNonneg? a | return none
    let some pb ← castProdNonneg? b | return none
    return some (mkApp4 (mkConst ``Int.mul_nonneg) a b pa pb)
  if t.isAppOfArity ``Nat.cast 3 && (t.getArg! 0).isConstOf ``Int then
    return some (mkApp (mkConst ``Int.natCast_nonneg) (t.getArg! 2))
  if let some k := t.int? then
    if k ≥ 0 then
      return some (← mkDecideProof (← mkAppM ``LE.le #[← mkNumeral (mkConst ``Int) 0, t]))
  return none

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
      -- `a * b = b * a` directly
      if m₁.isAppOfArity ``HMul.hMul 6 &&
          m₂.isAppOfArity ``HMul.hMul 6 && m₁.getArg! 4 == m₂.getArg! 5 &&
          m₁.getArg! 5 == m₂.getArg! 4 && (m₁.getArg! 0).isConstOf ``Nat then
        let pf := mkApp2 (mkConst ``Nat.mul_comm) (m₁.getArg! 4) (m₁.getArg! 5)
        let (_, g'') ← (← g'.assert `hmul ty pf).intro1
        g' := g''
        continue
      let m ← mkFreshExprSyntheticOpaqueMVar ty
      if ← runTac m.mvarId! (← `(tactic| ac_rfl)) then
        let (_, g'') ← (← g'.assert `hmul ty m).intro1
        g' := g''
  for t in (if prods then intProds tgt else #[]) do
    let ty ← mkAppM ``LE.le #[← mkNumeral (mkConst ``Int) 0, t]
    if let some pf ← castProdNonneg? t then
      let (_, g'') ← (← g'.assert `hprod ty pf).intro1
      g' := g''
      continue
    let m ← mkFreshExprSyntheticOpaqueMVar ty
    if ← runTac m.mvarId! (← `(tactic| positivity)) then
      let (_, g'') ← (← g'.assert `hprod ty m).intro1
      g' := g''
  return g'

/-- Whether `e` is the type `ℕ` or `ℤ`. -/
meta def isNatOrInt (e : Lean.Expr) : Bool := e.isConstOf ``Nat || e.isConstOf ``Int

/-- The atoms of `omega` in `e`, added to `acc`: the maximal subterms of `ℕ` and `ℤ` that are not
built by `+`, `-`, `*`, `/`, `%`, casts and numerals, inside the connectives and the relations of
`ℕ` and `ℤ` that `omega` reads. A product of two unknowns, a quotient by an unknown and a power
`2 ^ e` are atoms, and their parts are taken too. Facts of other types give no atom. -/
meta partial def omegaAtoms (e : Lean.Expr) (acc : Array Lean.Expr) : Array Lean.Expr :=
  let e := e.consumeMData
  let add (acc : Array Lean.Expr) (t : Lean.Expr) := if acc.contains t then acc else acc.push t
  if e.isAppOfArity ``And 2 || e.isAppOfArity ``Or 2 || e.isAppOfArity ``Iff 2 then
    omegaAtoms e.appArg! (omegaAtoms e.appFn!.appArg! acc)
  else if e.isAppOfArity ``Not 1 then omegaAtoms e.appArg! acc
  else if e.isArrow then omegaAtoms e.bindingBody! (omegaAtoms e.bindingDomain! acc)
  else if (e.isAppOfArity ``Eq 3 || e.isAppOfArity ``Ne 3) then
    if isNatOrInt (e.getArg! 0) then omegaAtoms (e.getArg! 2) (omegaAtoms (e.getArg! 1) acc)
    else acc
  else if e.isAppOfArity ``LE.le 4 || e.isAppOfArity ``LT.lt 4 || e.isAppOfArity ``GE.ge 4 ||
      e.isAppOfArity ``GT.gt 4 then
    if isNatOrInt (e.getArg! 0) then omegaAtoms (e.getArg! 3) (omegaAtoms (e.getArg! 2) acc)
    else acc
  else if e.isAppOfArity ``HAdd.hAdd 6 || e.isAppOfArity ``HSub.hSub 6 then
    omegaAtoms (e.getArg! 5) (omegaAtoms (e.getArg! 4) acc)
  else if e.isAppOfArity ``HMul.hMul 6 then
    let a := e.getArg! 4
    let b := e.getArg! 5
    if isNatNum a || a.int?.isSome then omegaAtoms b acc
    else if isNatNum b || b.int?.isSome then omegaAtoms a acc
    else omegaAtoms b (omegaAtoms a (add acc e))
  else if e.isAppOfArity ``HDiv.hDiv 6 || e.isAppOfArity ``HMod.hMod 6 then
    let b := e.getArg! 5
    if isNatNum b || b.int?.isSome then omegaAtoms (e.getArg! 4) acc
    else omegaAtoms b (omegaAtoms (e.getArg! 4) (add acc e))
  else if e.isAppOfArity ``HPow.hPow 6 then
    if isNatNum (e.getArg! 5) then omegaAtoms (e.getArg! 4) acc
    else omegaAtoms (e.getArg! 5) (add acc e)
  else if e.isAppOfArity ``Nat.cast 3 || e.isAppOfArity ``Neg.neg 3 then omegaAtoms e.appArg! acc
  else if e.isAppOfArity ``Nat.succ 1 || e.isAppOfArity ``Int.toNat 1 ||
      e.isAppOfArity ``Int.natAbs 1 then omegaAtoms e.appArg! acc
  else if e.isAppOfArity ``Min.min 4 || e.isAppOfArity ``Max.max 4 then
    omegaAtoms (e.getArg! 3) (omegaAtoms (e.getArg! 2) acc)
  else if e.isAppOfArity ``Dvd.dvd 4 then
    omegaAtoms (e.getArg! 3) (omegaAtoms (e.getArg! 2) acc)
  else if e.isAppOfArity ``Fin.val 2 then omegaAtoms (e.getArg! 0) (add acc e)
  else if isNatNum e || e.int?.isSome || e.isConstOf ``True || e.isConstOf ``False then acc
  else if e.isAppOfArity ``OfNat.ofNat 3 then acc
  else add acc e

end SepImpl

namespace SepImpl

open Lean Meta

/-- The sides of a relation `a R b` (also under `¬`): `(a, b)`. -/
meta def relSides (t : Lean.Expr) : Option (Lean.Expr × Lean.Expr) :=
  let t := if t.isAppOfArity ``Not 1 then t.appArg! else t
  if t.isAppOfArity ``Eq 3 || t.isAppOfArity ``Ne 3 then some (t.getArg! 1, t.getArg! 2)
  else if t.isAppOfArity ``LE.le 4 || t.isAppOfArity ``LT.lt 4 || t.isAppOfArity ``GE.ge 4 ||
      t.isAppOfArity ``GT.gt 4 then some (t.getArg! 2, t.getArg! 3)
  else none

/-- Close the goal `a R b` of numbers with a fact `a' R b'` with the same relation that shares a
side with it (`a' = a` or `b' = b` as terms) and whose other side is equal to the goal's up to
reducible unfolding, after unfolding the definition at the head of one of the two sides once
(`hfit : f n < 2 ^ w` for the goal `body n < 2 ^ w`, where `body n` is the definition of `f n`).
Each fact gets `n` thousand heartbeats, and all of them `total` thousand. -/
meta def assumptionOneSide (g : MVarId) (tgt : Lean.Expr) (n total : ℕ) (salt : UInt64 := 0) :
    MetaM Bool :=
    g.withContext do
  let some (a, b) := relSides tgt | return false
  let neg := tgt.isAppOfArity ``Not 1
  let head := (if neg then tgt.appArg! else tgt).getAppFn.constName?
  let h0 ← IO.getNumHeartbeats
  for d in (← getLCtx).foldl (fun acc d => acc.push d) (#[] : Array LocalDecl) |>.reverse do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ty.isAppOfArity ``Not 1 != neg then continue
    if (if neg then ty.appArg! else ty).getAppFn.constName? != head then continue
    let some (a', b') := relSides ty | continue
    let (x, y) ← if a' == a then pure (b, b') else if b' == b then pure (a, a') else continue
    let used := (← IO.getNumHeartbeats) - h0
    if used ≥ total * 1000 then return false
    -- a comparison that failed before (in this declaration) fails again
    let key := mixHash salt (mixHash (hash x) (hash y))
    if (← WordRAM.FastOmega.oneSideFails.get).contains key then
      continue
    let s ← saveState
    let close : MetaM Bool := withReducibleAndInstances do
      if ← isDefEq x y then return true
      if let some y' ← withDefault (unfoldDefinition? y) then
        if ← isDefEq x y' then return true
      if let some x' ← withDefault (unfoldDefinition? x) then
        if ← isDefEq x' y then return true
      return false
    let ok ← tryCatchRuntimeEx
      (withCurrHeartbeats <|
        withTheReader Core.Context
          (fun c => { c with maxHeartbeats := min (n * 1000) (total * 1000 - used) }) close)
      (fun _ => pure false)
    if ok then
      -- The fact proves the goal: the two are equal up to unfolding definitions.
      g.assign (← mkExpectedTypeHint d.toExpr tgt)
      return true
    s.restore
    -- (only a comparison that had its whole budget)
    if total * 1000 - used ≥ n * 1000 then
      WordRAM.FastOmega.oneSideFails.modify (·.insert key)
  return false

/-- `assumption` on `g` with a heartbeat budget of `n` thousand for each fact and `total`
thousand in all: the facts are tried from the last one, as `assumption` does, and a fact whose
comparison with the goal runs out of its budget is skipped. -/
meta def assumptionEach (g : MVarId) (n total : ℕ) (sameHead : Bool := false) : MetaM Bool :=
    g.withContext do
  let tgt ← instantiateMVars (← g.getType)
  let head := tgt.getAppFn.constName?
  let ds := (← getLCtx).foldl (fun acc d => acc.push d) (#[] : Array LocalDecl)
  let h0 ← IO.getNumHeartbeats
  for d in ds.reverse do
    if d.isImplementationDetail then continue
    if sameHead then
      if (← instantiateMVars d.type).getAppFn.constName? != head then continue
    let used := (← IO.getNumHeartbeats) - h0
    if used ≥ total * 1000 then return false
    let s ← saveState
    let ok ← tryCatchRuntimeEx
      (withCurrHeartbeats <|
        withTheReader Core.Context
          (fun c => { c with maxHeartbeats := min (n * 1000) (total * 1000 - used) })
          (isDefEq d.type tgt))
      (fun _ => pure false)
    if ok then
      g.assign d.toExpr
      return true
    s.restore
  return false

end SepImpl

namespace SepImpl

open Lean Meta in
/-- The head of a fact for `assumptionHead`: `≥`, `>` as `≤`, `<`, and `≠` as `¬`, which
reducible unfolding relates. -/
meta def factHead (t : Lean.Expr) : Option Name :=
  match t.getAppFn.constName? with
  | some ``GE.ge => some ``LE.le
  | some ``GT.gt => some ``LT.lt
  | some ``Ne => some ``Not
  | n => n

open Lean Meta in
/-- `with_reducible assumption`, but a fact is compared with the goal only when it is the same
term, or when the heads of the two do not show that they differ: two different heads among
`=`, `≤`, `<`, `¬`, `∧`, `∨`, `↔` (with `≥`, `>`, `≠` read as `≤`, `<`, `¬`) cannot become
equal by reducible unfolding. -/
meta def assumptionHead (g : MVarId) : MetaM Bool := g.withContext do
  let t ← instantiateMVars (← g.getType)
  let rigid := [``Eq, ``LE.le, ``LT.lt, ``Not, ``And, ``Or, ``Iff]
  let ht := factHead t
  for d in (← getLCtx).decls.toArray.reverse do
    let some d := d | continue
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ty == t then
      g.assign d.toExpr
      return true
    let hd := factHead ty
    if let (some a, some b) := (ht, hd) then
      if a != b && rigid.contains a && rigid.contains b then continue
    if ← withReducible (isDefEq ty t) then
      g.assign d.toExpr
      return true
  return false

/-- Whether `t` (or the fact it negates) is a relation `=`, `≠`, `≤`, `<`, `≥`, `>` of `ℕ` or
`ℤ`: the goals for which `sep_assumption` looks for a fact that shares one side. -/
meta def relNumGoal (t : Lean.Expr) : Bool :=
  let t' := if t.isAppOfArity ``Not 1 then t.appArg! else t
  let rel := t'.isAppOfArity ``Eq 3 || t'.isAppOfArity ``Ne 3 || t'.isAppOfArity ``LE.le 4 ||
    t'.isAppOfArity ``LT.lt 4 || t'.isAppOfArity ``GE.ge 4 || t'.isAppOfArity ``GT.gt 4
  rel && ((t'.getArg! 0).isConstOf ``Nat || (t'.getArg! 0).isConstOf ``Int)

end SepImpl

open Lean Elab Tactic SepImpl in
/-- `assumption` up to reducible unfolding; failing that, `assumption` with all unfolding, where
each fact has its own small heartbeat budget (`2000`): a fact that matches the goal only after
unfolding definitions matches quickly, and a fact whose comparison unfolds large terms is
skipped. -/
elab "sep_assumption" : tactic => do
  let s ← saveState
  try
    unless ← assumptionHead (← getMainGoal) do
      throwError "sep_assumption: no fact is the goal"
    replaceMainGoal []
  catch _ =>
    s.restore
    let g ← getMainGoal
    let t ← instantiateMVars (← g.getType)
    let t' := if t.isAppOfArity ``Not 1 then t.appArg! else t
    let rel := t'.isAppOfArity ``Eq 3 || t'.isAppOfArity ``Ne 3 || t'.isAppOfArity ``LE.le 4 ||
      t'.isAppOfArity ``LT.lt 4 || t'.isAppOfArity ``GE.ge 4 || t'.isAppOfArity ``GT.gt 4
    if rel then
      let ty := t'.getArg! 0
      if ty.isConstOf ``Nat || ty.isConstOf ``Int then
        -- `sep_omega` handles the facts that differ by arithmetic. What is left is a fact that
        -- shares one side with the goal and differs on the other by unfolding.
        -- in the side condition discharger, this comes after `omega`
        if (← getOptions).getBool `wordram.sepCascade false then
          throwError "sep_assumption: no fact matches the goal"
        let salt := hash ((← Term.getDeclName?).getD .anonymous)
        unless ← assumptionOneSide g t 20 200 salt do
          throwError "sep_assumption: no fact matches the goal"
        replaceMainGoal []
        return
    unless ← assumptionEach g 2000 sideBudget (sameHead := true) do
      throwError "sep_assumption: no fact matches the goal"
    replaceMainGoal []

namespace SepImpl

open Lean Meta

/-- The facts among `hyps` that can matter to `omega` for the negated goal `seed`, or `none` if
`seed` has no atom. A fact matters when it shares an atom with the goal, or with a fact that
matters. An atom of more than `hub` facts (such as `2 ^ w`, in every bound of a word) does not
link facts: through it every fact would matter. A fact all of whose atoms are such atoms of the
goal matters, and so does a fact with no atom (such as `False`). -/
meta def omegaFacts (hyps : Array Lean.Expr) (seed : Lean.Expr) (hub : Nat := 5)
    (super : Nat := 12) (noAtoms : Bool := false) : MetaM (Option (Array Lean.Expr)) := do
  let seedAtoms := omegaAtoms seed #[]
  if seedAtoms.isEmpty && !noAtoms then return none
  let mut infos : Array (Lean.Expr × Array Lean.Expr) := #[]
  let mut cnt : Std.HashMap Lean.Expr Nat := {}
  for h in hyps do
    let ty ← instantiateMVars (← inferType h)
    let as := omegaAtoms ty #[]
    infos := infos.push (h, as)
    for a in as do cnt := cnt.insert a (cnt.getD a 0 + 1)
  let mut rel : Std.HashSet Lean.Expr := {}
  for a in seedAtoms do rel := rel.insert a
  let mut keep : Array Bool := infos.map fun (_, as) => as.isEmpty
  let mut changed := true
  while changed do
    changed := false
    for i in [:infos.size] do
      if keep[i]! then continue
      let as := infos[i]!.2
      let nonhub := as.filter fun a => cnt.getD a 0 ≤ hub
      -- an atom of the goal links unless it is in more than `super` facts
      let viaSeed := as.any fun a => seedAtoms.contains a && cnt.getD a 0 ≤ super
      let ok := viaSeed || (if nonhub.isEmpty then as.all rel.contains else nonhub.any rel.contains)
      if ok then
        keep := keep.set! i true
        changed := true
        for a in nonhub do rel := rel.insert a
  let mut out : Array Lean.Expr := #[]
  for i in [:infos.size] do
    if keep[i]! then out := out.push infos[i]!.1
  return some out

/-- Run `WordRAM.FastOmega.omega` on `facts` for the goal `m` (whose type is `False`), then again on
only the facts that its proof uses: the second proof has fewer atoms, so the kernel checks it
faster. The first proof stays when the second run fails. -/
meta def omegaShrink (facts : List Lean.Expr) (m : MVarId) (cfg : Omega.OmegaConfig) :
    MetaM Unit := do
  let type ← m.getType
  let m₁ ← mkFreshExprSyntheticOpaqueMVar type
  WordRAM.FastOmega.omega facts m₁.mvarId! cfg
  let p₁ ← instantiateMVars m₁
  let used := (Lean.collectFVars {} p₁).fvarSet
  let facts' := facts.filter fun h => h.isFVar && used.contains h.fvarId!
  if facts'.length == facts.length then m.assign p₁; return
  let s ← saveState
  let m₂ ← mkFreshExprSyntheticOpaqueMVar type
  try
    WordRAM.FastOmega.omega facts' m₂.mvarId! cfg
    m.assign (← instantiateMVars m₂)
  catch _ =>
    s.restore
    m.assign p₁

/-- Run `omega` on `g` with only the facts that can matter (`omegaFacts`); `false` (and `g` as it
was) if there is no smaller set of facts or `omega` fails on it. -/
meta def omegaPruned (g : MVarId) (cfg : Omega.OmegaConfig) : MetaM Bool := do
  let s ← saveState
  let isFalse := (← whnfR (← g.getType)).isFalse
  let some g' ← g.falseOrByContra | return false
  let ok ← g'.withContext do
    let hyps ← getLocalHyps
    if isFalse || hyps.isEmpty then return false
    let seed ← instantiateMVars (← inferType hyps.back!)
    let some fs ← omegaFacts hyps seed 5 12 false | return false
    if fs.size ≥ hyps.size then return false
    let type ← g'.getType
    let m ← mkFreshExprSyntheticOpaqueMVar type
    try
      omegaShrink fs.toList m.mvarId! cfg
      let e ← mkAuxTheorem type (← instantiateMVars m) (zetaDelta := true)
      g'.assign e
      return true
    catch _ => return false
  unless ok do s.restore
  return ok

/-- Run `omega` on all the facts of the context, using `WordRAM.FastOmega.omega`, which shares the
parts of its proofs. -/
meta def omegaAll (g : MVarId) (cfg : Omega.OmegaConfig) : MetaM Unit := do
  let some g ← g.falseOrByContra | return ()
  g.withContext do
    let type ← g.getType
    let g' ← mkFreshExprSyntheticOpaqueMVar type
    let hyps := (← getLocalHyps).toList
    omegaShrink hyps g'.mvarId! cfg
    let e ← mkAuxTheorem type (← instantiateMVarsProfiling g') (zetaDelta := true)
    g.assign e

end SepImpl

/-- Faster `omega` for large contexts. It first tries a hypothesis equal to the goal, then runs
`omega` with shared proof terms on the facts linked to the goal, then on all facts, and at the end
tries the hypotheses up to instances. It proves the same goals as `omega`, faster on large
contexts. -/
syntax (name := wr_omega) "wr_omega" Lean.Parser.Tactic.optConfig : tactic

open Lean Elab Tactic SepImpl in
/-- Run `wr_omega`: first a fact equal to the goal, then `omegaPruned` on the facts that can matter
for the goal (a smaller problem gives a smaller proof, and the kernel checks it faster), then
`omegaAll` on all the facts, and at the end the hypotheses up to instances. -/
@[tactic wr_omega] meta def evalOmegaPruned : Tactic
  | `(tactic| wr_omega%$tk $cfg:optConfig) => do
    unless cfg.raw.getNumArgs == 0 || cfg.raw[0].getNumArgs == 0 do
      evalTactic (← `(tactic| omega%$tk $cfg:optConfig))
      return
    -- a fact that is the goal itself (the same term)
    let found ← withMainContext do
      let t ← instantiateMVars (← getMainTarget)
      (← getLCtx).findDeclRevM? fun d => do
        if d.isImplementationDetail then return none
        return if (← instantiateMVars d.type) == t then some d.fvarId else none
    if let some f := found then
      closeMainGoal `wr_omega (mkFVar f)
      return
    let g ← getMainGoal
    if ← omegaPruned g {} then
      replaceMainGoal []
    else
      recordExtraModUse (isMeta := false) `Init.Omega
      try
        liftMetaFinishingTactic fun g => omegaAll g {}
      catch ex =>
        -- outside the cascade (which tries `sep_assumption` itself), a fact that is the goal up to
        -- instances
        if (← getOptions).getBool `wordram.sepCascade false then throw ex
        let s ← saveState
        try Meta.withReducibleAndInstances (evalAssumption tk)
        catch _ =>
          s.restore
          throw ex
  | _ => throwUnsupportedSyntax

open Lean Elab Tactic SepImpl in
/-- Run `wr_omega` with the facts that it misses about quotients of natural numbers
(`addArithFacts`). The tactics run it for every side condition of arithmetic. -/
elab "sep_omega" : tactic => do
  let g ← addArithFacts (← getMainGoal) false
  replaceMainGoal [g]
  evalTactic (← `(tactic| wr_omega))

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
  evalTactic (← `(tactic| wr_omega))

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

/-- The variables of `e`, with those of the values of its local definitions (again and again):
the variables `e` stands for once the definitions are unfolded. -/
meta def fvarsThroughLets (e : Lean.Expr) : MetaM Lean.FVarIdSet := do
  let mut seen : Lean.FVarIdSet := {}
  let mut todo := (Lean.collectFVars {} (← instantiateMVars e)).fvarIds
  while h : todo.size > 0 do
    let f := todo[todo.size - 1]
    todo := todo.pop
    if seen.contains f then continue
    seen := seen.insert f
    if let some v ← f.getValue? then
      todo := todo ++ (Lean.collectFVars {} (← instantiateMVars v)).fvarIds
  return seen

/-- Substitute in `g` the equations `x = e` (or `e = x`) of the context whose variable `x` is
in the goal, or whose other side `e` has a variable of the goal (the ones that `substChanges`
looks for; local definitions count by the variables of their values), again and again while the goal changes; `none` when there is none. The other
equations cannot change the goal or its link to the facts. -/
meta def substGoalVars (g : MVarId) : MetaM (Option MVarId) := do
  let mut g := g
  let mut done := false
  for _ in [:32] do
    let next ← g.withContext do
      let tgtVars ← fvarsThroughLets (← g.getType)
      for d in (← getLCtx) do
        if d.isImplementationDetail || d.isLet then continue
        let ty ← instantiateMVars d.type
        let some (_, a, b) := ty.eq? | continue
        let ok (x e : Lean.Expr) : MetaM Bool := do
          if !x.isFVar then return false
          if (← x.fvarId!.getDecl).isLet then return false
          if !tgtVars.contains x.fvarId! &&
              !((← fvarsThroughLets e).toList.any tgtVars.contains) then return false
          return !e.containsFVar x.fvarId!
        if (← ok a b) || (← ok b a) then
          if let some g' ← observing? (Lean.Meta.subst g d.fvarId) then return some g'
      return none
    match next with
    | some g' => g := g'; done := true
    | none => break
  return if done then some g else none

open Lean Elab Tactic in
/-- `substGoalVars` on the main goal; fails when it substitutes nothing. -/
elab "sep_subst_goal" : tactic => do
  let some g' ← substGoalVars (← getMainGoal) | throwError "sep_subst_goal: nothing to substitute"
  replaceMainGoal [g']

/-- Whether `sep_subst_goal` can substitute in the context of `g`: whether a fact `x = e` or
`e = x` has a variable `x` that is not in `e` and relates to the goal (checked on the form of the
facts only). -/
meta def substChanges (g : MVarId) : MetaM Bool := g.withContext do
  let tgtVars ← fvarsThroughLets (← g.getType)
  for d in (← getLCtx) do
    if d.isImplementationDetail || d.isLet then continue
    let ty ← instantiateMVars d.type
    if let some (_, a, b) := ty.eq? then
      let ok (x e : Lean.Expr) : MetaM Bool := do
        if !x.isFVar then return false
        if (← x.fvarId!.getDecl).isLet then return false
        -- a variable of the goal, or one whose value mentions a variable of the goal:
        -- substituting the others changes neither the goal nor its link to the facts
        if !tgtVars.contains x.fvarId! &&
            !((← fvarsThroughLets e).toList.any tgtVars.contains) then return false
        return !e.containsFVar x.fvarId!
      if (← ok a b) || (← ok b a) then return true
  return false

/-- The side condition discharger: `assumption`, then `omega`, then `omega` after the length
lemmas of lists (the simp set `sep_len`, on the goal and its hypotheses), then `omega` with
`0 < 2 ^ w`; for an equation, `rfl`; for an equation (or `≠`), `simp`, then `simp [*]` (with
the hypotheses; for lists this is the last step); then, for an order or an equation of numbers,
`polySide` (products), and for an order `wram_fit_core`, then `nlinarith` if the goal has a
product of two unknowns. Each tactic has the heartbeat budget `sideBudget`, so a side condition
out of reach fails fast and stays as a goal. A side condition that fails costs the budgets of
the tactics that it reaches, so the costly ones (`wram_fit_core`, `nlinarith`) run only on the
goals that they are for. -/
meta def trySideCore (g : MVarId) : TacticM Bool := do
  let t ← instantiateMVars (← g.getType)
  if t.hasExprMVar then return false
  if ← runTac g (← `(tactic| sep_assumption)) then return true
  if ← runTac g (← `(tactic| sep_omega)) then return true
  if relNumGoal t then
    if ← withTheReader Core.Context
        (fun ctx => { ctx with options := ctx.options.setBool `wordram.sepCascade false })
        (runTac g (← `(tactic| sep_assumption))) then return true
  if t.containsConst (· == ``List.length) then
    if ← runTac g (← `(tactic| (simp only [sep_len] at * <;> sep_omega))) then return true
  -- equations `x = e` of the context with a variable side (such as `ρ = ρ₀` of a rule's
  -- entailment) are substituted, then the goal is tried again
  if ← substChanges g then
    if ← runTac g (← `(tactic| (sep_subst_goal <;> first | sep_assumption | sep_omega))) then
      return true
  -- a fact `d a₁ … aₖ` of a definition `d` (such as a relation by cases): unfolded once by its
  -- equations, then tried again
  if let some d := t.getAppFn.constName? then
    if (← getEnv).contains d && !(← isInstance d) &&
        !([``Eq, ``Ne, ``Not, ``And, ``Or, ``Iff, ``LE.le, ``LT.lt, ``True, ``False].contains d) &&
        ((← getConstInfo d).isDefinition) then
      let id := mkIdent d
      if ← runTac g (← `(tactic| (simp only [$id:ident] <;>
          first | sep_assumption | sep_omega | simp [*]))) then return true
  -- a fact `∀ i < n, …` (such as `∀ j < R, u j = vals j` from `∀ j < R, u j = u' j` and
  -- `∀ j < R, u' j = vals j`): the facts of the context rewrite it, with bounds by `sep_omega`
  if t.isForall then
    if ← runTac g (← `(tactic| (intros; simp (disch := sep_omega) [*]))) then return true
  -- `Function.update f a v b` and `l.getD i d` are rewritten first (the facts `b ≠ a` and
  -- `i < l.length` by `sep_omega`), then the goal is tried again
  if t.containsConst (· == ``Function.update) then
    if ← runTac g (← `(tactic| (sep_update <;>
        first | sep_assumption | sep_omega | (simp only [sep_len] at * <;> sep_omega) | simp [*]))) then
      return true
  if t.containsConst (· == ``List.getD) then
    if ← runTac g (← `(tactic| (simp (disch := sep_omega) only [List.getD_eq_getElem] <;>
        first | rfl | sep_assumption | sep_omega | simp [*]))) then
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
  -- `wr_nlinarith` only where a product of two unknowns makes `omega` incomplete: on the other
  -- goals that are left it spends its whole budget and fails
  unless hasVarProduct t do return false
  runTac g (← `(tactic| wr_nlinarith))

/-- Run `trySideCore` with `wordram.sepCascade` enabled. -/
meta def trySide (g : MVarId) : TacticM Bool :=
  withTheReader Core.Context
    (fun ctx => { ctx with options := ctx.options.setBool `wordram.sepCascade true })
    (trySideCore g)

end SepImpl

end WordRAM
