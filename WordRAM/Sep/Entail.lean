module

public import WordRAM.Sep.TacticBase

/-!
# The entailment tactic

`sep_entail` proves entailments `P ≤ R` of assertions, and `sep_frame` proves goals
`P ≤ Q * ?F` (it finds the frame `?F`). A user calls them on the goals that the rules leave (such
as the pre and post goals of `Tri.conseq`), and the step tactics call `sep_entail` at the end of a
body. Both work on the judgment `Ent` of `WordRAM/Sep/EntailRules.lean`, where both sides are flat
lists. The right side `R` is read in one of three forms: `Q * gc` or `Q * ?F` (the last factor is
the rest); `gc` somewhere inside `R`, also under a `⨆` (the rest goes there); or no `gc` at all
(then the entailment must be exact: every atom matched, and the credits equal).

1. The left side is put in normal form: products are split, `1` is dropped, a pure fact `⌜φ⌝`
   becomes a hypothesis, credits go to the pool, `⨆ x, P x` gives a new local `x`. An equation
   `x = e` with `x` a local and `e` a local or a constructor is substituted, and a fact that is
   false or equates two different constructors closes the goal.
2. The right side is taken part by part: a product is split, `1` and `gc` are dropped, `$ z`
   is taken from the pool, `⨆ x, R x` gets a metavariable for `x` (one for each component of a
   product type), and `⌜φ⌝` gives a goal `φ`. Equalities of list literals and of `argRegs` are
   split into equalities of elements, and those that unification closes are closed at once
   (this is how the metavariables of `⨆` get their values); the others wait until the end.
3. An atom of the right side is cancelled against an atom of the left side: first one that is
   equal, then one with the same head whose arguments are equal by unification or (for
   arguments of type `ℕ`) by `sep_omega`, also after rewriting `Function.update` and `getD`,
   then one with the same head and equal `ℕ` arguments, whose other arguments then must be
   shown equal by the user. An atom whose head is a local is matched by unification. An atom that
   matches nothing is kept.
4. At the end the left atoms go to `gc` (each needs an `Affine` instance) and the pool must not
   be a debt (`0 ≤ c`); or, for `sep_frame`, they are the frame.

The pure goals that wait, and the credit goal, are tried by the side-condition discharger
`trySide` of `WordRAM/Sep/TacticBase.lean` (point 8 of the guide in `WordRAM/Sep/Tactic.lean`).
What is not closed is left to the user: pure goals, the credit goal, metavariables of `⨆` that
nothing fixed, and `$ c * Hs.prod ≤ U.prod * gc` for the atoms `U` that matched nothing.
-/

public section

namespace WordRAM

namespace SepImpl

open Lean Meta Elab Tactic

/-! ### Parts of an assertion -/

/-- The kinds of parts of an assertion. -/
inductive Part where
  | mul (a b : Lean.Expr)
  | one
  | pure (φ : Lean.Expr)
  | credits (z : Lean.Expr)
  | iSup (f : Lean.Expr)
  | prod (L : Lean.Expr)
  | gc
  | bot
  | atom

/-- The kind of a part. -/
meta def classify (X : Lean.Expr) : MetaM Part := do
  let X ← instantiateMVars X
  match_expr X with
  | HMul.hMul _ _ _ _ a b => return .mul a b
  | OfNat.ofNat _ n _ => return if n.rawNatLit? == some 1 then .one else .atom
  | One.one _ _ => return .one
  | Assn.emp => return .one
  | Assn.pure φ => return .pure φ
  | Assn.credits z => return .credits z
  | iSup _ _ _ f => return .iSup f
  | List.prod _ _ _ L => return .prod L
  | Assn.gc => return .gc
  | Bot.bot _ _ => return .bot
  | _ => return .atom

/-- The arguments of an `Ent` goal. -/
meta def entArgs? (t : Lean.Expr) : Option (Array Lean.Expr) :=
  if t.isAppOfArity ``Ent 5 then some t.getAppArgs else none

/-! ### State -/

/-- What the entailment tactic collects on the way. -/
structure EntSt where
  /-- Pure goals that wait until the end. -/
  postponed : Array MVarId := #[]
  /-- Metavariables for the values of `⨆`. -/
  witnesses : Array MVarId := #[]
  /-- Goals for the user. -/
  user : Array MVarId := #[]
  /-- How many atoms were put back in a row. -/
  laters : ℕ := 0
  /-- The index in the local context of the first local made by opening a `⨆` on the left.
  The locals from it on are made by the entailment, and may be substituted. -/
  minIdx : Option ℕ := none

/-- The monad of the entailment tactic. -/
abbrev EntM := StateRefT EntSt TacticM

/-! ### Pure facts -/

/-- Put a pure goal aside. -/
meta def postpone (φ : Lean.Expr) : EntM Lean.Expr := do
  let m ← mkFreshExprSyntheticOpaqueMVar φ
  modify fun s => { s with postponed := s.postponed.push m.mvarId! }
  return m

mutual
/-- A proof of `φ`, where the parts that unification does not close are put aside. -/
meta partial def solvePure (φ : Lean.Expr) : EntM Lean.Expr := do
  let φ ← instantiateMVars φ
  match_expr φ with
  | True => return mkConst ``True.intro
  | And a b => return mkApp4 (mkConst ``And.intro) a b (← solvePure a) (← solvePure b)
  | Eq α a b =>
    if a.isAppOfArity ``argRegs 1 && b.isAppOfArity ``argRegs 1 then
      let h ← solvePure (← mkEq a.appArg! b.appArg!)
      return ← mkAppM ``argRegs_congr #[h]
    if let some la ← reduceList? a then
      if let some lb ← reduceList? b then
        if la.length == lb.length then
          return ← listEq (α.appArg!) la lb
    if ← withReducible (isDefEq a b) then return ← mkEqRefl a
    postpone φ
  | _ => postpone φ

/-- A proof that two list literals of the same length are equal. -/
meta partial def listEq (α : Lean.Expr) : List Lean.Expr → List Lean.Expr → EntM Lean.Expr
  | x :: xs, y :: ys => do
    let x ← instantiateMVars x
    let y ← instantiateMVars y
    -- position by position: an element with unknowns inside a term (`?xs.length`) waits until
    -- the atoms are matched, so that a length does not choose the list
    let h₁ ← if (x.hasExprMVar || y.hasExprMVar) && !x.isMVar && !y.isMVar then
        postpone (← mkEq x y)
      else solvePure (← mkEq x y)
    let h₂ ← listEq α xs ys
    mkAppM ``list_cons_congr #[h₁, h₂]
  | _, _ => do mkEqRefl (← mkListLit α [])
end

/-- A value for `⨆`: a metavariable, or a tuple of metavariables for a product type. -/
meta partial def mkWitness (α : Lean.Expr) (n : Name) : EntM Lean.Expr := do
  let α' ← whnfR α
  match_expr α' with
  | Prod a b => mkAppM ``Prod.mk #[← mkWitness a n, ← mkWitness b n]
  | _ =>
    let m ← mkFreshExprMVar α (userName := n)
    modify fun s => { s with witnesses := s.witnesses.push m.mvarId! }
    return m

/-! ### Matching atoms -/

/-- A proof of `f as' = f as` from proofs of the arguments that differ. -/
meta def congrProof (f : Lean.Expr) (as' as : Array Lean.Expr) (eqs : Array (Option Lean.Expr)) :
    MetaM (Option Lean.Expr) := do
  try
    let mut acc ← mkEqRefl f
    for i in [:as.size] do
      match eqs[i]! with
      | none => acc ← mkCongrFun acc as[i]!
      | some h => acc ← mkCongr acc h
    let _ := as'
    return some acc
  catch _ => return none

/-- Try to show `A' = A` for two atoms with the same head: each pair of arguments is equal by
unification, or (type `ℕ`) by `omega`, or (with `allowUser`, other types) by a goal for the
user. -/
meta def tryArgs (g : MVarId) (A' A : Lean.Expr) (allowUser : Bool) : EntM (Option Lean.Expr) :=
  g.withContext do
  let some n := A.getAppFn.constName? | return none
  unless A'.getAppFn.constName? == some n do return none
  let as' := A'.getAppArgs
  let as := A.getAppArgs
  unless as'.size == as.size do return none
  let s ← Meta.saveState
  let st0 ← get
  let mut eqs : Array (Option Lean.Expr) := #[]
  let mut newUser : Array MVarId := #[]
  let mut ok := true
  for a' in as', a in as do
    if ← withReducible (isDefEq a' a) then
      eqs := eqs.push none
      continue
    let a' ← instantiateMVars a'
    let a ← instantiateMVars a
    if a'.hasExprMVar || a.hasExprMVar then
      ok := false; break
    let isNat ← isDefEq (← inferType a) natTy
    let m ← mkFreshExprSyntheticOpaqueMVar (← mkEq a' a)
    if isNat then
      if FastOmega.natDiffConst a' a then
        ok := false; break
      if ← runTac m.mvarId! (← `(tactic| sep_omega)) then
        eqs := eqs.push (some m); continue
      -- `Function.update f a v b`, rewritten when `sep_omega` decides `b = a`
      if a'.containsConst (· == ``Function.update) || a.containsConst (· == ``Function.update) then
        if ← runTac m.mvarId! (← `(tactic| (sep_update <;> first | rfl | sep_omega))) then
          eqs := eqs.push (some m); continue
      -- `l.getD i d` against `l[i]` (the value of a load), with `i < l.length` by `sep_omega`
      if a'.containsConst (· == ``List.getD) || a.containsConst (· == ``List.getD) then
        if ← runTac m.mvarId! (← `(tactic| (simp (disch := sep_omega) only
            [List.getD_eq_getElem] <;> first | rfl | sep_omega))) then
          eqs := eqs.push (some m); continue
      ok := false; break
    else if allowUser then
      unless ← trySide m.mvarId! do newUser := newUser.push m.mvarId!
      eqs := eqs.push (some m)
    else
      ok := false; break
  if ok then
    if let some pf ← congrProof A'.getAppFn as' as eqs then
      modify fun st => { st with user := st.user ++ newUser }
      return some pf
  s.restore
  set st0
  return none

/-- Find an atom of `hs` equal to `A`: its index and a proof `hs[i] = A`. -/
meta def findMatch (g : MVarId) (hs : List Lean.Expr) (A : Lean.Expr) :
    EntM (Option (ℕ × Lean.Expr)) := g.withContext do
  let hsA := hs.toArray
  for i in [:hsA.size] do
    if ← withNewMCtxDepth (withReducible (isDefEq hsA[i]! A)) then
      return some (i, ← mkEqRefl A)
  for i in [:hsA.size] do
    if let some pf ← tryArgs g hsA[i]! A false then return some (i, pf)
  for i in [:hsA.size] do
    if let some pf ← tryArgs g hsA[i]! A true then return some (i, pf)
  -- an atom whose head is a local (such as `X ?a` of a `⨆` against `X a`): by unification
  if !A.getAppFn.isConst && (← instantiateMVars A).hasExprMVar then
    for i in [:hsA.size] do
      if !hsA[i]!.getAppFn.isConst && (← withReducible (isDefEq hsA[i]! A)) then
        return some (i, ← mkEqRefl A)
  return none

/-! ### The loop -/

/-- The new goal `Ent c Hs Qs U F` for the premise `h` of a rule. -/
meta def entPrem (find : Name → MetaM Lean.Expr) (c : Lean.Expr) (hs qs us : List Lean.Expr)
    (F : Lean.Expr) : MetaM MVarId := do
  let t ← mkAppM ``Ent #[c, ← mkListLit assnTy hs, ← mkListLit assnTy qs,
    ← mkListLit assnTy us, F]
  premGoal (← find `h) (some t)

/-- Split a hypothesis `h : x :: xs = y :: ys` (lists written out) into equations of the
elements; an equation `a = a` is dropped. The others keep the name of `h`. Then each equation
whose side is a local of index at least `minIdx` substitutes it. -/
meta partial def splitSubstEq (m : MVarId) (h : FVarId) (minIdx : ℕ) : MetaM MVarId := do
  let nm ← m.withContext h.getUserName
  -- split, with fresh names
  let rec split (m : MVarId) (h : FVarId) (k : ℕ) : MetaM (MVarId × ℕ) := m.withContext do
    let t ← instantiateMVars (← h.getType)
    let some (_, a, b) := t.eq? | return (m, k)
    if a.isAppOfArity ``List.cons 3 && b.isAppOfArity ``List.cons 3 then
      let pf ← mkAppM ``List.cons.inj #[mkFVar h]
      let p1 ← mkAppM ``And.left #[pf]
      let p2 ← mkAppM ``And.right #[pf]
      let m ← (← m.assert (.mkNum `sep_eq (k + 1)) (← inferType p2) p2).assert
        (.mkNum `sep_eq k) (← inferType p1) p1
      let (_, m) ← m.intro1P
      let (h2, m) ← m.intro1P
      let m ← m.tryClear h
      return ← split m h2 (k + 2)
    if a.isAppOfArity ``List.nil 1 && b.isAppOfArity ``List.nil 1 then
      return (← m.tryClear h, k)
    let m ← m.withContext do
      let (h', m) ← (← m.assert (.mkNum `sep_eq k) t (mkFVar h)).intro1P
      let _ := h'
      m.tryClear h
    return (m, k + 1)
  let (m, k) ← split m h 0
  let mut m := m
  for i in [:k] do
    let some d := (← m.getDecl).lctx.findFromUserName? (.mkNum `sep_eq i) | continue
    let t ← instantiateMVars d.type
    let some (_, a, b) := t.eq? | continue
    if ← m.withContext (isDefEq a b) then
      m ← m.tryClear d.fvarId
      continue
    -- `e` is a new local that `other` does not contain
    let isNew (e other : Lean.Expr) : MetaM Bool := do
      let .fvar x := e | return false
      let some dx := (← m.getDecl).lctx.find? x | return false
      return dx.index ≥ minIdx && !(other.containsFVar x)
    let s ← saveState
    try
      if ← isNew b a then
        m := (← substCore m d.fvarId (symm := true) (tryToSkip := true)).2
        continue
      if ← isNew a b then
        m := (← substCore m d.fvarId (symm := false) (tryToSkip := true)).2
        continue
    catch _ => s.restore
    m ← m.withContext do
      let some d := (← getLCtx).findFromUserName? (.mkNum `sep_eq i) | return m
      m.rename d.fvarId ((← getLCtx).getUnusedName nm)
  return m

/-- Close `m` when the fact `h` is an equation of two different constructors, or `False`. -/
meta def isFalseFact (h : FVarId) (m : MVarId) : MetaM Bool := m.withContext do
  let t ← instantiateMVars (← h.getType)
  if t.isConstOf ``False then
    m.assign (← mkFalseElim (← m.getType) (mkFVar h)); return true
  let some (_, a, b) := t.eq? | return false
  let (.const ca _, .const cb _) := (a.getAppFn, b.getAppFn) | return false
  let env ← getEnv
  unless env.isConstructor ca && env.isConstructor cb && ca != cb do return false
  let s ← saveState
  try
    let gs ← m.cases h
    if gs.isEmpty then return true
  catch _ => pure ()
  s.restore
  return false

/-- Whether `e` is a local or a constructor applied to locals and numerals. -/
meta def simpleVal (e : Lean.Expr) : MetaM Bool := do
  if e.isFVar then return true
  let .const n _ := e.getAppFn | return false
  unless (← getEnv).isConstructor n do return false
  return e.getAppArgs.all fun a => a.isFVar || a.nat?.isSome || !a.hasFVar

/-- Substitute the hypothesis `h : x = e` (or `e = x`) when `x` is a local that is not a `let`
and `e` is a local or a constructor (`simpleVal`), and `x` does not occur in `e`. -/
meta def substSimple (m : MVarId) (h : FVarId) : MetaM MVarId := m.withContext do
  let some (_, a, b) := (← instantiateMVars (← h.getType)).eq? | return m
  let ok (x e : Lean.Expr) : MetaM Bool := do
    unless x.isFVar do return false
    if (← x.fvarId!.getDecl).isLet then return false
    if e.containsFVar x.fvarId! then return false
    simpleVal e
  let s ← saveState
  try
    if ← ok a b then return (← substCore m h (symm := false) (tryToSkip := true)).2
    if ← ok b a then return (← substCore m h (symm := true) (tryToSkip := true)).2
  catch _ => s.restore
  return m

/-- One step on the left side: the first part of `hs` that is not an atom. -/
meta def leftStep (g : MVarId) (c : Lean.Expr) (hs qs us : List Lean.Expr) (F : Lean.Expr) :
    EntM (Option (Option MVarId)) := g.withContext do
  let hsA := hs.toArray
  for i in [:hsA.size] do
    let pre := hs.take i
    let post := hs.drop (i + 1)
    let preE ← mkListLit assnTy pre
    let postE ← mkListLit assnTy post
    let base := [(`pre, preE), (`post, postE)]
    match ← classify hsA[i]! with
    | .mul a b =>
      let find ← applyWith g ``Ent.l_mul (base ++ [(`A, a), (`B, b)])
      return some (some (← entPrem find c (pre ++ a :: b :: post) qs us F))
    | .one =>
      let find ← applyWith g ``Ent.l_one base
      return some (some (← entPrem find c (pre ++ post) qs us F))
    | .pure φ =>
      if let some (a, b) := φ.and? then
        let find ← applyWith g ``Ent.l_pure_and (base ++ [(`φ, a), (`ψ, b)])
        let pa ← mkAppM ``Assn.pure #[a]
        let pb ← mkAppM ``Assn.pure #[b]
        return some (some (← entPrem find c (pre ++ pa :: pb :: post) qs us F))
      let find ← applyWith g ``Ent.l_pure (base ++ [(`φ, φ)])
      let body ← mkAppM ``Ent #[c, ← mkListLit assnTy (pre ++ post), ← mkListLit assnTy qs,
        ← mkListLit assnTy us, F]
      let m ← premGoal (← find `h) (some (← mkArrow φ body))
      let (hφ, m) ← m.intro ((← getLCtx).getUnusedName `h)
      -- a fact that is false by its constructors (such as `Outcome.returned u = .normal`)
      -- closes the goal
      if (← isFalseFact hφ m) then return some none
      -- a fact of a `⨆` opened here: split equations of lists, substitute the new locals
      if let some k := (← get).minIdx then
        return some (some (← splitSubstEq m hφ k))
      -- `x = e` with a local `x` and `e` a local or a constructor (such as `ρ = ρ₀` or
      -- `o = .normal` in the entailment of a rule): substituted
      return some (some (← substSimple m hφ))
    | .credits z =>
      let find ← applyWith g ``Ent.l_credits (base ++ [(`z, z)])
      let c' ← if (← numVal? c) == some 0 then pure z else mkAppM ``HAdd.hAdd #[c, z]
      let m ← entPrem find (← mkAppM ``HAdd.hAdd #[c, z]) (pre ++ post) qs us F
      -- the pool `0 + z` is shown as `z`
      let t ← mkAppM ``Ent #[c', ← mkListLit assnTy (pre ++ post), ← mkListLit assnTy qs,
        ← mkListLit assnTy us, F]
      if (← numVal? c) == some 0 then
        let m' ← mkFreshExprSyntheticOpaqueMVar t
        let pr ← mkAppM ``Eq.mpr #[← mkAppM ``congrArg #[← mkFunEnt (pre ++ post) qs us F,
          ← mkAppM ``zero_add #[z]], m']
        m.assign pr
        return some (some m'.mvarId!)
      return some (some m)
    | .iSup f =>
      let find ← applyWith g ``Ent.l_iSup (base ++ [(`R, f)])
      let fty ← whnf (← inferType f)
      let (n, α) := match fty with
        | .forallE n α _ _ => (n, α)
        | _ => (`x, fty)
      let n := if f.isLambda then f.bindingName! else n
      let t ← withLocalDeclD n α fun x => do
        let body ← mkAppM ``Ent #[c, ← mkListLit assnTy (pre ++ f.beta #[x] :: post),
          ← mkListLit assnTy qs, ← mkListLit assnTy us, F]
        mkForallFVars #[x] body
      let m ← premGoal (← find `h) (some t)
      let (x, m) ← m.intro n
      if (← get).minIdx.isNone then
        let some d := (← m.getDecl).lctx.find? x | return some (some m)
        modify fun st => { st with minIdx := some d.index }
      return some (some m)
    | .prod L =>
      let some ls ← reduceList? L | continue
      let find ← applyWith g ``Ent.l_prod (base ++ [(`L, L)])
      return some (some (← entPrem find c (pre ++ ls ++ post) qs us F))
    | .bot =>
      let _ ← applyWith g ``Ent.l_bot base
      return some none
    | _ => continue
  return none
where
  /-- `fun c => Ent c Hs Qs U F`. -/
  mkFunEnt (hs qs us : List Lean.Expr) (F : Lean.Expr) : MetaM Lean.Expr := do
    withLocalDeclD `c (mkConst ``Int) fun c => do
      mkLambdaFVars #[c] (← mkAppM ``Ent #[c, ← mkListLit assnTy hs, ← mkListLit assnTy qs,
        ← mkListLit assnTy us, F])

/-- Write the products of list literals in `g` as products. -/
meta def simpProds (g : MVarId) : TacticM MVarId := do
  let s ← saveState
  try
    let gs ← Tactic.run g (evalTactic (← `(tactic|
      simp only [List.prod_cons, List.prod_nil, mul_one, one_mul])))
    match gs with
    | [g'] => return g'
    | _ => s.restore; return g
  catch _ =>
    s.restore; return g

/-- Finish: the right side is empty. -/
meta def finish (g : MVarId) (c : Lean.Expr) (hs us : List Lean.Expr) (F : Lean.Expr) :
    EntM Unit := g.withContext do
  let F' ← instantiateMVars F
  if F'.isAppOfArity ``OfNat.ofNat 3 || F'.isAppOfArity ``One.one 2 then
    -- an exact entailment: no atom may be left, and the pool must be `0`
    if us.isEmpty && hs.isEmpty then
      let find ← applyWith g ``Ent.done_exact
      let hc ← cleanGoal (← premGoal (← find `hc))
      unless ← trySide hc do
        modify fun s => { s with user := s.user.push hc }
      return
    let find ← applyWith g ``Ent.done_rest_exact
    let m ← premGoal (← find `h)
    let m ← simpProds (← cleanGoal m)
    modify fun s => { s with user := s.user.push m }
    return
  if (← instantiateMVars F).isConstOf ``Assn.gc then
    if us.isEmpty then
      let hsE ← mkListLit assnTy hs
      let affTy ← mkAppM ``Affine #[← assnProd hsE]
      if let some _ ← (try some <$> synthInstance affTy catch _ => pure none) then
        let find ← applyWith g ``Ent.done_gc
        let hc ← premGoal (← find `hc)
        let hc ← cleanGoal hc
        unless ← trySide hc do
          modify fun s => { s with user := s.user.push hc }
        return
    let find ← applyWith g ``Ent.done_rest
    let m ← premGoal (← find `h)
    let m ← simpProds (← cleanGoal m)
    modify fun s => { s with user := s.user.push m }
  else
    unless us.isEmpty do
      throwError "sep_frame: these atoms are not owned:{indentExpr (← mkListLit assnTy us)}"
    let F ← instantiateMVars F
    if F.isMVar then
      F.mvarId!.assign (← assnMul (← mkAppM ``Assn.credits #[c])
        (← assnProd (← mkListLit assnTy hs)))
    let _ ← applyWith g ``Ent.done_frame

/-- Whether the pure fact `φ` on the right should wait until the parts of `rest` that are not
pure are matched: it has unknowns, and it is not an equation of lists of registers (those fix
the unknowns, so they come first). -/
meta def waitPure (φ : Lean.Expr) (rest : List Lean.Expr) : EntM Bool := do
  let φ ← instantiateMVars φ
  unless φ.hasExprMVar do return false
  unless (← get).laters ≤ rest.length do return false
  if let some (_, a, b) := φ.eq? then
    if a.isAppOfArity ``argRegs 1 && b.isAppOfArity ``argRegs 1 then return false
    if (← reduceList? a).isSome && (← reduceList? b).isSome then return false
  rest.anyM fun X => return !((← classify X) matches .pure _)

/-- Clean an `Ent` goal whose lists are written out: each part is cleaned on its own, so that the
parts that the previous step left as they were are found among the kept results of `clean`. -/
meta def cleanEnt (g : MVarId) : MetaM MVarId := g.withContext do
  let t ← instantiateMVars (← g.getType)
  let some args := entArgs? t | cleanGoal g
  let some hs ← listLit? args[1]! | cleanGoal g
  let some qs ← listLit? args[2]! | cleanGoal g
  let some us ← listLit? args[3]! | cleanGoal g
  let t' := mkAppN (mkConst ``Ent) #[← clean args[0]!, ← mkListLit assnTy (← hs.mapM (clean ·)),
    ← mkListLit assnTy (← qs.mapM (clean ·)), ← mkListLit assnTy (← us.mapM (clean ·)),
    ← clean args[4]!]
  if t' == t then return g
  g.replaceTargetDefEq t'

/-- The main loop of the entailment tactic. -/
meta partial def entLoop (g : MVarId) : EntM Unit := do
  let g ← cleanEnt g
  g.withContext do
  let t ← instantiateMVars (← g.getType)
  let some args := entArgs? t | throwError "sep_entail: not an `Ent` goal{indentExpr t}"
  let c := args[0]!
  let F := args[4]!
  let some hs ← reduceList? args[1]! |
    throwError "sep_entail: the left atoms are not a list{indentExpr args[1]!}"
  let some qs ← reduceList? args[2]! |
    throwError "sep_entail: the right parts are not a list{indentExpr args[2]!}"
  let some us ← reduceList? args[3]! |
    throwError "sep_entail: the unmatched atoms are not a list{indentExpr args[3]!}"
  if let some r ← leftStep g c hs qs us F then
    if let some g' := r then entLoop g'
    return
  match qs with
  | [] => finish g c hs us F
  | X :: rest =>
    let done (g' : MVarId) : EntM Unit := do
      modify fun s => { s with laters := 0 }
      entLoop g'
    match ← classify X with
    | .mul a b =>
      let find ← applyWith g ``Ent.r_mul [(`A, a), (`B, b)]
      done (← entPrem find c hs (a :: b :: rest) us F)
    | .one =>
      let find ← applyWith g ``Ent.r_one
      done (← entPrem find c hs rest us F)
    | .pure φ =>
      if let some (a, b) := φ.and? then
        let find ← applyWith g ``Ent.r_pure_and [(`φ, a), (`ψ, b)]
        done (← entPrem find c hs ((← mkAppM ``Assn.pure #[a]) :: (← mkAppM ``Assn.pure #[b]) ::
          rest) us F)
      else if ← waitPure φ rest then
        -- unification on this fact would guess the unknowns; match the atoms first
        modify fun s => { s with laters := s.laters + 1 }
        let find ← applyWith g ``Ent.r_later
        entLoop (← entPrem find c hs (rest ++ [X]) us F)
      else
        let find ← applyWith g ``Ent.r_pure [(`φ, φ)]
        premAssign (← find `hφ) (← solvePure φ)
        done (← entPrem find c hs rest us F)
    | .credits z =>
      let find ← applyWith g ``Ent.r_credits [(`z, z)]
      done (← entPrem find (← mkAppM ``HSub.hSub #[c, z]) hs rest us F)
    | .iSup f =>
      let fty ← whnf (← inferType f)
      let (n, α) := match fty with
        | .forallE n α _ _ => (n, α)
        | _ => (`x, fty)
      let n := if f.isLambda then f.bindingName! else n
      let x ← mkWitness α n
      let find ← applyWith g ``Ent.r_iSup [(`R, f), (`x, x)]
      done (← entPrem find c hs ((f.beta #[x]).headBeta :: rest) us F)
    | .prod L =>
      match ← reduceList? L with
      | some ls =>
        let find ← applyWith g ``Ent.r_prod [(`L, L)]
        done (← entPrem find c hs (ls ++ rest) us F)
      | none => atomStep g c hs X rest us F
    | .gc =>
      if (← instantiateMVars F).isConstOf ``Assn.gc then
        let find ← applyWith g ``Ent.r_gc
        done (← entPrem find c hs rest us F)
      else atomStep g c hs X rest us F
    | _ => atomStep g c hs X rest us F
where
  /-- An atom of the right side. -/
  atomStep (g : MVarId) (c : Lean.Expr) (hs : List Lean.Expr) (X : Lean.Expr)
      (rest us : List Lean.Expr) (F : Lean.Expr) : EntM Unit := do
    match ← findMatch g hs X with
    | some (i, hA) =>
      let pre := hs.take i
      let post := hs.drop (i + 1)
      let find ← applyWith g ``Ent.r_atom [(`pre, ← mkListLit assnTy pre),
        (`post, ← mkListLit assnTy post), (`A', hs.toArray[i]!), (`A, X)]
      premAssign (← find `hA) hA
      modify fun s => { s with laters := 0 }
      entLoop (← entPrem find c (pre ++ post) rest us F)
    | none =>
      let X' ← instantiateMVars X
      if X'.hasExprMVar && (← get).laters ≤ rest.length then
        modify fun s => { s with laters := s.laters + 1 }
        let find ← applyWith g ``Ent.r_later
        entLoop (← entPrem find c hs (rest ++ [X]) us F)
      else
        let find ← applyWith g ``Ent.r_skip
        modify fun s => { s with laters := 0 }
        entLoop (← entPrem find c hs rest (us ++ [X]) F)

/-- Whether `t` is `a = b`, `a < b` or `a > b` of `ℕ` or `ℤ`: an equation, which the side
condition discharger also tries by `exact rfl`, or a strict inequality, which `rfl` does not
prove. -/
meta def isNumRel (t : Lean.Expr) : MetaM Bool := do
  let ty? := if t.isAppOfArity ``Eq 3 then some (t.getArg! 0)
    else if t.isAppOfArity ``LT.lt 4 || t.isAppOfArity ``GT.gt 4 then some (t.getArg! 0)
    else none
  let some ty := ty? | return false
  return ty.isConstOf ``Nat || ty.isConstOf ``Int

/-- Close the goals that waited, and collect the goals for the user. A goal for the user whose
facts contradict each other is closed by `omega`. -/
meta def entFinish (st : EntSt) : TacticM (List MVarId) := do
  let mut out := []
  -- a goal whose facts contradict each other (such as `0 ≠ 0`) is closed by `omega`
  for m in st.user do
    if ← runTac m (← `(tactic| (exfalso; sep_omega))) then
      continue
    out := out ++ [m]
  for m in st.postponed do
    if ← m.isAssigned then continue
    let m ← cleanGoal m
    -- an equation whose unknowns no atom fixed is solved by unification, as a last resort
    if let some (_, a, b) := (← instantiateMVars (← m.getType)).eq? then
      if (← instantiateMVars (← m.getType)).hasExprMVar then
        if ← withReducible (isDefEq a b) then
          m.assign (← mkEqRefl a)
          continue
    -- `rfl` would guess the unknowns (`?k ≤ n` by `?k := n`). An equation or a strict
    -- inequality of numbers goes to the side condition discharger directly.
    let mt ← instantiateMVars (← m.getType)
    if !mt.hasExprMVar && !(← isNumRel mt) then
      if ← runTac m (← `(tactic| rfl)) then continue
    if ← trySide m then continue
    out := out ++ [m]
  for m in st.witnesses do
    if ← m.isAssigned then continue
    m.setKind .syntheticOpaque
    out := out ++ [m]
  return out

/-- Prove an `Ent` goal; the result is the list of goals left to the user. -/
meta def entailEnt (g : MVarId) : TacticM (List MVarId) := do
  let ((), st) ← (entLoop g).run {}
  entFinish st

/-- A proof of `R * gc ≤ R` when `gc` is a factor of `R` (also under `⨆`). -/
meta partial def absorbGc (R : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let R ← instantiateMVars R
  if R.isConstOf ``Assn.gc then return some (mkConst ``Assn.gc_mul_gc_le)
  if R.isAppOfArity ``HMul.hMul 6 then
    let A := R.getArg! 4
    let B := R.getArg! 5
    if let some h ← absorbGc B then return some (← mkAppOptM ``Assn.mul_gc_le_right #[A, B, h])
    if let some h ← absorbGc A then return some (← mkAppOptM ``Assn.mul_gc_le_left
      #[A, B, h])
    return none
  if R.isAppOfArity ``iSup 4 then
    let f := R.getArg! 3
    let .lam n α _ _ := f | return none
    let h? ← withLocalDeclD n α fun x => do
      let some h ← absorbGc (f.beta #[x]).headBeta | return none
      return some (← mkLambdaFVars #[x] h)
    let some h := h? | return none
    return some (← mkAppOptM ``Assn.iSup_mul_gc_le #[none, f, h])
  return none

/-- Turn a goal `P ≤ R` into an `Ent` goal. If `R` is `Q * gc` or `Q * ?F`, the last factor is
the rest; else if `gc` is a factor of `R`, the rest is `gc` (the `gc` in `R` is dropped on the
way); else the entailment is exact (the rest is `1`). -/
meta def toEntGoal (g : MVarId) : MetaM MVarId := g.withContext do
  -- the specifications are unfolded first, so that a `⨆` of a post is seen on either side
  let t₀ ← instantiateMVars (← g.getType)
  let t ← clean t₀.consumeMData
  let g ← if t == t₀ then pure g else g.replaceTargetDefEq t
  g.withContext do
  let some (_, _, P, R) := t.app4? ``LE.le |
    throwError "sep_entail: the goal is not `P ≤ Q * F`{indentExpr t}"
  let isPool := P.isAppOfArity ``HMul.hMul 6 &&
    (P.getArg! 4).isAppOfArity ``Assn.credits 1 && (P.getArg! 5).isAppOfArity ``List.prod 4
  let plain ← if R.isAppOfArity ``HMul.hMul 6 then do
      let F ← instantiateMVars (R.getArg! 5)
      pure (F.isConstOf ``Assn.gc || F.hasExprMVar)
    else pure false
  unless plain do
    let (F, lem, lemP, hR?) ← match ← absorbGc R with
      | some h => pure (mkConst ``Assn.gc, ``Ent.to_le_absorb, ``Ent.to_le_absorb_pool, some h)
      | none => pure (← mkAppOptM ``OfNat.ofNat #[assnTy, mkRawNatLit 1, none],
          ``Ent.to_le_exact, ``Ent.to_le_exact_pool, none)
    let (c, hs, find) ← if isPool then
        pure ((P.getArg! 4).appArg!, (P.getArg! 5).appArg!, ← applyWith g lemP [(`R, R)])
      else pure (← intLit 0, ← mkListLit assnTy [P], ← applyWith g lem [(`P, P), (`R, R)])
    if let some h := hR? then premAssign (← find `hR) h
    let t ← mkAppM ``Ent #[c, hs, ← mkListLit assnTy [R], ← mkListLit assnTy [], F]
    return ← premGoal (← find `h) (some t)
  let Q := R.getArg! 4
  let F := R.getArg! 5
  if isPool then
    let a := P.getArg! 4
    let b := P.getArg! 5
    let find ← applyWith g ``Ent.to_le [(`Q, Q), (`F, F)]
    let t ← mkAppM ``Ent #[a.appArg!, b.appArg!, ← mkListLit assnTy [Q], ← mkListLit assnTy [], F]
    premGoal (← find `h) (some t)
  else
    let find ← applyWith g ``Ent.to_le' [(`P, P), (`Q, Q), (`F, F)]
    let t ← mkAppM ``Ent #[← intLit 0, ← mkListLit assnTy [P], ← mkListLit assnTy [Q],
      ← mkListLit assnTy [], F]
    premGoal (← find `h) (some t)

/-- Prove a goal `P ≤ Q * F` (with `F` equal to `gc`, or a metavariable for the frame), or an
`Ent` goal. The result is the list of goals left to the user. -/
meta def entailGoal (g : MVarId) : TacticM (List MVarId) := g.withContext do
  let t ← instantiateMVars (← g.getType)
  if (entArgs? t).isSome then return ← entailEnt g
  entailEnt (← toEntGoal g)

end SepImpl

open Lean Elab Tactic in
/-- Prove an entailment `P ≤ R` of the second layer (see the header of
`WordRAM/Sep/Entail.lean`). What it cannot close is left as goals. -/
elab "sep_entail" : tactic => do
  let g ← getMainGoal
  let gs ← SepImpl.entailGoal g
  replaceMainGoal gs

/-- Give the values of the first `⨆` on the right of an entailment `P ≤ (⨆ x₁ … xₖ, R) * gc`
(the end of a body that `sep_run` leaves, when the atoms do not fix the values), then run
`sep_entail`: `sep_exists e₁, …, eₖ`. -/
syntax "sep_exists " term,+ : tactic

macro_rules
  | `(tactic| sep_exists $es,*) => do
    let mut inner ← `(le_rfl)
    for e in es.getElems.reverse do
      inner ← `(Assn.le_iSup_of $e $inner)
    `(tactic| (refine le_trans ?_ (Assn.mul_le_mul_of_le $inner le_rfl); sep_entail))

open Lean Elab Tactic in
/-- Prove `P ≤ Q * ?F` and find the frame `?F`. -/
elab "sep_frame" : tactic => do
  let g ← getMainGoal
  let gs ← SepImpl.entailGoal g
  replaceMainGoal gs

end WordRAM
