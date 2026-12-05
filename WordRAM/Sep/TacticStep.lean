module

public import WordRAM.Sep.Entail

/-!
# One step of the symbolic executor: the helpers

The helpers of the tactics `sep_norm`, `sep_step` and `sep_run`, which are defined in
`WordRAM/Sep/TacticRun.lean`, on goals of the judgment `SE` (`WordRAM/Sep/Exec.lean`). The guide
to the tactics is in the header of `WordRAM/Sep/Tactic.lean`. A user does not call anything here.

* `normSE`: the normal form of the atoms of an `SE` goal (what `sep_norm` does). Products are
  split, `1` and `gc` are dropped, a pure fact becomes a hypothesis, credits go to the pool, and
  `⨆ x, P x` gives a new local `x`. An equation `l = [a, b, …]` for a list of registers `l` is
  substituted.
* `findCell`, `getCell`: the atom that owns a cell, by the lemmas with the attribute
  `@[sep_cell]`, with the address matched up to `omega`.
* `evalE`, `evalArgsE`: the value of an expression from the registers and the owned cells, with
  the side conditions `x < 2 ^ w`. These are tried by the word facts of the registers and cells,
  then by `trySide` (`WordRAM/Sep/TacticBase.lean`).
* `prepare`, `addFacts`: the word facts of the registers, of the cells that a step reads and of
  the atoms, put in the context for the time of one step.

What the tactics cannot prove is left as goals after the main goals.
-/

@[expose] public section

open WordRAM.Sep

namespace WordRAM

/-! ### Lemmas that the tactics apply -/

namespace SE

variable {w : ℕ} {p : Program} {names : List String} {l : List ℕ} {c : ℤ} {Hs : List Assn}
  {s : Stmt} {Q : Outcome → Regs → Assn}

/-- Rewrite the pool. -/
theorem pool_eq {c' : ℤ} (h : c = c') (hs : SE w p names l c' Hs s Q) :
    SE w p names l c Hs s Q := h ▸ hs

/-- Name a value: prove the goal for a new local `m` with `m = v`. -/
theorem name_val {v : ℕ} {F : ℕ → Prop} (h : ∀ m, m = v → F m) : F v := h v rfl

end SE

/-- The word fact of a list atom, in a form that `omega` uses. -/
theorem imp_of_ne_nil {l : List ℕ} {P : Prop} (h : l ≠ [] → P) (hl : 0 < l.length) : P :=
  h (List.ne_nil_of_length_pos hl)

theorem pool_sub_comm (X K z : ℤ) : X - K - z = X - z - K := by ring

theorem pool_add_sub (X K z : ℤ) : X - K + z = X + z - K := by ring

/-- An atom that owns a cell, inside a list of atoms. -/
theorem CellAt.prod_le {pre post : List Assn} {A : Assn} {x v : ℕ} {upd : ℕ → Assn}
    (hA : CellAt A x v upd) : (pre ++ A :: post).prod ≤ (x ↦ v) * ⊤ := by
  rw [Assn.prod_mid]
  calc A * (pre ++ post).prod ≤ (x ↦ v) * ⊤ * ⊤ := Assn.mul_le_mul_of_le hA.le le_top
    _ = (x ↦ v) * ⊤ := by rw [mul_assoc, Assn.top_mul_top]

/-- A load of a cell that an atom of the list owns. -/
theorem EvalsTo.load_cell {w : ℕ} {ρ : Regs} {pre post : List Assn} {A : Assn} {a : Expr}
    {x v : ℕ} {upd : ℕ → Assn} (hA : CellAt A x v upd)
    (ha : EvalsTo w ρ (pre ++ A :: post).prod a x) :
    EvalsTo w ρ (pre ++ A :: post).prod (.load a) v :=
  ha.load hA.prod_le

theorem argRegs_cons_zero (a : ℕ) (l : List ℕ) : argRegs (a :: l) 0 = a := rfl

theorem argRegs_cons_succ (a : ℕ) (l : List ℕ) (i : ℕ) :
    argRegs (a :: l) (i + 1) = argRegs l i := rfl

theorem argRegs_nil (i : ℕ) : argRegs [] i = 0 := rfl

/-- A register holds a word, with its value given by an equation. -/
theorem reg_word_eq {w : ℕ} {l : List ℕ} (hl : ∀ v ∈ l, v < 2 ^ w) {i x : ℕ}
    (hi : i < l.length) (h : argRegs l i = x) : x < 2 ^ w := by
  subst h
  rw [argRegs, List.getD_eq_getElem _ _ hi]
  exact hl _ (List.getElem_mem hi)

/-- A register read, with the value of the register given by an equation. -/
theorem EvalsTo.reg_eq {w : ℕ} {ρ : Regs} {H : Assn} {r v : ℕ} (h : ρ r = v) :
    EvalsTo w ρ H (.reg r) v := h ▸ EvalsTo.reg r

namespace SepFit

variable {w x : ℕ}

theorem sub (y : ℕ) (hx : x < 2 ^ w) : x - y < 2 ^ w := lt_of_le_of_lt (Nat.sub_le x y) hx
theorem div (y : ℕ) (hx : x < 2 ^ w) : x / y < 2 ^ w := lt_of_le_of_lt (Nat.div_le_self x y) hx
theorem mod (y : ℕ) (hx : x < 2 ^ w) : x % y < 2 ^ w := lt_of_le_of_lt (Nat.mod_le x y) hx
theorem and (y : ℕ) (hx : x < 2 ^ w) : x &&& y < 2 ^ w := lt_of_le_of_lt Nat.and_le_left hx
theorem shiftRight (y : ℕ) (hx : x < 2 ^ w) : x >>> y < 2 ^ w :=
  lt_of_le_of_lt (Nat.shiftRight_le x y) hx
theorem or {y : ℕ} (hx : x < 2 ^ w) (hy : y < 2 ^ w) : x ||| y < 2 ^ w := Nat.or_lt_two_pow hx hy
theorem xor {y : ℕ} (hx : x < 2 ^ w) (hy : y < 2 ^ w) : x ^^^ y < 2 ^ w :=
  Nat.xor_lt_two_pow hx hy
theorem lt (x y : ℕ) (hw : 1 < 2 ^ w) : (if x < y then 1 else 0) < 2 ^ w := by
  split_ifs <;> wr_omega
theorem eq (x y : ℕ) (hw : 1 < 2 ^ w) : (if x = y then 1 else 0) < 2 ^ w := by
  split_ifs <;> wr_omega

end SepFit

/-- The value of a test `x < y`. -/
theorem test_lt_ne (x y : ℕ) : (if x < y then 1 else 0) ≠ 0 ↔ x < y := by split_ifs <;> simp_all
theorem test_lt_eq (x y : ℕ) : (if x < y then 1 else 0) = 0 ↔ y ≤ x := by
  by_cases h : x < y <;> simp [h]; wr_omega
theorem test_eq_ne (x y : ℕ) : (if x = y then 1 else 0) ≠ 0 ↔ x = y := by split_ifs <;> simp_all
theorem test_eq_eq (x y : ℕ) : (if x = y then 1 else 0) = 0 ↔ x ≠ y := by split_ifs <;> simp_all

namespace SepImpl

open Lean Meta Elab Tactic

/-! ### Goals of the judgment -/

/-- The arguments of a goal `SE w p names l c Hs s Q` or
`OSE O w p names l ds c Hs s Q` (with `oracle = some (σ, O, ds)`). -/
structure SEG where
  w : Lean.Expr
  p : Lean.Expr
  names : Lean.Expr
  l : Lean.Expr
  c : Lean.Expr
  Hs : Lean.Expr
  s : Lean.Expr
  Q : Lean.Expr
  oracle : Option (Lean.Expr × Lean.Expr × Lean.Expr) := none

/-- Whether this goal is an oracle symbolic-execution goal (`OSE`). -/
meta def SEG.isOracle (G : SEG) : Bool := G.oracle.isSome

/-- The lemma name `WordRAM.OSE.<n>` or `WordRAM.SE.<n>` matching the goal kind. -/
meta def SEG.lem (G : SEG) (n : String) : Name :=
  if G.isOracle then Name.mkStr `WordRAM.OSE n else Name.mkStr `WordRAM.SE n

/-- The `O.isPriv` expression for an `OSE` goal, or `none` for `SE`. -/
meta def SEG.isPriv? (G : SEG) : Option Lean.Expr :=
  G.oracle.map fun (σ, O, _) => mkApp2 (mkConst ``Oracle.isPriv) σ O

/-- The arguments of an `SE` or `OSE` term. -/
meta def SEG.of? (t : Lean.Expr) : Option SEG :=
  if t.isAppOfArity ``SE 8 then
    let a := t.getAppArgs
    some { w := a[0]!, p := a[1]!, names := a[2]!, l := a[3]!, c := a[4]!, Hs := a[5]!,
           s := a[6]!, Q := a[7]! }
  else if t.isAppOfArity ``OSE 11 then
    let a := t.getAppArgs
    some { w := a[2]!, p := a[3]!, names := a[4]!, l := a[5]!, c := a[7]!, Hs := a[8]!,
           s := a[9]!, Q := a[10]!, oracle := some (a[0]!, a[1]!, a[6]!) }
  else none

/-- The `SE` or `OSE` term. -/
meta def SEG.expr (G : SEG) : Lean.Expr :=
  match G.oracle with
  | some (σ, O, ds) =>
    mkAppN (mkConst ``OSE) #[σ, O, G.w, G.p, G.names, G.l, ds, G.c, G.Hs, G.s, G.Q]
  | none =>
    mkAppN (mkConst ``SE) #[G.w, G.p, G.names, G.l, G.c, G.Hs, G.s, G.Q]

/-- The arguments of the goal, if it is an `SE` goal. -/
meta def getSEG? (g : MVarId) : MetaM (Option SEG) := do
  return SEG.of? (← instantiateMVars (← g.getType)).consumeMData

/-- What the stepping tactics collect: the goals for the user. -/
structure StepSt where
  /-- Goals for the user. -/
  user : Array MVarId := #[]

/-- The monad of the stepping tactics. -/
abbrev StepM := StateRefT StepSt TacticM

/-- Give goals to the user. -/
meta def pushUser (gs : List MVarId) : StepM Unit :=
  modify fun s => { s with user := s.user ++ gs.toArray }

/-- `2 ^ w`, in the form of the lemmas of the library. -/
meta def pow2 (w : Lean.Expr) : MetaM Lean.Expr := do
  return (← inferType (mkApp (mkConst ``SepFit.pow_pos) w)).appArg!

/-- `x < 2 ^ w`. -/
meta def wordLt (w x : Lean.Expr) : MetaM Lean.Expr := do mkAppM ``LT.lt #[x, ← pow2 w]

/-- A proof of `ty` by the side condition discharger, or a goal for the user. -/
meta def side (ty : Lean.Expr) : StepM Lean.Expr := do
  let m ← mkFreshExprSyntheticOpaqueMVar ty
  unless ← trySide m.mvarId! do pushUser [m.mvarId!]
  return m

/-- The value of a numeral `n : ℕ`. -/
meta def natOf (e : Lean.Expr) : MetaM ℕ := do
  if let some n := (← instantiateMVars e).nat? then return n
  if let some n := (← instantiateMVars e).rawNatLit? then return n
  if let some n := (← whnfD e).rawNatLit? then return n
  if let some n := (← whnfD e).nat? then return n
  throwError "sep: not a numeral{indentExpr e}"

/-- The name of register `r`, from the list of names. -/
meta def regName (G : SEG) (r : ℕ) : MetaM Name := do
  if let some ns ← reduceList? G.names then
    if h : r < ns.length then
      if let .lit (.strVal s) := (← whnfD ns[r]) then return Name.mkSimple s
  return `x

/-! ### Unfolding statements and expressions -/

/-- Unfold `e` until its head is accepted by `isHead`. -/
meta partial def whnfHead (isHead : Name → Bool) (e : Lean.Expr) : MetaM Lean.Expr := do
  let e := (← instantiateMVars e).headBeta
  if let .const n _ := e.getAppFn then
    if isHead n then return e
    if let some e' ← unfoldDefinition? e then return ← whnfHead isHead e'
  let e' ← whnfCore e
  if e' == e then return e
  whnfHead isHead e'

/-- The heads of statements: the constructors of `Stmt`, and `forRange`. -/
meta def isStmtHead (n : Name) : Bool := n == ``forRange || n.getPrefix == ``WordRAM.Stmt

/-- The heads of expressions: the constructors of `Expr`. -/
meta def isExprHead (n : Name) : Bool := n.getPrefix == ``WordRAM.Expr

/-- `Expr.size`, computed. -/
meta partial def exprSize (e : Lean.Expr) : MetaM ℕ := do
  let e ← whnfHead isExprHead e
  match e.getAppFnArgs with
  | (``WordRAM.Expr.const, _) => return 1
  | (``WordRAM.Expr.reg, _) => return 1
  | (``WordRAM.Expr.load, #[a]) => return (← exprSize a) + 1
  | (``WordRAM.Expr.bin, #[_, a, b]) => return (← exprSize a) + (← exprSize b) + 1
  | _ => throwError "sep: not an expression of the machine{indentExpr e}"

/-! ### The pool -/

/-- The pool `c` less the numeral `k`, and a proof of `c - k = c'`. -/
meta def poolSub (c : Lean.Expr) (k : ℕ) : TacticM (Lean.Expr × Lean.Expr) := do
  let kE ← intLit k
  let c ← instantiateMVars c
  if c.isAppOfArity ``HSub.hSub 6 then
    if let some K := (c.getArg! 5).nat? then
      let c₀ := c.getArg! 4
      let K' ← intLit (K + k)
      try
        let pf ← mkAppM ``pool_sub #[c₀, c.getArg! 5, kE, K', ← mkEqRefl K']
        return (← mkAppM ``HSub.hSub #[c₀, K'], pf)
      catch _ => pure ()
  if let some N := c.nat? then
    if k ≤ N then
      let c' ← intLit (N - k)
      return (c', ← mkEqRefl c')
  let c' ← mkAppM ``HSub.hSub #[c, kE]
  return (c', ← mkEqRefl c')

/-- A simpler form `c'` of the pool `c`, and a proof of `c = c'`. -/
meta def poolCanon? (c : Lean.Expr) : TacticM (Option (Lean.Expr × Lean.Expr)) := do
  let c ← instantiateMVars c
  if c.isAppOfArity ``HAdd.hAdd 6 then
    let a := c.getArg! 4
    let z := c.getArg! 5
    if a.nat? == some 0 then return some (z, ← mkAppM ``zero_add #[z])
    if a.isAppOfArity ``HSub.hSub 6 && (a.getArg! 5).nat?.isSome then
      let X := a.getArg! 4
      let K := a.getArg! 5
      return some (← mkAppM ``HSub.hSub #[← mkAppM ``HAdd.hAdd #[X, z], K],
        ← mkAppM ``pool_add_sub #[X, K, z])
  if c.isAppOfArity ``HSub.hSub 6 then
    let a := c.getArg! 4
    let z := c.getArg! 5
    if a.isAppOfArity ``HSub.hSub 6 && (a.getArg! 5).nat?.isSome then
      let X := a.getArg! 4
      let K := a.getArg! 5
      if let some k := z.nat? then
        let (c', pf) ← poolSub a k
        return some (c', pf)
      return some (← mkAppM ``HSub.hSub #[← mkAppM ``HSub.hSub #[X, z], K],
        ← mkAppM ``pool_sub_comm #[X, K, z])
    if let some N := a.nat? then
      if let some k := z.nat? then
        if k ≤ N then
          let c' ← intLit (N - k)
          return some (c', ← mkEqRefl c')
  return none

/-! ### Normal form of the atoms -/

/-- The list literal of atoms. -/
meta def atomsLit (hs : List Lean.Expr) : MetaM Lean.Expr := mkListLit assnTy hs

/-- Literal lists, clean atoms and a simple pool in an `SE` goal. -/
meta partial def tidySE (g : MVarId) : TacticM MVarId := g.withContext do
  let some G ← getSEG? g | return g
  let l ← match ← reduceList? G.l with
    | some xs => mkListLit natTy xs
    | none => pure G.l
  let Hs ← match ← reduceList? G.Hs with
    | some hs => atomsLit (← hs.mapM fun A => clean A)
    | none => pure G.Hs
  let G' := { G with l, Hs }
  let same := l == G.l && Hs == G.Hs
  let g ← if same then pure g else g.replaceTargetDefEq G'.expr
  match ← poolCanon? G'.c with
  | some (c', pf) =>
    let find ← applyWith g (G'.lem "pool_eq") [(`c', c')]
    premAssign (← find `h) pf
    tidySE (← premGoal (← find `hs) (some { G' with c := c' }.expr))
  | none => return g

/-- A local made at the index `minIdx` of the local context or later. -/
meta def isNewLocal (minIdx : ℕ) (e : Lean.Expr) : MetaM Bool := do
  unless e.isFVar do return false
  return (← e.fvarId!.getDecl).index ≥ minIdx

/-- Use the hypothesis `h : x = y`: drop it if both sides are the same, substitute it if one
side is a local made at the index `minIdx` or later (the values of a post), else keep it. A
local of the user (older than `minIdx`) is never substituted away. -/
meta def useEq (g : MVarId) (h : FVarId) (minIdx : ℕ := 0) : MetaM MVarId := g.withContext do
  let some (_, x, y) := (← instantiateMVars (← h.getType)).eq? | return g
  if ← withReducible (isDefEq x y) then return ← g.clear h
  if ← isNewLocal minIdx y then
    unless ← exprDependsOn x y.fvarId! do
      try return (← substCore g h (symm := true)).2 catch _ => pure ()
  if ← isNewLocal minIdx x then
    unless ← exprDependsOn y x.fvarId! do
      try return (← substCore g h (symm := false)).2 catch _ => pure ()
  return g

/-- Split the hypothesis `h : l₁ = l₂` of two list literals into equations of the elements,
and use each of them by `useEq`. -/
meta partial def splitListEq (g : MVarId) (h : FVarId) (minIdx : ℕ := 0) : MetaM MVarId :=
  g.withContext do
  let some (_, a, b) := (← instantiateMVars (← h.getType)).eq? | return g
  match_expr a with
  | List.cons _ _ _ =>
    unless b.isAppOfArity ``List.cons 3 do return g
    let pr ← mkAppM ``Iff.mp #[← mkAppOptM ``List.cons_eq_cons #[none, a.getArg! 1, b.getArg! 1,
      a.getArg! 2, b.getArg! 2], mkFVar h]
    let p1 ← mkAppM ``And.left #[pr]
    let p2 ← mkAppM ``And.right #[pr]
    let g ← (← (← g.assert `ht (← inferType p2) p2).assert `hh (← inferType p1) p1).tryClear h
    let (hh, g) ← g.intro ((← g.getDecl).lctx.getUnusedName `h)
    let (ht, g) ← g.intro ((← g.getDecl).lctx.getUnusedName `h)
    -- the tail first: `useEq` on the head may substitute and so renew the locals
    let g ← g.withContext do
      let nh ← hh.getUserName
      let g ← splitListEq g ht minIdx
      g.withContext do
        let some d := (← getLCtx).findFromUserName? nh | return g
        useEq g d.fvarId minIdx
    return g
  | List.nil _ => g.clear h
  | _ => return g

/-- Introduce a fact. An equation of a list of registers with a list literal is substituted; an
equation of two list literals is split into equations of the elements, which are substituted
where one side is a local made at the index `minIdx` or later. -/
meta def introFact (g : MVarId) (φ : Lean.Expr) (minIdx : ℕ := 0) : MetaM MVarId := do
  let (h, g) ← g.intro ((← g.getDecl).lctx.getUnusedName `h)
  g.withContext do
  if let some (α, a, b) := φ.eq? then
    if (← whnfR α).isAppOfArity ``List 1 then
      if (a.isFVar && (← listLit? b).isSome) || (b.isFVar && (← listLit? a).isSome) then
        return ← subst g h
      if (← listLit? a).isSome && (← listLit? b).isSome then
        return ← splitListEq g h minIdx
  return g

/-- Put the atoms of an `SE` goal in normal form. `none` if the goal is closed. The equations of
the facts substitute only locals made at the index `minIdx` of the context or later. -/
meta partial def normSE (g : MVarId) (minIdx : ℕ := 0) : TacticM (Option MVarId) := do
  let g ← tidySE g
  g.withContext do
  let some G ← getSEG? g | return some g
  let some hs ← reduceList? G.Hs | return some g
  let goal (hs' : List Lean.Expr) (c : Lean.Expr := G.c) : MetaM Lean.Expr := do
    return { G with Hs := ← atomsLit hs', c }.expr
  for i in [:hs.length] do
    let A := hs[i]!
    let pre := hs.take i
    let post := hs.drop (i + 1)
    let base := [(`pre, ← atomsLit pre), (`post, ← atomsLit post)]
    match ← classify A with
    | .mul a b =>
      let find ← applyWith g (G.lem "norm_mul") (base ++ [(`A, a), (`B, b)])
      return ← normSE (← premGoal (← find `h) (some (← goal (pre ++ a :: b :: post)))) minIdx
    | .one =>
      let find ← applyWith g (G.lem "norm_one") base
      return ← normSE (← premGoal (← find `h) (some (← goal (pre ++ post)))) minIdx
    | .pure φ =>
      if let some (a, b) := φ.and? then
        let find ← applyWith g (G.lem "norm_pure_and") (base ++ [(`φ, a), (`ψ, b)])
        let pa ← mkAppM ``Assn.pure #[a]
        let pb ← mkAppM ``Assn.pure #[b]
        return ← normSE (← premGoal (← find `h) (some (← goal (pre ++ pa :: pb :: post)))) minIdx
      let find ← applyWith g (G.lem "norm_pure") (base ++ [(`φ, φ)])
      let m ← premGoal (← find `h) (some (← mkArrow φ (← goal (pre ++ post))))
      return ← normSE (← introFact m φ minIdx) minIdx
    | .credits z =>
      let find ← applyWith g (G.lem "norm_credits") (base ++ [(`z, z)])
      let c' ← mkAppM ``HAdd.hAdd #[G.c, z]
      return ← normSE (← premGoal (← find `h) (some (← goal (pre ++ post) c'))) minIdx
    | .iSup f =>
      let find ← applyWith g (G.lem "norm_iSup") (base ++ [(`R, f)])
      let fty ← whnf (← inferType f)
      let (n, α) := match fty with
        | .forallE n α _ _ => (n, α)
        | _ => (`x, fty)
      let n := if f.isLambda then f.bindingName! else n
      let n := (← getLCtx).getUnusedName n
      let t ← withLocalDeclD n α fun x => do
        mkForallFVars #[x] (← goal (pre ++ (f.beta #[x]).headBeta :: post))
      let m ← premGoal (← find `h) (some t)
      let (_, m) ← m.intro n
      return ← normSE m minIdx
    | .prod L =>
      let some ls ← reduceList? L | continue
      let find ← applyWith g (G.lem "norm_prod") (base ++ [(`L, L)])
      return ← normSE (← premGoal (← find `h) (some (← goal (pre ++ ls ++ post)))) minIdx
    | .bot =>
      let _ ← applyWith g (G.lem "norm_bot") base
      return none
    | .gc =>
      let find ← applyWith g (G.lem "norm_drop") (base ++ [(`A, A)])
      return ← normSE (← premGoal (← find `h) (some (← goal (pre ++ post)))) minIdx
    | _ => continue
  return some g

/-- Pad the register list with zeros to length `k`. -/
meta def ensureLen (g : MVarId) (k : ℕ) : TacticM MVarId := g.withContext do
  let some G ← getSEG? g | return g
  let some xs ← reduceList? G.l | throwError "sep: the registers are not a list{indentExpr G.l}"
  if k ≤ xs.length then return g
  let l' ← mkListLit natTy (xs ++ List.replicate (k - xs.length) (mkNatLit 0))
  let find ← applyWith g (G.lem "pad") [(`k, mkNatLit (k - xs.length)), (`l', l')]
  premAssign (← find `hl) (← mkEqRefl l')
  premGoal (← find `h) (some { G with l := l' }.expr)

/-! ### Cells -/

/-- A cell owned by the atom at index `idx`: `pf : CellAt A x v upd`, and the word facts of the
address and of the contents, once they are in the context. -/
structure Cell where
  idx : ℕ
  A : Lean.Expr
  x : Lean.Expr
  v : Lean.Expr
  upd : Lean.Expr
  pf : Lean.Expr
  fitX : Option Lean.Expr := none
  fitV : Option Lean.Expr := none

meta instance : Inhabited Cell := ⟨⟨0, default, default, default, default, default, none, none⟩⟩

/-- The summands of a sum. -/
meta partial def summands (e : Lean.Expr) : List Lean.Expr :=
  if e.isAppOfArity ``HAdd.hAdd 6 then summands (e.getArg! 4) ++ summands (e.getArg! 5) else [e]

/-- `x - b` as the summands of `x` that are not summands of `b`, if there are such. Through a
truncated subtraction of `ℕ`: for `x = y - z` it is `(y - b) - z`, so that `pa + i - q - 1`
against `pa` gives `i - q - 1` (equal to `x - b` when `q + 1 ≤ i`; the caller checks). -/
meta partial def diffSummands (x b : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let x ← instantiateMVars x
  if x.isAppOfArity ``HSub.hSub 6 && (x.getArg! 0).isConstOf ``Nat then
    let some d ← diffSummands (x.getArg! 4) b | return none
    return some (← mkAppM ``HSub.hSub #[d, x.getArg! 5])
  let xs := summands x
  let bs := summands (← instantiateMVars b)
  let kx := (xs.filterMap (·.nat?)).sum
  let kb := (bs.filterMap (·.nat?)).sum
  let mut rest := xs.filter (·.nat?.isNone)
  for t in bs.filter (·.nat?.isNone) do
    match rest.findIdx? (· == t) with
    | some i => rest := rest.eraseIdx i
    | none => return none
  if kx < kb then return none
  let terms := rest ++ (if kx - kb > 0 then [mkNatLit (kx - kb)] else [])
  match terms with
  | [] => return some (mkNatLit 0)
  | t :: ts => some <$> ts.foldlM (fun acc u => mkAppM ``HAdd.hAdd #[acc, u]) t

/-- Prove the address equation `lhs = rhs` of a cell lemma, where `lhs` may have a
metavariable `b + ?j`: try candidates for `?j`, each checked by `omega`. -/
meta def solveAddr (a lhs rhs : Lean.Expr) : TacticM Bool := do
  let lhs ← instantiateMVars lhs
  let cands : List Lean.Expr ← do
    if lhs.isAppOfArity ``HAdd.hAdd 6 && (lhs.getArg! 5).isMVar then
      let b := lhs.getArg! 4
      let d ← diffSummands rhs b
      pure (d.toList ++ [mkNatLit 0, ← mkAppM ``HSub.hSub #[rhs, b]])
    else pure []
  let tryEq : TacticM Bool := do
    let ty ← instantiateMVars (← inferType a)
    if ty.hasExprMVar then return false
    let m ← mkFreshExprSyntheticOpaqueMVar ty
    if ← runTac m.mvarId! (← `(tactic| first | rfl | sep_omega)) then
      a.mvarId!.assign m; return true
    return false
  if cands.isEmpty then return ← tryEq
  for cand in cands do
    let s ← saveState
    if ← isDefEq (lhs.getArg! 5) cand then
      if ← tryEq then return true
    s.restore
  return false

/-- Try the cell lemma `lem` on the atom `A` and the address `x`: the contents, the atom after a
store, and the proof `CellAt A x v upd`. -/
meta def tryCell (lem : Name) (A x : Lean.Expr) (useOmega : Bool)
    (failed : Option (IO.Ref (Array Lean.Expr)) := none) (reached : Option (IO.Ref Bool) := none) :
    TacticM (Option (Lean.Expr × Lean.Expr × Lean.Expr)) := do
  let s ← saveState
  try
    let c ← mkConstWithFreshMVarLevels lem
    let (args, bis, concl) ← forallMetaTelescopeReducing (← inferType c)
    unless concl.isAppOfArity ``CellAt 4 do throwError "no"
    let ca := concl.getAppArgs
    -- a lemma whose atom does not unify with `A` (in this declaration) is not tried again
    let key := mixHash (hash ((← Term.getDeclName?).getD .anonymous)) (mixHash (hash lem) (hash A))
    if (← FastOmega.cellFails.get).contains key then throwError "no"
    unless ← isDefEq ca[0]! A do
      FastOmega.cellFails.modify (·.insert key)
      throwError "no"
    unless ← isDefEq ca[1]! x do throwError "no"
    if let some r := reached then r.set true
    let mut others := #[]
    for a in args, bi in bis do
      unless bi.isExplicit do continue
      let ty ← instantiateMVars (← inferType a)
      if let some (_, lhs, rhs) := ty.eq? then
        if ← withReducible (isDefEq lhs rhs) then
          a.mvarId!.assign (← mkEqRefl (← instantiateMVars lhs))
          continue
        unless useOmega do throwError "no"
        unless ← solveAddr a lhs rhs do throwError "no"
      else others := others.push a
    for a in others do
      let ty ← instantiateMVars (← inferType a)
      if ty.hasExprMVar then throwError "no"
      let m ← mkFreshExprSyntheticOpaqueMVar ty
      unless ← trySide m.mvarId! do
        if let some r := failed then r.modify (·.push ty)
        throwError "no"
      a.mvarId!.assign m
    for a in args, bi in bis do
      if bi.isInstImplicit then
        let a' ← instantiateMVars a
        if a'.isMVar then a'.mvarId!.assign (← synthInstance (← inferType a'))
    let pf ← instantiateMVars (mkAppN c args)
    if pf.hasExprMVar then throwError "no"
    return some (← instantiateMVars ca[2]!, ← instantiateMVars ca[3]!, pf)
  catch _ =>
    s.restore
    return none

/-- Find the atom of `atoms` that owns the cell `x`: first by unification only, then with
`omega` on the address. -/
meta def findCell (atoms : List Lean.Expr) (x : Lean.Expr)
    (failed : Option (IO.Ref (Array Lean.Expr)) := none) : TacticM (Option Cell) := do
  let lems ← labelled `sep_cell
  -- the second pass, with `omega`, retries only the pairs whose atom and address matched
  let mut retry : Array (Nat × Name) := #[]
  for i in [:atoms.length] do
    for lem in lems do
      let r ← IO.mkRef false
      if let some (v, upd, pf) ← tryCell lem atoms[i]! x false failed r then
        return some { idx := i, A := atoms[i]!, x, v, upd, pf }
      if ← r.get then retry := retry.push (i, lem)
  for (i, lem) in retry do
    if let some (v, upd, pf) ← tryCell lem atoms[i]! x true failed then
      return some { idx := i, A := atoms[i]!, x, v, upd, pf }
  return none

/-! ### Values of expressions -/

/-- What an expression is evaluated in: the registers and their word facts, the atoms, and
optionally `O.isPriv` when evaluating under an oracle (`EvalsToO`). -/
structure ECtx where
  w : Lean.Expr
  rho : Lean.Expr
  Hs : Lean.Expr
  regs : Array Lean.Expr
  fits : Array (Option Lean.Expr)
  atoms : List Lean.Expr
  cells : Array Cell := #[]
  isPriv : Option Lean.Expr := none

/-- A value, a proof `EvalsTo w ρ Hs.prod e v`, and maybe a proof `v < 2 ^ w`. -/
structure Val where
  v : Lean.Expr
  pf : Lean.Expr
  fit : Option Lean.Expr := none

meta instance : Inhabited Val := ⟨⟨default, default, none⟩⟩

/-- The value of register `r`. -/
meta def regVal (ctx : ECtx) (r : Lean.Expr) : MetaM (Lean.Expr × Option Lean.Expr) := do
  let i ← natOf r
  if h : i < ctx.regs.size then return (ctx.regs[i], ctx.fits[i]?.join)
  return (mkNatLit 0, none)

/-- The value of `op` on `x` and `y`, as `BinOp.eval` writes it. A difference `a + k - k` with
a numeral `k` is `a` (they are equal by unfolding). -/
meta def binVal (op x y : Lean.Expr) : MetaM Lean.Expr := do
  let v ← clean (mkApp3 (mkConst ``BinOp.eval) op x y) [``BinOp.eval]
  if v.isAppOfArity ``HSub.hSub 6 && (v.getArg! 0).isConstOf ``Nat then
    let a := v.getArg! 4
    let k := v.getArg! 5
    if k.nat?.isSome && a.isAppOfArity ``HAdd.hAdd 6 && a.getArg! 5 == k then
      return a.getArg! 4
  return v

/-- The cell at `x` among the cells found so far, or a new one. -/
meta def getCell (ctx : ECtx) (x : Lean.Expr) : StateRefT (Array Cell) TacticM Cell := do
  for c in ← get do
    if c.x == x then return c
  for c in ctx.cells do
    if c.x == x then return c
  let failed ← IO.mkRef #[]
  match ← findCell ctx.atoms x failed with
  | some c => modify (·.push c); return c
  | none =>
    -- the side conditions (an index in range) that an atom of the right form needed
    let mut fs : Array Lean.Expr := #[]
    for f in ← failed.get do
      unless fs.contains f do fs := fs.push f
    let why := if fs.isEmpty then m!"" else
      m!"\nan atom has the cell if these side conditions hold, which the tactics could not \
        prove:{indentD (MessageData.joinSep (fs.toList.map toMessageData) Format.line)}"
    throwError "sep: no owned atom has the cell at the address{indentExpr x}\n\
      the atoms are{indentExpr (← atomsLit ctx.atoms)}{why}"

/-- The value of an expression, without proofs; the cells it reads are collected. -/
meta partial def dryEval (ctx : ECtx) (e : Lean.Expr) : StateRefT (Array Cell) TacticM Lean.Expr := do
  let e ← whnfHead isExprHead e
  match e.getAppFnArgs with
  | (``WordRAM.Expr.const, #[k]) => return k
  | (``WordRAM.Expr.reg, #[r]) => return (← regVal ctx r).1
  | (``WordRAM.Expr.load, #[a]) => return (← getCell ctx (← dryEval ctx a)).v
  | (``WordRAM.Expr.bin, #[op, a, b]) => binVal op (← dryEval ctx a) (← dryEval ctx b)
  | _ => throwError "sep: not an expression of the machine{indentExpr e}"

/-- A proof of `1 < 2 ^ w`. -/
meta def hwProof (w : Lean.Expr) : StepM Lean.Expr := do
  side (← mkAppM ``LT.lt #[mkNatLit 1, ← pow2 w])

/-- A proof that the value of `op` fits in a word. -/
meta def binFit (ctx : ECtx) (op : Lean.Expr) (a b : Val) (v : Lean.Expr) : StepM Lean.Expr := do
  let some n := (← whnfR op).constName? | side (← wordLt ctx.w v)
  let one (lem : Name) : StepM Lean.Expr := do
    match a.fit with
    | some fx => mkAppM lem #[b.v, fx]
    | none => side (← wordLt ctx.w v)
  let two (lem : Name) : StepM Lean.Expr := do
    match a.fit, b.fit with
    | some fx, some fy => mkAppM lem #[fx, fy]
    | _, _ => side (← wordLt ctx.w v)
  match n with
  | ``BinOp.sub => one ``SepFit.sub
  | ``BinOp.div => one ``SepFit.div
  | ``BinOp.mod => one ``SepFit.mod
  | ``BinOp.and => one ``SepFit.and
  | ``BinOp.shiftRight => one ``SepFit.shiftRight
  | ``BinOp.or => two ``SepFit.or
  | ``BinOp.xor => two ``SepFit.xor
  | ``BinOp.lt => mkAppM ``SepFit.lt #[a.v, b.v, ← hwProof ctx.w]
  | ``BinOp.eq => mkAppM ``SepFit.eq #[a.v, b.v, ← hwProof ctx.w]
  | _ => side (← wordLt ctx.w v)

/-- A proof of `argRegs l i = v` when `l` is a list literal whose entry `i` is `v` (`0` past
its end), from the lemmas of `argRegs` on `::` and `[]`. The kernel checks it without
comparing `argRegs l i` with `v`, which can be slow: to compare them it may unfold a
definition in `v`, and then compute with large numerals. -/
meta def argRegsEq? (rho : Lean.Expr) (i : ℕ) : MetaM (Option Lean.Expr) := do
  unless rho.isAppOfArity ``argRegs 1 do return none
  let l ← instantiateMVars rho.appArg!
  -- `tails[k]` is the list from entry `k`
  let mut tails : Array Lean.Expr := #[]
  let mut t := l
  while tails.size < i && t.isAppOfArity ``List.cons 3 do
    tails := tails.push t
    t := t.appArg!
  let k := tails.size
  let natTy := mkConst ``Nat
  let regsAt (l : Lean.Expr) (j : ℕ) := mkApp2 (mkConst ``argRegs) l (mkNatLit j)
  let (v, base) ← if k == i && t.isAppOfArity ``List.cons 3 then
      pure (t.getArg! 1, mkApp2 (mkConst ``argRegs_cons_zero) (t.getArg! 1) t.appArg!)
    else if t.isAppOfArity ``List.nil 1 then
      pure (mkNatLit 0, mkApp (mkConst ``argRegs_nil) (mkNatLit (i - k)))
    else return none
  let mut pf := base
  for j' in [:k] do
    let j := k - 1 - j'
    let tj := tails[j]!
    let step := mkApp3 (mkConst ``argRegs_cons_succ) (tj.getArg! 1) tj.appArg! (mkNatLit (i - j - 1))
    pf := mkApp6 (mkConst ``Eq.trans [Level.one]) natTy (regsAt tj (i - j)) (regsAt tj.appArg! (i - j - 1))
      v step pf
  return some pf

/-- The value of an expression, with a proof `EvalsTo w ρ Hs.prod e v` (or
`EvalsToO isPriv w ρ Hs.prod e v` when `ctx.isPriv = some isPriv`). -/
meta partial def evalE (ctx : ECtx) (e : Lean.Expr) : StepM Val := do
  let e ← whnfHead isExprHead e
  let H ← assnProd ctx.Hs
  let ty (v : Lean.Expr) : MetaM Lean.Expr := match ctx.isPriv with
    | some ip => mkAppM ``EvalsToO #[ip, ctx.w, ctx.rho, H, e, v]
    | none => mkAppM ``EvalsTo #[ctx.w, ctx.rho, H, e, v]
  match e.getAppFnArgs with
  | (``WordRAM.Expr.const, #[k]) =>
    let fit ← if k.nat? == some 0 then pure (mkApp (mkConst ``SepFit.pow_pos) ctx.w)
      else if k.nat? == some 1 then hwProof ctx.w
      else side (← wordLt ctx.w k)
    let pf ← match ctx.isPriv with
      | some ip => mkAppOptM ``EvalsToO.const #[ip, ctx.w, ctx.rho, H, k, fit]
      | none => mkAppOptM ``EvalsTo.const #[ctx.w, ctx.rho, H, k, fit]
    return { v := k, pf, fit }
  | (``WordRAM.Expr.reg, #[r]) =>
    let (v, fit) ← regVal ctx r
    if let some h ← argRegsEq? ctx.rho (← natOf r) then
      let pf := match ctx.isPriv with
        | some ip => mkAppN (mkConst ``EvalsToO.reg_eq) #[ip, ctx.w, ctx.rho, H, r, v, h]
        | none => mkAppN (mkConst ``EvalsTo.reg_eq) #[ctx.w, ctx.rho, H, r, v, h]
      return { v, pf, fit }
    let pf ← match ctx.isPriv with
      | some ip => mkAppOptM ``EvalsToO.reg #[ip, ctx.w, ctx.rho, H, r]
      | none => mkAppOptM ``EvalsTo.reg #[ctx.w, ctx.rho, H, r]
    return { v, pf := ← mkExpectedTypeHint pf (← ty v), fit }
  | (``WordRAM.Expr.load, #[a]) =>
    let va ← evalE ctx a
    let some cell := ctx.cells.find? (·.x == va.v) |
      throwError "sep: no owned atom has the cell at the address{indentExpr va.v}"
    let pre ← atomsLit (ctx.atoms.take cell.idx)
    let post ← atomsLit (ctx.atoms.drop (cell.idx + 1))
    let pf ← match ctx.isPriv with
      | some ip => mkAppOptM ``EvalsToO.load_cell #[ip, ctx.w, ctx.rho, pre, post, cell.A, a,
          cell.x, cell.v, cell.upd, cell.pf, va.pf]
      | none => mkAppOptM ``EvalsTo.load_cell #[ctx.w, ctx.rho, pre, post, cell.A, a, cell.x,
          cell.v, cell.upd, cell.pf, va.pf]
    return { v := cell.v, pf := ← mkExpectedTypeHint pf (← ty cell.v), fit := cell.fitV }
  | (``WordRAM.Expr.bin, #[op, a, b]) =>
    let va ← evalE ctx a
    let vb ← evalE ctx b
    let v ← binVal op va.v vb.v
    let fit ← binFit ctx op va vb v
    let pf ← match ctx.isPriv with
      | some ip => mkAppOptM ``EvalsToO.bin #[ip, ctx.w, ctx.rho, H, op, a, b, va.v, vb.v, va.pf,
          vb.pf, fit]
      | none => mkAppOptM ``EvalsTo.bin #[ctx.w, ctx.rho, H, op, a, b, va.v, vb.v, va.pf, vb.pf,
          fit]
    return { v, pf := ← mkExpectedTypeHint pf (← ty v), fit }
  | _ => throwError "sep: not an expression of the machine{indentExpr e}"

/-- The values of a list of arguments, with a proof `EvalsArgs` or `EvalsArgsO`. -/
meta def evalArgsE (ctx : ECtx) (args : List Lean.Expr) : StepM (Lean.Expr × Lean.Expr) := do
  let H ← assnProd ctx.Hs
  let vals ← args.mapM (evalE ctx)
  let mut pf ← match ctx.isPriv with
    | some ip => mkAppOptM ``EvalsArgsO.nil #[ip, ctx.w, ctx.rho, H]
    | none => mkAppOptM ``EvalsArgs.nil #[ctx.w, ctx.rho, H]
  let exprTy := mkConst ``WordRAM.Expr
  for i in (List.range args.length).reverse do
    let es ← mkListLit exprTy (args.drop (i + 1))
    let vs ← mkListLit natTy ((vals.drop (i + 1)).map (·.v))
    pf ← match ctx.isPriv with
      | some ip => mkAppOptM ``EvalsArgsO.cons #[ip, ctx.w, ctx.rho, H, args[i]!, es, vals[i]!.v,
          vs, vals[i]!.pf, pf]
      | none => mkAppOptM ``EvalsArgs.cons #[ctx.w, ctx.rho, H, args[i]!, es, vals[i]!.v, vs,
          vals[i]!.pf, pf]
  return (← mkListLit natTy (vals.map (·.v)), pf)

/-! ### Preparing a step -/

/-- A goal with the word facts of the registers and of the cells of a step in its context. -/
structure Prep where
  g : MVarId
  ctx : ECtx
  /-- The facts that hold only for this step. -/
  tmp : Array FVarId

/-- The conjuncts of the fact `pf`, as hypotheses; a conjunct `l ≠ [] → P` becomes
`0 < l.length → P`. -/
meta partial def splitFactHyps (pf : Lean.Expr) (acc : Array Hypothesis) :
    MetaM (Array Hypothesis) := do
  let ty ← instantiateMVars (← inferType pf)
  if let some (a, b) := ty.and? then
    let acc ← splitFactHyps (mkApp3 (mkConst ``And.left) a b pf) acc
    return ← splitFactHyps (mkApp3 (mkConst ``And.right) a b pf) acc
  if let .forallE _ hTy _ _ := ty then
    if ty.isArrow && hTy.isAppOfArity ``Ne 3 && (hTy.getArg! 2).isAppOfArity ``List.nil 1 then
      if let some pf' ← try some <$> mkAppM ``imp_of_ne_nil #[pf] catch _ => pure none then
        return acc.push { userName := `hatom, type := ← inferType pf', value := pf' }
  return acc.push { userName := `hatom, type := ty, value := pf }

/-- The word facts of the atom at index `i`, if it has an `AtomWords` instance, as hypotheses,
from `hW : WordsOf w Hs.prod`. -/
meta def atomFactsHyps (w : Lean.Expr) (atoms : List Lean.Expr) (i : ℕ) (hW : Lean.Expr)
    (acc : Array Hypothesis) : MetaM (Array Hypothesis) := do
  let s ← saveState
  try
    let φ ← mkFreshExprMVar (mkSort Level.zero)
    let inst ← synthInstance (← mkAppM ``AtomWords #[w, atoms[i]!, φ])
    let pf ← mkAppOptM ``WordsOf.atom #[w, ← atomsLit (atoms.take i),
      ← atomsLit (atoms.drop (i + 1)), atoms[i]!, ← instantiateMVars φ, inst, hW]
    splitFactHyps pf acc
  catch _ =>
    s.restore
    return acc

/-- Put the word facts of a step in the context, from `hl : ∀ v ∈ l, v < 2 ^ w` and
`hW : WordsOf w Hs.prod`: the facts `hcell`, `hval` of the cells that the step reads, the facts
of the atoms with an `AtomWords` instance, and `hreg` for each register whose value is not a
numeral. The caller then clears `hW`. A statement (`prepare`) and the test of a loop
(`evalUnder`) get their facts from this one function. The result: the goal, the new
hypotheses, and the context of evaluation. -/
meta def addFacts (g : MVarId) (ctx0 : ECtx) (l : Lean.Expr) (cells : Array Cell)
    (hl hW : FVarId) : MetaM (MVarId × Array FVarId × ECtx) := g.withContext do
  let atoms := ctx0.atoms
  let regs := ctx0.regs.toList
  let mut hyps : Array Hypothesis := #[]
  -- the cells: `hcell`, `hval` at `2 * k`, `2 * k + 1`
  for cell in cells do
    let pf ← mkAppOptM ``WordsOf.cell #[ctx0.w, ← atomsLit (atoms.take cell.idx),
      ← atomsLit (atoms.drop (cell.idx + 1)), cell.A, cell.x, cell.v, cell.upd, mkFVar hW,
      cell.pf]
    let tx ← wordLt ctx0.w cell.x
    let tv ← wordLt ctx0.w cell.v
    hyps := hyps.push { userName := `hcell, type := tx, value := mkApp3 (mkConst ``And.left) tx tv pf }
    hyps := hyps.push { userName := `hval, type := tv, value := mkApp3 (mkConst ``And.right) tx tv pf }
  -- the word facts of the atoms (instances of `AtomWords`), for the side conditions
  for i in [:atoms.length] do
    hyps ← atomFactsHyps ctx0.w atoms i (mkFVar hW) hyps
  -- the registers: `fits` holds a proof, or the index of a new hypothesis
  let mut fits : Array (Option (Sum Lean.Expr ℕ)) := #[]
  let len ← mkAppM ``List.length #[l]
  let rho := mkApp (mkConst ``argRegs) l
  for i in [:regs.length] do
    let x := regs[i]!
    -- a register that holds `0` is a word by `0 < 2 ^ w`; other numerals by a side condition
    if x.nat? == some 0 then
      fits := fits.push (some (.inl (mkApp (mkConst ``SepFit.pow_pos) ctx0.w))); continue
    if x.nat?.isSome then fits := fits.push none; continue
    if let some j := regs.take i |>.findIdx? (· == x) then
      fits := fits.push fits[j]!; continue
    let hi ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit i, len])
    let ty ← wordLt ctx0.w x
    let pf ← match ← argRegsEq? rho i with
      | some h => pure (mkAppN (mkConst ``reg_word_eq) #[ctx0.w, l, mkFVar hl, mkNatLit i, x, hi, h])
      | none => mkAppM ``SE.reg_word #[mkFVar hl, hi]
    fits := fits.push (some (.inr hyps.size))
    hyps := hyps.push { userName := `hreg, type := ty, value := pf }
  let (fvars, g) ← g.assertHypotheses hyps
  let mut cells' := #[]
  let mut k := 0
  for cell in cells do
    let fx := mkFVar fvars[2 * k]!
    let fv := mkFVar fvars[2 * k + 1]!
    cells' := cells'.push { cell with fitX := some fx, fitV := some fv }
    k := k + 1
  let fits' := fits.map fun f => f.map fun
    | .inl e => e
    | .inr j => mkFVar fvars[j]!
  return (g, fvars, { ctx0 with fits := fits', cells := cells' })

/-- Prepare a step that evaluates `es`: find the cells they read (and the cell `store`, if it is
given), and put the word facts of the registers, of these cells and of the atoms in the context
(rule `SE.words`, then `addFacts`). -/
meta def prepare (g : MVarId) (es : List Lean.Expr) (store : Option Lean.Expr := none) :
    StepM Prep := g.withContext do
  let some G ← getSEG? g | throwError "sep: not an `SE` goal"
  let some regs ← reduceList? G.l |
    throwError "sep: the registers are not a list literal{indentExpr G.l}"
  let some atoms ← reduceList? G.Hs |
    throwError "sep: the atoms are not a list literal{indentExpr G.Hs}"
  let rho ← mkAppM ``argRegs #[G.l]
  let regsA := regs.toArray
  let ctx0 : ECtx := ⟨G.w, rho, G.Hs, regsA, regsA.map (fun _ => none), atoms, #[], G.isPriv?⟩
  let ((), cells) ← (do
      for e in es do discard <| dryEval ctx0 e
      if let some a := store then discard <| getCell ctx0 (← dryEval ctx0 a)
      : StateRefT (Array Cell) TacticM Unit).run #[]
  let (g, hl, hW) ← g.withContext do
    let find ← applyWith g (G.lem "words") []
    let (hl, g1) ← (← premGoal (← find `h)).intro `hregs
    let (hW, g2) ← g1.intro (← mkFreshUserName `hW)
    pure (g2, hl, hW)
  let (g, tmp, ctx) ← addFacts g ctx0 G.l cells hl hW
  return { g := ← g.tryClear hW, ctx := ctx, tmp := #[hl] ++ tmp }

/-- Remove the facts of a step from a goal. -/
meta def cleanup (P : Prep) (g : MVarId) : MetaM MVarId := g.tryClearMany P.tmp

end SepImpl

end WordRAM
