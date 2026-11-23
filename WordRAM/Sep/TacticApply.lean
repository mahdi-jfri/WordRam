module

public import WordRAM.Sep.TacticRun
public meta import WordRAM.Sep.TacticRun

/-!
# The tactic `sep_apply`

`sep_apply e` uses a lemma about your own assertions on the atoms of a goal, such as a lemma
that opens the first node of a linked list. The lemma is `e : A ≤ B * gc`, `e : A ≤ B` or
`e : A = B`. The left side `A` may be one atom or a product of atoms `A₁ * ⋯ * Aₘ`: each `Aᵢ` is
found among the atoms (up to `omega` on arguments of type `ℕ`), the found atoms are joined into
one, and that atom is replaced by `B`. The goal is an `SE` goal, a final goal
`$ c * [H₁, …].prod ≤ R` such as `sep_run` leaves when it cannot close the end of a body, or any
entailment `P ≤ R` (its left side is first written as `$ 0 * [factors of P].prod`). An equation
that does not change the atoms is an error. The guide is in the header of
`WordRAM/Sep/Tactic.lean`.
-/

public section

open WordRAM.Sep

namespace WordRAM

/-! ### Lemmas -/

namespace SE

variable {w : ℕ} {p : Program} {names : List String} {l : List ℕ} {c : ℤ} {s : Stmt}
  {Q : Outcome → Regs → Assn} {pre mid post : List Assn} {A B : Assn}

/-- Join two atoms; the product takes the place of the first. -/
theorem join (h : SE w p names l c (pre ++ (A * B) :: (mid ++ post)) s Q) :
    SE w p names l c (pre ++ A :: (mid ++ B :: post)) s Q := by
  unfold SE at h ⊢
  rwa [show (pre ++ A :: (mid ++ B :: post)).prod = (pre ++ (A * B) :: (mid ++ post)).prod by
    simp only [List.prod_append, List.prod_cons]; ac_rfl]

/-- Join two atoms; the product takes the place of the first, with the second factor first. -/
theorem join' (h : SE w p names l c (pre ++ (B * A) :: (mid ++ post)) s Q) :
    SE w p names l c (pre ++ A :: (mid ++ B :: post)) s Q := by
  unfold SE at h ⊢
  rwa [show (pre ++ A :: (mid ++ B :: post)).prod = (pre ++ (B * A) :: (mid ++ post)).prod by
    simp only [List.prod_append, List.prod_cons]; ac_rfl]

end SE

namespace SepLe

variable {c : ℤ} {R : Assn} {pre mid post : List Assn} {A B : Assn}

/-- `SE.join` for a goal `$ c * Hs.prod ≤ R`. -/
theorem join (h : $ c * (pre ++ (A * B) :: (mid ++ post)).prod ≤ R) :
    $ c * (pre ++ A :: (mid ++ B :: post)).prod ≤ R := by
  rwa [show (pre ++ A :: (mid ++ B :: post)).prod = (pre ++ (A * B) :: (mid ++ post)).prod by
    simp only [List.prod_append, List.prod_cons]; ac_rfl]

/-- `SE.join'` for a goal `$ c * Hs.prod ≤ R`. -/
theorem join' (h : $ c * (pre ++ (B * A) :: (mid ++ post)).prod ≤ R) :
    $ c * (pre ++ A :: (mid ++ B :: post)).prod ≤ R := by
  rwa [show (pre ++ A :: (mid ++ B :: post)).prod = (pre ++ (B * A) :: (mid ++ post)).prod by
    simp only [List.prod_append, List.prod_cons]; ac_rfl]

/-- `SE.rewrite` for a goal `$ c * Hs.prod ≤ R`. -/
theorem rewrite (hAB : A = B) (h : $ c * (pre ++ B :: post).prod ≤ R) :
    $ c * (pre ++ A :: post).prod ≤ R := hAB ▸ h

/-- `SE.weaken` for a goal `$ c * Hs.prod ≤ R * gc`. -/
theorem weaken (hAB : A ≤ B * Assn.gc) (h : $ c * (pre ++ B :: post).prod ≤ R * Assn.gc) :
    $ c * (pre ++ A :: post).prod ≤ R * Assn.gc :=
  calc $ c * (pre ++ A :: post).prod = $ c * (A * (pre ++ post).prod) := by rw [Assn.prod_mid]
    _ ≤ $ c * (B * Assn.gc * (pre ++ post).prod) :=
        Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le hAB le_rfl)
    _ = $ c * (pre ++ B :: post).prod * Assn.gc := by rw [Assn.prod_mid]; ac_rfl
    _ ≤ R * Assn.gc * Assn.gc := Assn.mul_le_mul_of_le h le_rfl
    _ = R * Assn.gc := Assn.mul_gc_mul_gc R

end SepLe

namespace SepImpl

open Lean Meta Elab Tactic

/-! ### The goal -/

/-- The two kinds of goals of `sep_apply`. -/
inductive AGoal where
  /-- An `SE` goal. -/
  | se (G : SEG)
  /-- A goal `$ c * L.prod ≤ R`. -/
  | le (c R : Lean.Expr)

/-- The kind of the goal `g` and its atoms. -/
meta def aGoal? (g : MVarId) : MetaM (Option (AGoal × List Lean.Expr)) := g.withContext do
  if let some G ← getSEG? g then
    let some hs ← reduceList? G.Hs | return none
    return some (.se G, hs)
  let t := (← instantiateMVars (← g.getType)).consumeMData
  let some (_, _, P, R) := t.app4? ``LE.le | return none
  unless P.isAppOfArity ``HMul.hMul 6 do return none
  let a := P.getArg! 4
  let b := P.getArg! 5
  unless a.isAppOfArity ``Assn.credits 1 && b.isAppOfArity ``List.prod 4 do return none
  let some hs ← reduceList? b.appArg! | return none
  return some (.le a.appArg! R, hs)

/-- The goal of the kind `k` with the atoms `hs`. -/
meta def AGoal.expr (k : AGoal) (hs : List Lean.Expr) : MetaM Lean.Expr := do
  match k with
  | .se G => return { G with Hs := ← atomsLit hs }.expr
  | .le c R =>
    let P ← mkAppM ``HMul.hMul #[← mkAppM ``Assn.credits #[c],
      ← mkAppM ``List.prod #[← mkListLit assnTy hs]]
    mkAppM ``LE.le #[P, R]

/-- The name of a lemma for the kind `k`: `SE.n` or `SepLe.n`. -/
meta def AGoal.lem (k : AGoal) (n : String) : Name :=
  match k with
  | .se _ => Name.mkStr `WordRAM.SE n
  | .le .. => Name.mkStr `WordRAM.SepLe n

/-- Apply the lemma `n` of the kind `k` to `g`, which has the atoms `hs`, with the arguments
`fixed`; the new goal has the atoms `hs'`. The premise `hAB`, if given, is set to `pf`. -/
meta def aStep (k : AGoal) (g : MVarId) (n : String) (fixed : List (Name × Lean.Expr))
    (hs' : List Lean.Expr) (pf : Option Lean.Expr := none) : MetaM MVarId := do
  let find ← applyWith g (k.lem n) fixed
  if let some pf := pf then premAssign (← find `hAB) pf
  premGoal (← find `h) (some (← k.expr hs'))

/-- The factors of a product of assertions, from left to right. -/
meta partial def factors (e : Lean.Expr) : MetaM (List Lean.Expr) := do
  let e ← instantiateMVars e
  if e.isAppOfArity ``HMul.hMul 6 && (← isDefEq (← inferType e) assnTy) then
    return (← factors (e.getArg! 4)) ++ (← factors (e.getArg! 5))
  return [e]

/-- `x₁ * ⋯ * xₘ`, nested to the left. -/
meta def mkProdL : List Lean.Expr → MetaM Lean.Expr
  | [] => throwError "sep_apply: an empty product"
  | x :: xs => xs.foldlM (fun acc y => mkAppM ``HMul.hMul #[acc, y]) x

/-! ### The tactic -/

/-- A goal `$ c * (A * (B * C)) ≤ R`, written with products (as `sep_entail` leaves it), is
written as `$ c * [A, B, C].prod ≤ R`. Other goals are returned as they are. -/
meta def prodGoal (g : MVarId) : TacticM MVarId := g.withContext do
  let t := (← instantiateMVars (← g.getType)).consumeMData
  let some (_, _, P, R) := t.app4? ``LE.le | return g
  unless ← isDefEq (← inferType P) assnTy do return g
  -- a left side that is not `$ c * H` is read as `$ 0 * H`
  let pool := P.isAppOfArity ``HMul.hMul 6 && (P.getArg! 4).isAppOfArity ``Assn.credits 1
  let a ← if pool then pure (P.getArg! 4) else mkAppM ``Assn.credits #[← intLit 0]
  let b := if pool then P.getArg! 5 else P
  if pool && b.isAppOfArity ``List.prod 4 then return g
  let L ← mkListLit assnTy (← factors b)
  let heq ← mkFreshExprSyntheticOpaqueMVar
    (← mkEq P (← mkAppM ``HMul.hMul #[a, ← mkAppM ``List.prod #[L]]))
  unless ← runTac heq.mvarId! (← `(tactic| simp only [List.prod_cons, List.prod_nil, mul_one,
      Assn.credits_zero, one_mul, mul_assoc])) do
    return g
  let f ← withLocalDeclD `X assnTy fun X => do
    mkLambdaFVars #[X] (← mkAppM ``LE.le #[X, R])
  let g' ← mkFreshExprSyntheticOpaqueMVar
    (f.beta #[← mkAppM ``HMul.hMul #[a, ← mkAppM ``List.prod #[L]]])
  g.assign (← mkAppM ``Eq.mpr #[← mkAppM ``congrArg #[f, heq], g'])
  return g'.mvarId!

/-- `sep_apply` on `g` with the lemma `stx`. -/
meta def applyAtom (g : MVarId) (stx : Syntax) : StepM (List MVarId) := do
  let g ← if (← getSEG? g).isSome then
      match ← normSE g with
      | some g => pure g
      | none => return []
    else prodGoal g
  g.withContext do
  let some (k, hs) ← aGoal? g |
    throwError "sep_apply: the goal is not an `SE` goal or `$ c * [...].prod ≤ R`"
  let pf ← instantiateMVars (← elabTerm stx none (mayPostpone := true))
  let ty ← instantiateMVars (← inferType pf)
  let (newMVars, _, ty) ← forallMetaTelescope ty
  -- the lemma in the normal form of the atoms (such as `xs.length + 1` for `(x :: xs).length`)
  let ty ← clean ty
  let pf := mkAppN pf newMVars
  let (isEq, lhs, rhs, pf) ← match ty.eq? with
    | some (_, a, b) => pure (true, a, b, pf)
    | none =>
      match ty.app4? ``LE.le with
      | some (_, _, a, b) =>
        if b.isAppOfArity ``HMul.hMul 6 && (b.getArg! 5).isConstOf ``Assn.gc then
          pure (false, a, b.getArg! 4, pf)
        else if ← isDefEq (← inferType a) assnTy then
          -- `A ≤ B` gives `A ≤ B * gc`
          pure (false, a, b, ← mkAppM ``le_trans #[pf, ← mkAppM ``Assn.le_mul_gc #[b]])
        else throwError "sep_apply: the lemma is not `A ≤ B * gc`, `A ≤ B` or `A = B`{indentExpr ty}"
      | none => throwError "sep_apply: the lemma is not `A ≤ B * gc`, `A ≤ B` or `A = B`{indentExpr ty}"
  let fs ← factors lhs
  -- find an atom for each factor, and rewrite it to the factor
  let mut g := g
  let mut hs := hs.toArray
  let mut tags : Array (Option ℕ) := Array.replicate hs.size none
  for j in [:fs.length] do
    let fj ← instantiateMVars fs[j]!
    let free := (List.range hs.size).filter (tags[·]!.isNone)
    let ((i, hA), _) ← (do
        for i in free do
          if let some pf ← tryArgs g hs[i]! fj false then return (i, pf)
        for i in free do
          if let some pf ← tryArgs g hs[i]! fj true then return (i, pf)
        throwError "sep_apply: no atom matches{indentExpr fj}" : EntM (ℕ × Lean.Expr)).run {}
    let pre := hs.toList.take i
    let post := hs.toList.drop (i + 1)
    let fj ← instantiateMVars fj
    g ← aStep k g "rewrite" [(`pre, ← mkListLit assnTy pre), (`post, ← mkListLit assnTy post),
      (`A, hs[i]!), (`B, fj)] (pre ++ fj :: post) hA
    hs := hs.set! i fj
    tags := tags.set! i (some j)
  -- join the atoms of the factors, at the place of the first one
  let pos (t : Array (Option ℕ)) (j : ℕ) : ℕ := (t.findIdx? (· == some j)).getD 0
  let mut acc ← instantiateMVars fs[0]!
  for j in [1:fs.length] do
    let cur := pos tags 0
    let pj := pos tags j
    let fj ← instantiateMVars fs[j]!
    let joined ← mkAppM ``HMul.hMul #[acc, fj]
    let (a, b, n) := if cur < pj then (cur, pj, "join") else (pj, cur, "join'")
    let l := hs.toList
    let pre := l.take a
    let mid := (l.drop (a + 1)).take (b - a - 1)
    let post := l.drop (b + 1)
    let (A, B) := if cur < pj then (acc, fj) else (fj, acc)
    let hs' := pre ++ joined :: (mid ++ post)
    g ← aStep k g n [(`pre, ← mkListLit assnTy pre), (`mid, ← mkListLit assnTy mid),
      (`post, ← mkListLit assnTy post), (`A, A), (`B, B)] hs'
    hs := hs'.toArray
    let tl := tags.toList
    let tags' := tl.take a ++ some 0 :: ((tl.drop (a + 1)).take (b - a - 1) ++ tl.drop (b + 1))
    tags := tags'.toArray
    acc := joined
  let idx := pos tags 0
  let pre := hs.toList.take idx
  let post := hs.toList.drop (idx + 1)
  let preE ← mkListLit assnTy pre
  let postE ← mkListLit assnTy post
  -- the joined atom is the left side of the lemma, up to the order of the factors
  let lhs ← instantiateMVars lhs
  unless ← isDefEq acc lhs do
    let m ← mkFreshExprSyntheticOpaqueMVar (← mkEq acc lhs)
    unless ← runTac m.mvarId! (← `(tactic| ac_rfl)) do
      throwError "sep_apply: cannot order the atoms as{indentExpr lhs}"
    g ← aStep k g "rewrite" [(`pre, preE), (`post, postE), (`A, acc), (`B, lhs)]
      (pre ++ lhs :: post) m
  let rhs ← instantiateMVars rhs
  if isEq && (← withReducible (isDefEq lhs rhs)) then
    throwError "sep_apply: the lemma does not change the atoms{indentExpr lhs}"
  let pf ← instantiateMVars pf
  g ← aStep k g (if isEq then "rewrite" else "weaken") [(`pre, preE), (`post, postE), (`A, lhs),
    (`B, rhs)] (pre ++ rhs :: post) pf
  let mut out := []
  match k with
  | .se _ => if let some g' ← normSE g then out := [g']
  | .le .. => out := [g]
  -- the holes of the lemma that nothing fixed
  for m in newMVars do
    let m ← instantiateMVars m
    if m.isMVar then
      m.mvarId!.setKind .syntheticOpaque
      out := out ++ [m.mvarId!]
  return out

end SepImpl

open Lean Elab Tactic SepImpl

/-- Use `e : A ≤ B * gc`, `e : A ≤ B` or `e : A = B` on the atoms of the goal. `A` may be a product of
atoms; each factor must be an atom of the goal, up to `omega` on the arguments of type `ℕ`.
The goal is an `SE` goal or an entailment `$ c * H ≤ R`, with `H` a list product or a product
of atoms. A lemma that does not change the atoms (such as `rfl`) is an error. -/
syntax "sep_apply " term : tactic

elab_rules : tactic
  | `(tactic| sep_apply $e) => do
    let (gs, st) ← (applyAtom (← getMainGoal) e).run {}
    replaceMainGoal (gs ++ st.user.toList)

end WordRAM
