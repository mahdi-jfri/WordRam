module

public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Zify
public import Mathlib.Tactic.Linarith

/-!
# Word-size bounds

Every value a program computes must be a word, so proofs about programs are full of goals
`e < 2 ^ w`. Usually the context says that each quantity is at most a power of one size
parameter `N`, and it has one budget fact such as `(N + 2) ^ 5 ≤ 2 ^ w`. The tactic
`wram_fit` proves such goals.

`wram_fit` proves a goal `e < T` or `e ≤ T` over `ℕ`, usually with `T = 2 ^ w`:

1. it tries `omega`, which proves the linear goals;
2. it looks for a budget fact `B ≤ T` or `B < T` in the context;
3. it builds a term `e'` from `e`, by replacing each atom `a` of `e` that has a bound `a ≤ t` or
   `a < t` in the context (other than a bound by `T` itself) by `t`. The atoms of `e` are its
   parts that are not `+`, `*`, a power by a numeral, or a numeral. It proves `e ≤ e'` by
   `gcongr`, with the bounds from the context;
4. it proves `e' < B` (or `e' ≤ B`) as an inequality of polynomials: over `ℤ`, `ring_nf` puts
   `B - e'` in normal form, and `positivity` proves that it is positive (or nonnegative). This
   works when no coefficient of `B - e'` is negative, as a polynomial in the size parameters.
   Otherwise it tries `nlinarith`.

So it compares polynomials, not only degrees: a count of degrees alone does not see the
constant terms, which decide goals such as `N ^ 2 + N + 7 < (N + 3) ^ 2`.
-/

public section

namespace WordRAM

namespace FitImpl

open Lean Meta Elab Tactic

/-- `e` is a natural number literal. -/
meta def isNumeral (e : Lean.Expr) : Bool :=
  e.isRawNatLit || (e.isAppOfArity ``OfNat.ofNat 3 && (e.getArg! 1).isRawNatLit)

/-- The left and right sides of `a ≤ b` or `a < b` over `ℕ`, and whether it is strict. -/
meta def natIneq? (t : Lean.Expr) : MetaM (Option (Lean.Expr × Lean.Expr × Bool)) := do
  let t ← whnfR (← instantiateMVars t)
  match t.getAppFnArgs with
  | (``LE.le, #[ty, _, a, b]) =>
    if ← isDefEq ty (mkConst ``Nat) then return some (a, b, false) else return none
  | (``LT.lt, #[ty, _, a, b]) =>
    if ← isDefEq ty (mkConst ``Nat) then return some (a, b, true) else return none
  | _ => return none

/-- A bound `a ≤ t` or `a < t` from the context for the atom `a`, whose right side is not `T`. -/
meta def findBound (T a : Lean.Expr) : MetaM (Option Lean.Expr) := do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let some (l, r, _) ← natIneq? d.type | continue
    if ← withReducible (isDefEq r T) then continue
    if ← withReducible (isDefEq l a) then return some r
  return none

/-- Replace each atom of `e` that has a bound in the context by that bound. -/
meta partial def bound (T e : Lean.Expr) : MetaM Lean.Expr := do
  let e ← instantiateMVars e
  if isNumeral e then return e
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) => mkAppM ``HAdd.hAdd #[← bound T a, ← bound T b]
  | (``HMul.hMul, #[_, _, _, _, a, b]) => mkAppM ``HMul.hMul #[← bound T a, ← bound T b]
  | (``HPow.hPow, #[_, _, _, _, a, k]) =>
    if isNumeral k then mkAppM ``HPow.hPow #[← bound T a, k] else atom e
  | _ => atom e
where
  atom (e : Lean.Expr) : MetaM Lean.Expr := do
    return (← findBound T e).getD e

/-- Run a tactic on a goal, and fail unless it closes it. -/
meta def closeWith (g : MVarId) (tac : TSyntax `tactic) : TacticM Unit := do
  let gs ← Tactic.run g (evalTactic tac)
  unless gs.isEmpty do throwError "wram_fit: a goal is left"

/-- Prove `e ≤ e'` where `e'` replaces atoms of `e` by their bounds. -/
meta def closeMono (g : MVarId) : TacticM Unit := do
  closeWith g (← `(tactic| first
    | exact le_rfl
    | (gcongr <;> first | assumption | exact le_of_lt (by assumption) | omega)))

/-- Prove an inequality of polynomials over `ℕ` with nonnegative coefficients of the
difference. -/
meta def closePoly (g : MVarId) (strict : Bool) : TacticM Unit := do
  if strict then
    closeWith g (← `(tactic| first
      | omega
      | ((zify; rw [← sub_pos]; ring_nf) <;> positivity)
      | nlinarith))
  else
    closeWith g (← `(tactic| first
      | omega
      | ((zify; rw [← sub_nonneg]; ring_nf) <;> positivity)
      | nlinarith))

/-- Prove the goal `g : e < T` (`strict`) or `e ≤ T`, with the budget fact `hB : B ≤ T` or
`B < T` (`bstrict`). -/
meta def fitWith (g : MVarId) (e T : Lean.Expr) (strict : Bool) (hB B : Lean.Expr)
    (bstrict : Bool) : TacticM Unit := g.withContext do
  let e' ← bound T e
  let mono ← mkFreshExprMVar (← mkAppM ``LE.le #[e, e'])
  -- the polynomial step is strict exactly when the goal is strict and the budget is not
  let pstrict := strict && !bstrict
  let poly ← mkFreshExprMVar (← mkAppM (if pstrict then ``LT.lt else ``LE.le) #[e', B])
  -- `e' ⋈ T`, from the polynomial step and the budget
  let mid ← match pstrict, bstrict with
    | true, _ => mkAppM ``lt_of_lt_of_le #[poly, hB]
    | false, true => mkAppM ``lt_of_le_of_lt #[poly, hB]
    | false, false => mkAppM ``le_trans #[poly, hB]
  let proof ← if strict then mkAppM ``lt_of_le_of_lt #[mono, mid]
    else if bstrict then mkAppM ``le_trans #[mono, ← mkAppM ``le_of_lt #[mid]]
    else mkAppM ``le_trans #[mono, mid]
  unless ← isDefEq (← g.getType) (← inferType proof) do
    throwError "wram_fit: the proof does not have the type of the goal"
  closeMono mono.mvarId!
  closePoly poly.mvarId! pstrict
  g.assign proof

/-- The tactic `wram_fit` after `omega`: try each budget fact in turn. -/
meta def fitCore : TacticM Unit := withMainContext do
  let g ← getMainGoal
  let some (e, T, strict) ← natIneq? (← g.getType) |
    throwError "wram_fit: the goal is not `e < T` or `e ≤ T` over ℕ"
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let some (B, T', bstrict) ← natIneq? d.type | continue
    unless ← withReducible (isDefEq T' T) do continue
    let s ← saveState
    try
      fitWith g e T strict d.toExpr B bstrict
      replaceMainGoal []
      return
    catch _ => s.restore
  throwError "wram_fit: no budget fact `B ≤ T` in the context gives the goal"

end FitImpl

open Lean Elab Tactic in
/-- The main step of `wram_fit`, without the first try by `omega`. -/
elab "wram_fit_core" : tactic => FitImpl.fitCore

/-- Prove `e < T` or `e ≤ T` (usually `T = 2 ^ w`) from bounds of the atoms of `e` by
polynomials in size parameters, and a budget fact `B ≤ T` (see the header of
`WordRAM/Fit.lean`). -/
macro "wram_fit" : tactic => `(tactic| first | omega | wram_fit_core)

/-! ### Tests -/

example (a b N w : ℕ) (ha : a ≤ N) (hb : b ≤ N) (hB : (N + 3) ^ 2 ≤ 2 ^ w) :
    a * b + a + 7 < 2 ^ w := by
  wram_fit

example (h r i w : ℕ) (hB : h + r ≤ 2 ^ w) (hi : i < r) : h + i < 2 ^ w := by
  wram_fit

example (x L N w : ℕ) (hx : x ≤ (N + 2) ^ 3) (hL : L ≤ N) (hB : (N + 2) ^ 5 ≤ 2 ^ w) :
    x * (L + 1) < 2 ^ w := by
  wram_fit

/-- A non-strict goal, a strict bound of an atom, and a strict budget. -/
example (x y N w : ℕ) (hx : x < N) (hy : y ≤ N * N) (hB : 4 * (N + 1) ^ 3 < 2 ^ w) :
    x * y + 3 * x ≤ 2 ^ w := by
  wram_fit

end WordRAM
