/-
Copyright (c) 2023 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Lean.Elab.Tactic.Omega.Frontend
public import WordRAM.Sep.SparseOmega
public meta import Lean

/-!
# A copy of `omega` that shares the parts of its proofs

This is the `omega` of Lean core (`Lean/Elab/Tactic/Omega/OmegaM.lean`, `Core.lean` and
`Frontend.lean`, version 4.36.0), in the namespace `WordRAM.FastOmega`, without its tactic
front end. It differs in how it builds a proof:

* the list of atoms is built once per run of `omega` and shared;
* the proof of each fact of the problem is built once, however often the derivation uses it;
* the proof of each derived fact is built once (the derivation is a graph, not a tree);
* proofs represent constraint coefficients as sparse lists (`WordRAM.SparseOmega`);
* Fourier-Motzkin elimination counts bounds per variable before building the lists for the chosen
  variable.
-/

public meta section

set_option autoImplicit true

namespace WordRAM.FastOmega

namespace List

/-- The minimum non-zero entry in a list of natural numbers, or zero if all entries are zero. -/
def nonzeroMinimum (xs : _root_.List Nat) : Nat := xs.filter (· ≠ 0) |>.min? |>.getD 0

/-- The minimum absolute value of a nonzero entry, or zero if all entries are zero. -/
def minNatAbs (xs : _root_.List Int) : Nat := xs.map Int.natAbs |> nonzeroMinimum

/-- The maximum absolute value in a list of integers. -/
def maxNatAbs (xs : _root_.List Int) : Nat := xs.map Int.natAbs |>.max? |>.getD 0

end List

end WordRAM.FastOmega

open Lean Meta Omega

namespace WordRAM.FastOmega

/-- Context for the `OmegaM` monad, containing the user configurable options. -/
structure Context where
  /-- User configurable options for `omega`. -/
  cfg : OmegaConfig

/-- The internal state for the `OmegaM` monad, recording previously encountered atoms. -/
structure State where
  /-- The atoms up-to-defeq encountered so far. -/
  atoms : Std.HashMap Expr Nat := {}
  /-- The last term built by `atomsCoeffs`, with the number of atoms it lists. -/
  atomsCoeffsCache : Option (Nat × Expr) := none
  /-- The atoms, in the order of their indices. -/
  atomArr : Array Expr := #[]
  /-- The proofs of `mkCoordinateEvalAtomsEq`, by the term and the number of atoms. -/
  coordMemo : Std.HashMap (Expr × Nat) Expr := {}
  /-- The proofs that a linear combination evaluates to a term, by the term and the number of
  atoms (the proofs mention the list of atoms). -/
  proofMemo : Std.HashMap (Expr × Nat) Expr := {}

/-- An intermediate layer in the `OmegaM` monad. -/
abbrev OmegaM' := StateRefT State (ReaderT Context CanonM)

/--
Cache of expressions that have been visited, and their reflection as a linear combination.
-/
@[expose] def Cache : Type := Std.HashMap Expr (LinearCombo × OmegaM' Expr)

/--
The `OmegaM` monad maintains two pieces of state:
* the linear atoms discovered while processing hypotheses
* a cache mapping subexpressions of one side of a linear inequality to `LinearCombo`s
  (and a proof that the `LinearCombo` evaluates at the atoms to the original expression). -/
abbrev OmegaM := StateRefT Cache OmegaM'

/-- Instances of closed types of the library, found once per run of Lean. Finding `Mul Assn`
takes milliseconds, and the cache of instances of `MetaM` is lost whenever a tactic backtracks. -/
initialize instOnce : IO.Ref (Std.HashMap Expr Expr) ← IO.mkRef {}

/-- Comparisons of two terms (with the declaration being elaborated) that `sep_assumption`
found to fail, so that it does not try them again. -/
initialize oneSideFails : IO.Ref (Std.HashSet UInt64) ← IO.mkRef {}

/-- The results of `clean` (in `TacticBase`) by term and extra names: they depend on the term
only, and the tactics clean the same terms many times. -/
initialize cleanCache : IO.Ref (Std.HashMap (Expr × List Name) Expr) ← IO.mkRef {}

/-- The simp sets of `clean` by the names they unfold. -/
initialize cleanSets : IO.Ref (Std.HashMap (List Name) Simp.Context) ← IO.mkRef {}

/-- Pairs of a cell lemma and an atom (with the declaration being elaborated) that do not unify,
so that the search for a cell does not try them again. -/
initialize cellFails : IO.Ref (Std.HashSet UInt64) ← IO.mkRef {}

/-- The linear form of a term of `ℕ` built from `+`, products by numerals and numerals: a
constant and the coefficients of the other subterms (atoms). -/
partial def natLin (e : Expr) (k : Int := 1) (acc : Std.HashMap Expr Int × Int := ({}, 0)) :
    Std.HashMap Expr Int × Int :=
  let e := e.consumeMData
  if let some n := e.nat? then (acc.1, acc.2 + k * n)
  else if let some n := e.rawNatLit? then (acc.1, acc.2 + k * n)
  else if e.isAppOfArity ``HAdd.hAdd 6 then natLin (e.getArg! 5) k (natLin (e.getArg! 4) k acc)
  else if e.isAppOfArity ``HMul.hMul 6 && (e.getArg! 4).nat?.isSome then
    natLin (e.getArg! 5) (k * (e.getArg! 4).nat?.get!) acc
  else if e.isAppOfArity ``HMul.hMul 6 && (e.getArg! 5).nat?.isSome then
    natLin (e.getArg! 4) (k * (e.getArg! 5).nat?.get!) acc
  else
    let c := acc.1.getD e 0 + k
    (if c == 0 then acc.1.erase e else acc.1.insert e c, acc.2)

/-- Whether `a = b` is false in `ℕ` because the two sides have the same atoms with the same
coefficients and different constants. -/
def natDiffConst (a b : Expr) : Bool :=
  let (ma, ca) := natLin a
  let (mb, cb) := natLin b
  ca != cb && ma.size == mb.size && ma.toList.all fun (x, c) => mb.getD x 0 == c

/-- Synthesizes an instance of `ty` and keeps it across backtracking (for closed types of the
library only). -/
def synthOnce (ty : Expr) : MetaM Expr := do
  if let some i := (← instOnce.get)[ty]? then return i
  let i ← synthInstance ty
  instOnce.modify (·.insert ty i)
  return i

/-- Run a computation in the `OmegaM` monad, starting with no recorded atoms. -/
def OmegaM.run (m : OmegaM α) (cfg : OmegaConfig) : MetaM α :=
  m.run' (∅ : Std.HashMap ..) |>.run' {} { cfg } |>.run'

/-- Retrieve the user-specified configuration options. -/
def cfg : OmegaM OmegaConfig := do pure (← read).cfg

/-- Retrieve the list of atoms. -/
def atoms : OmegaM (Array Expr) := do
  return (← getThe State).atomArr

/-- Return the `Expr` representing the list of atoms. -/
def atomsList : OmegaM Expr := do mkListLit (.const ``Int []) (← atoms).toList

/-- Return the `Expr` representing the list of atoms as a `Coeffs`. -/
def atomsCoeffs : OmegaM Expr := do
  let st ← getThe State
  if let some (n, e) := st.atomsCoeffsCache then
    if n == st.atoms.size then return e
  let as := st.atomArr
  let int := Expr.const ``Int []
  let mut l : Expr := .app (.const ``List.nil [0]) int
  for i in [:as.size] do
    l := mkApp3 (.const ``List.cons [0]) int as[as.size - 1 - i]! l
  let e := .app (.const ``Coeffs.ofList []) l
  modifyThe State fun st' =>
    { st' with atomsCoeffsCache := some (st.atoms.size, e) }
  return e

/-- Run an `OmegaM` computation, restoring the state afterwards depending on the result. -/
def commitWhen (t : OmegaM (α × Bool)) : OmegaM α := do
  let state ← getThe State
  let cache ← getThe Cache
  let (a, r) ← t
  if !r then do
    modifyThe State fun _ => state
    modifyThe Cache fun _ => cache
  pure a

/--
Run an `OmegaM` computation, restoring the state afterwards.
-/
def withoutModifyingState (t : OmegaM α) : OmegaM α :=
  commitWhen (do pure (← t, false))

/-- Wrapper around `Expr.nat?` that also allows `Nat.cast`. -/
def natCast? (n : Expr) : Option Nat :=
  match n.getAppFnArgs with
  | (``Nat.cast, #[_, _, n]) => n.nat?
  | _ => n.nat?

/-- Wrapper around `Expr.int?` that also allows `Nat.cast`. -/
def intCast? (n : Expr) : Option Int :=
  match n.getAppFnArgs with
  | (``Nat.cast, #[_, _, n]) => n.nat?
  | _ => n.int?

/--
If `groundNat? e = some n`, then `e` is definitionally equal to `OfNat.ofNat n`.
-/
-- We may want to replace this with an implementation using
-- the internals of `simp (config := {ground := true})`
partial def groundNat? (e : Expr) : Option Nat :=
  match e.getAppFnArgs with
  | (``Nat.cast, #[_, _, n]) => groundNat? n
  | (``HAdd.hAdd, #[_, _, _, _, x, y]) => op (· + ·) x y
  | (``HMul.hMul, #[_, _, _, _, x, y]) => op (· * ·) x y
  | (``HSub.hSub, #[_, _, _, _, x, y]) => op (· - ·) x y
  | (``HDiv.hDiv, #[_, _, _, _, x, y]) => op (· / ·) x y
  | (``HPow.hPow, #[_, _, _, _, x, y]) => op (· ^ ·) x y
  | _ => e.nat?
where op (f : Nat → Nat → Nat) (x y : Expr) : Option Nat :=
  match groundNat? x, groundNat? y with
    | some x', some y' => some (f x' y')
    | _, _ => none

/--
If `groundInt? e = some i`,
then `e` is definitionally equal to the standard expression for `i`.
-/
partial def groundInt? (e : Expr) : Option Int :=
  match e.getAppFnArgs with
  | (``Nat.cast, #[_, _, n]) => groundNat? n
  | (``HAdd.hAdd, #[_, _, _, _, x, y]) => op (· + ·) x y
  | (``HMul.hMul, #[_, _, _, _, x, y]) => op (· * ·) x y
  | (``HSub.hSub, #[_, _, _, _, x, y]) => op (· - ·) x y
  | (``HDiv.hDiv, #[_, _, _, _, x, y]) => op (· / ·) x y
  | (``HPow.hPow, #[_, _, _, _, x, y]) => match groundInt? x, groundNat? y with
    | some x', some y' => some (x' ^ y')
    | _, _ => none
  | _ => e.int?
where op (f : Int → Int → Int) (x y : Expr) : Option Int :=
  match groundInt? x, groundInt? y with
    | some x', some y' => some (f x' y')
    | _, _ => none

/-- Construct the term with type hint `(Eq.refl a : a = b)`-/
def mkEqReflWithExpectedType (a b : Expr) : MetaM Expr := do
  return mkExpectedPropHint (← mkEqRefl a) (← mkEq a b)

/--
Analyzes a newly recorded atom,
returning a collection of interesting facts about it that should be added to the context.
-/
def analyzeAtom (e : Expr) : OmegaM (List Expr) := do
  match e.getAppFnArgs with
  | (``Nat.cast, #[.const ``Int [], _, e']) =>
    -- Casts of natural numbers are non-negative.
    let mut r := [Expr.app (.const ``Int.natCast_nonneg []) e']
    match (← cfg).splitNatSub, e'.getAppFnArgs with
      | true, (``HSub.hSub, #[_, _, _, _, a, b]) =>
        -- `((a - b : Nat) : Int)` gives a dichotomy
        r := r.insert (mkApp2 (.const ``Int.ofNat_sub_dichotomy []) a b)
      | _, (``Int.natAbs, #[x]) =>
        r := r.insert (mkApp (.const ``Int.le_natAbs []) x)
        r := r.insert (mkApp (.const ``Int.neg_le_natAbs []) x)
      | _, (``Fin.val, #[n, i]) =>
        r := r.insert (mkApp2 (.const ``Fin.isLt []) n i)
      | _, (``BitVec.toNat, #[n, x]) =>
        r := r.insert (mkApp2 (.const ``BitVec.isLt []) n x)
      | _, _ => pure ()
    return r
  | (``HDiv.hDiv, #[_, _, _, _, x, k]) => match natCast? k with
    | none
    | some 0 => pure ∅
    | some _ =>
      -- `k * x/k ≤ x < k * x/k + k`
      let ne_zero := mkApp3 (.const ``Ne [1]) (.const ``Int []) k (toExpr (0 : Int))
      let pos := mkApp4 (.const ``LT.lt [0]) (.const ``Int []) (.const ``Int.instLTInt [])
        (toExpr (0 : Int)) k
      pure [mkApp3 (.const ``Int.mul_ediv_self_le []) x k (← mkDecideProof ne_zero),
            mkApp3 (.const ``Int.lt_mul_ediv_self_add []) x k (← mkDecideProof pos)]
  | (``HMod.hMod, #[_, _, _, _, x, k]) =>
    match k.getAppFnArgs with
    | (``HPow.hPow, #[_, _, _, _, b, exp]) => match natCast? b with
      | none
      | some 0 => pure ∅
      | some _ =>
        let b_pos := mkApp4 (.const ``LT.lt [0]) (.const ``Int []) (.const ``Int.instLTInt [])
          (toExpr (0 : Int)) b
        let pow_pos := mkApp3 (.const ``Lean.Omega.Int.pos_pow_of_pos []) b exp (← mkDecideProof b_pos)
        pure [mkApp3 (.const ``Int.emod_nonneg []) x k
                (mkApp3 (.const ``Int.ne_of_gt []) k (toExpr (0 : Int)) pow_pos),
              mkApp3 (.const ``Int.emod_lt_of_pos []) x k pow_pos]
    | (``Nat.cast, #[.const ``Int [], _, k']) =>
      match k'.getAppFnArgs with
      | (``HPow.hPow, #[_, _, _, _, b, exp]) => match natCast? b with
        | none
        | some 0 => pure ∅
        | some _ =>
          let b_pos := mkApp4 (.const ``LT.lt [0]) (.const ``Nat []) (.const ``instLTNat [])
            (toExpr (0 : Nat)) b
          let pow_pos := mkApp3 (.const ``Nat.pow_pos []) b exp (← mkDecideProof b_pos)
          let cast_pos := mkApp2 (.const ``Int.ofNat_pos_of_pos []) k' pow_pos
          pure [mkApp3 (.const ``Int.emod_nonneg []) x k
                  (mkApp3 (.const ``Int.ne_of_gt []) k (toExpr (0 : Int)) cast_pos),
                mkApp3 (.const ``Int.emod_lt_of_pos []) x k cast_pos]
      | _ =>  match x.getAppFnArgs with
        | (``Nat.cast, #[.const ``Int [], _, x']) =>
          -- Since we push coercions inside `%`, we need to record here that
          -- `(x : Int) % (y : Int)` is non-negative.
          pure [mkApp2 (.const ``Int.emod_ofNat_nonneg []) x' k]
        | _ => pure ∅
    | _ => pure ∅
  | (``Min.min, #[_, _, x, y]) =>
    pure [mkApp2 (.const ``Int.min_le_left []) x y, mkApp2 (.const ``Int.min_le_right []) x y]
  | (``Max.max, #[_, _, x, y]) =>
    pure [mkApp2 (.const ``Int.le_max_left []) x y, mkApp2 (.const ``Int.le_max_right []) x y]
  | (``ite, #[α, i, dec, t, e]) =>
      if α == (.const ``Int []) then
        pure [mkApp5 (.const ``ite_disjunction [0]) α i dec t e]
      else
        pure []
  | _ => pure ∅

/--
Look up an expression in the atoms, recording it if it has not previously appeared.

Return its index, and, if it is new, a collection of interesting facts about the atom.
* for each new atom `a` of the form `((x : Nat) : Int)`, the fact that `0 ≤ a`
* for each new atom `a` of the form `x / k`, for `k` a positive numeral, the facts that
  `k * a ≤ x < k * a + k`
* for each new atom of the form `((a - b : Nat) : Int)`, the fact:
  `b ≤ a ∧ ((a - b : Nat) : Int) = a - b ∨ a < b ∧ ((a - b : Nat) : Int) = 0`
-/
def lookup (e : Expr) : OmegaM (Nat × Option (List Expr)) := do
  let c ← getThe State
  let e ← canon e
  match c.atoms[e]? with
  | some i => return (i, none)
  | none =>
  trace[omega] "New atom: {e}"
  let facts ← analyzeAtom e
  if ← isTracingEnabledFor `omega then
    unless facts.isEmpty do
      trace[omega] "New facts: {← facts.mapM fun e => inferType e}"
  let i ← modifyGetThe State fun c =>
    (c.atoms.size, { c with atoms := c.atoms.insert e c.atoms.size, atomArr := c.atomArr.push e })
  return (i, some facts)

end WordRAM.FastOmega


namespace WordRAM.FastOmega


open Lean (Expr)
open Lean Meta Omega

open Lean in
instance : ToExpr LinearCombo where
  toExpr lc :=
    (Expr.const ``LinearCombo.mk []).app (toExpr lc.const) |>.app (toExpr lc.coeffs)
  toTypeExpr := .const ``LinearCombo []

open Lean in
instance : ToExpr Constraint where
  toExpr s :=
    (Expr.const ``Constraint.mk []).app (toExpr s.lowerBound) |>.app (toExpr s.upperBound)
  toTypeExpr := .const ``Constraint []

/-- The nonzero coefficients of `x`, with their indices. -/
def sparseOf (x : Coeffs) : List (Nat × Int) := Id.run do
  let mut out : Array (Nat × Int) := #[]
  let mut i := 0
  for c in (x : List Int) do
    if c != 0 then out := out.push (i, c)
    i := i + 1
  return out.toList

/-- The term of the sparse coefficients of `x`. -/
def sparseE (x : Coeffs) : Expr := toExpr (sparseOf x)

/-- The term of the sparse form of a linear combination. -/
def slinE (lc : LinearCombo) : Expr :=
  mkApp2 (.const ``WordRAM.SparseOmega.SLin.mk []) (toExpr lc.const) (sparseE lc.coeffs)

/-- A constant of `WordRAM/Sep/SparseOmega.lean`. -/
def so (n : Name) : Expr := .const (`WordRAM.SparseOmega ++ n) []

/-- The proof `Eq.refl b : b = b` for a Boolean `b`, showing that a term which the kernel computes
to `b` is `b`. -/
def boolRfl (b : Bool) : Expr :=
  mkApp2 (.const ``Eq.refl [1]) (.const ``Bool []) (.const (if b then ``Bool.true else ``Bool.false) [])

/--
A delayed proof that a constraint is satisfied at the atoms.
-/
abbrev Proof : Type := OmegaM Expr

/--
Our internal representation of an argument "justifying" that a constraint holds on some coefficients.
We'll use this to construct the proof term once a contradiction is found.
-/
inductive Justification : Constraint → Coeffs → Type
  /--
  `Problem.assumptions[i]` generates a proof that `s.sat' coeffs atoms`
  -/
  | assumption (s : Constraint) (x : Coeffs) (i : Nat) : Justification s x
  /-- The result of `tidy` on another `Justification`. -/
  | tidy (j : Justification s c) : Justification (tidyConstraint s c) (tidyCoeffs s c)
  /-- The result of `combine` on two `Justifications`. -/
  | combine {s t c} (j : Justification s c) (k : Justification t c) : Justification (s.combine t) c
  /-- A linear `combo` of two `Justifications`. -/
  | combo {s t x y} (a : Int) (j : Justification s x) (b : Int) (k : Justification t y) :
    Justification (Constraint.combo a s b t) (Coeffs.combo a x b y)
  /--
  The justification for the constraint constructed using "balanced mod" while
  eliminating an equality.
  -/
  | bmod (m : Nat) (r : Int) (i : Nat) {x} (j : Justification (.exact r) x) :
      Justification (.exact (Int.bmod r m)) (bmod_coeffs m i x)

/-- Wrapping for `Justification.tidy` when `tidy?` is nonempty. -/
nonrec def Justification.tidy? (j : Justification s c) : Option (Σ s' c', Justification s' c') :=
  match tidy? (s, c) with
  | some _ => some ⟨_, _, tidy j⟩
  | none => none

namespace Justification

private def bullet (s : String) := "• " ++ s.replace "\n" "\n  "

/-- Print a `Justification` as an indented tree structure. -/
def toString : Justification s x → String
  | assumption _ _ i => s!"{x} ∈ {s}: assumption {i}"
  | @tidy s' x' j =>
    if s == s' && x == x' then j.toString else s!"{x} ∈ {s}: tidying up:\n" ++ bullet j.toString
  | combine j k =>
    s!"{x} ∈ {s}: combination of:\n" ++ bullet j.toString ++ "\n" ++ bullet k.toString
  | combo a j b k =>
    s!"{x} ∈ {s}: {a} * x + {b} * y combo of:\n" ++ bullet j.toString ++ "\n" ++ bullet k.toString
  | bmod m _ i j =>
    s!"{x} ∈ {s}: bmod with m={m} and i={i} of:\n" ++ bullet j.toString

instance : ToString (Justification s x) where toString := toString

open Lean

/-- Construct the proof term associated to a `tidy` step. -/
def tidyProof (s : Constraint) (x : Coeffs) (v : Expr) (prf : Expr) : Expr :=
  mkApp4 (.const ``tidy_sat []) (toExpr s) (toExpr x) v prf

/-- Construct the proof term associated to a `combine` step. -/
def combineProof (s t : Constraint) (x : Coeffs) (v : Expr) (ps pt : Expr) : Expr :=
  mkApp6 (.const ``Constraint.combine_sat' []) (toExpr s) (toExpr t) (toExpr x) v ps pt

/-- Construct the proof term associated to a `combo` step. -/
def comboProof (s t : Constraint) (a : Int) (x : Coeffs) (b : Int) (y : Coeffs)
    (v : Expr) (px py : Expr) : Expr :=
  mkApp9 (.const ``combo_sat' []) (toExpr s) (toExpr t) (toExpr a) (toExpr x) (toExpr b) (toExpr y)
    v px py

/-- Construct the proof term associated to a `bmod` step. -/
def bmodProof (m : Nat) (r : Int) (i : Nat) (x : Coeffs) (v : Expr) (w : Expr) : MetaM Expr := do
  let m := toExpr m
  let r := toExpr r
  let i := toExpr i
  let x := toExpr x
  let h ← mkDecideProof (mkApp4 (.const ``LE.le [.zero]) (.const ``Nat []) (.const ``instLENat [])
    (.app (.const ``Coeffs.length []) x) i)
  let lhs := mkApp2 (.const ``Coeffs.get []) v i
  let rhs := mkApp3 (.const ``bmod_div_term []) m x v
  let p ← mkEqReflWithExpectedType lhs rhs
  return mkApp8 (.const ``bmod_sat []) m r i x v h p w

-- TODO could we increase sharing in the proof term here?

/-- The proofs built so far while proving one contradiction: those of the facts of the problem,
by their index, and those of derived facts, by the address of their justification. -/
structure ProofCache where
  /-- The proofs of the facts of the problem. -/
  assumptions : Std.HashMap Nat Expr := {}
  /-- The proofs of derived facts. -/
  derived : Std.HashMap USize Expr := {}
  /-- The terms of lists of coefficients, so that equal lists are one shared term. -/
  coeffs : Std.HashMap (List Int) Expr := {}
  /-- The terms of constraints. -/
  constraints : Std.HashMap (Option Int × Option Int) Expr := {}

/-- The term of a list of coefficients, shared. -/
def coeffsE (x : Coeffs) : StateRefT ProofCache OmegaM Expr := do
  if let some e := (← get).coeffs[(x : List Int)]? then return e
  let e := sparseE x
  modify fun st => { st with coeffs := st.coeffs.insert x e }
  return e

/-- The term of a constraint, shared. -/
def constraintE (c : Constraint) : StateRefT ProofCache OmegaM Expr := do
  if let some e := (← get).constraints[(c.lowerBound, c.upperBound)]? then return e
  let e := toExpr c
  modify fun st => { st with constraints := st.constraints.insert (c.lowerBound, c.upperBound) e }
  return e

/-- The sparse proof of a `tidy` step, from the proof `pj` of `s` on `x`: the steps of `tidy?`
(`positivize?`, then `normalize?`), each by its lemma, so that the kernel computes no `gcd`. -/
def tidyProofS (s : Constraint) (x : Coeffs) (v : Expr) (pj : Expr) :
    StateRefT ProofCache OmegaM Expr := do
  let mut s := s
  let mut x := x
  let mut p := pj
  if x.leading < 0 then
    p := mkApp4 (so `neg_sat) (← constraintE s) (← coeffsE x) v p
    s := s.neg
    x := Coeffs.smul x (-1)
  let g := Coeffs.gcd x
  if g = 0 then
    if s.sat 0 then
      p := mkApp2 (so `trivial_sat) (← coeffsE x) v
    else
      p := mkApp4 (so `impossible_sat) (← constraintE s) v (boolRfl false) p
  else if g ≠ 1 then
    p := mkApp7 (so `div_sat) (← constraintE s) (← coeffsE x) v (toExpr g) (boolRfl false)
      (boolRfl true) p
  return p

mutual

/-- Implementation of `proofShared`, keyed by the addresses of justifications. A derivation is a
graph in which a fact may be used many times, so each node is proved once and its proof is
shared. -/
unsafe def proofSharedImpl (v : Expr) (assumptions : Array Proof) (j : Justification s c) :
    StateRefT ProofCache OmegaM Expr := do
  let key := ptrAddrUnsafe j
  if let some e := (← get).derived[key]? then return e
  let e ← proofNode v assumptions j
  modify fun st => { st with derived := st.derived.insert key e }
  return e

/-- The proof of one node of a derivation, from the shared proofs of its parts. -/
unsafe def proofNode (v : Expr) (assumptions : Array Proof) :
    Justification s c → StateRefT ProofCache OmegaM Expr
  | assumption _ _ i => do
    match (← get).assumptions[i]? with
    | some e => pure e
    | none =>
      let e ← (assumptions[i]! : OmegaM Expr)
      modify fun st => { st with assumptions := st.assumptions.insert i e }
      pure e
  | @tidy s c j => do
    let pj ← proofSharedImpl v assumptions j
    tidyProofS s c v pj
  | @combine s t c j k => do
    let pj ← proofSharedImpl v assumptions j
    let pk ← proofSharedImpl v assumptions k
    return mkApp6 (so `combine_sat)
      (← constraintE s) (← constraintE t) (← coeffsE c) v pj pk
  | @combo s t x y a j b k => do
    let pj ← proofSharedImpl v assumptions j
    let pk ← proofSharedImpl v assumptions k
    return mkApp9 (so `combo_sat)
      (← constraintE s) (← constraintE t) (toExpr a) (← coeffsE x) (toExpr b) (← coeffsE y) v pj pk
  | @bmod m r i x j => do
    let pj ← proofSharedImpl v assumptions j
    -- through the lists of Lean's `omega`
    let dense := mkApp4 (so `dense_of_sparse) (toExpr (Constraint.exact r)) (toExpr x) v pj
    let b ← bmodProof m r i x v dense
    return mkApp4 (so `sparse_of_dense) (toExpr (Constraint.exact (Int.bmod r m)))
      (mkApp3 (.const ``bmod_coeffs []) (toExpr m) (toExpr i) (toExpr x)) v b

end

/-- Constructs a sparse proof that the constraint `s` holds on `c` at `v`, building the proof of
each node of the derivation once. -/
@[implemented_by proofSharedImpl]
opaque proofShared (v : Expr) (assumptions : Array Proof) (j : Justification s c) :
    StateRefT ProofCache OmegaM Expr

/-- Constructs a proof that `s.sat' c v = true` -/
def proof (v : Expr) (assumptions : Array Proof) (j : Justification s c) : Proof :=
  (proofShared v assumptions j).run' {}

end Justification

/-- A `Justification` bundled together with its parameters. -/
structure Fact where
  /-- The coefficients of a constraint. -/
  coeffs : Coeffs
  /-- The constraint. -/
  constraint : Constraint
  /-- The justification of a derived fact. -/
  justification : Justification constraint coeffs

namespace Fact

instance : ToString Fact where
  toString f := toString f.justification

/-- `tidy`, implemented on `Fact`. -/
def tidy (f : Fact) : Fact :=
  match f.justification.tidy? with
  | some ⟨constraint, coeffs, justification⟩ => { coeffs, constraint, justification }
  | none => f

/-- `combo`, implemented on `Fact`. -/
def combo (a : Int) (f : Fact) (b : Int) (g : Fact) : Fact :=
  { coeffs := .combo a f.coeffs b g.coeffs
    constraint := .combo a f.constraint b g.constraint
    justification := .combo a f.justification b g.justification }

end Fact

/--
A `omega` problem.

This is a hybrid structure:
it contains both `Expr` objects giving proofs of the "ground" assumptions
(or rather continuations which will produce the proofs when needed)
and internal representations of the linear constraints that we manipulate in the algorithm.

While the algorithm is running we do not synthesize any new `Expr` proofs: proof extraction happens
only once we've found a contradiction.
-/
structure Problem where
  /-- The ground assumptions that the algorithm starts from. -/
  assumptions : Array Proof := ∅
  /-- The number of variables in the problem. -/
  numVars : Nat := 0
  /-- The current constraints, indexed by their coefficients. -/
  constraints : Std.HashMap Coeffs Fact := ∅
  /--
  The coefficients for which `constraints` contains an exact constraint (i.e. an equality).
  -/
  equalities : Std.HashSet Coeffs := ∅
  /--
  Equations that have already been used to eliminate variables,
  along with the variable which was removed, and its coefficient (either `1` or `-1`).
  The earlier elements are more recent,
  so if these are being reapplied it is essential to use `List.foldr`.
  -/
  eliminations : List (Fact × Nat × Int) := []
  /-- Whether the problem is possible. -/
  possible : Bool := true
  /-- If the problem is impossible, then `proveFalse?` will contain a proof of `False`. -/
  proveFalse? : Option Proof := none
  /-- Invariant between `possible` and `proveFalse?`. -/
  proveFalse?_spec : possible || proveFalse?.isSome := by rfl
  /--
  If we have found a contradiction,
  `explanation?` will contain a human readable account of the derivation.
  -/
  explanation? : Thunk String := ""

namespace Problem

/-- Check if a problem has no constraints. -/
def isEmpty (p : Problem) : Bool := p.constraints.isEmpty

instance : ToString Problem where
  toString p :=
    if p.possible then
      if p.isEmpty then
        "trivial"
      else
        "\n".intercalate <|
          (p.constraints.toList.map fun ⟨coeffs, ⟨_, cst, _⟩⟩ => s!"{coeffs} ∈ {cst}")
    else
      "impossible"

open Lean in
/--
Takes a proof that `s.sat' x v` for some `s` such that `s.isImpossible`,
and constructs a proof of `False`.
-/
def proveFalse {s x} (j : Justification s x) (assumptions : Array Proof) : Proof := do
  let v ← atomsCoeffs
  let prf ← j.proof v assumptions
  let s := toExpr s
  return mkApp5 (so `not_sat) s (sparseE x) v (boolRfl true) prf

/--
Insert a constraint into the problem,
without checking if there is already a constraint for these coefficients.
-/
def insertConstraint (p : Problem) : Fact → Problem
  | f@⟨x, s, j⟩ =>
    if s.isImpossible then
      { p with
        possible := false
        proveFalse? := some (proveFalse j p.assumptions)
        explanation? := Thunk.mk fun _ => j.toString
        proveFalse?_spec := rfl }
    else
      { p with
        numVars := max p.numVars x.length
        constraints := p.constraints.insert x f
        proveFalse?_spec := p.proveFalse?_spec
        equalities :=
        if f.constraint.isExact then
          p.equalities.insert x
        else
          p.equalities }

/--
Add a constraint into the problem,
combining it with any existing constraints for the same coefficients.
-/
def addConstraint (p : Problem) : Fact → Problem
  | f@⟨x, s, j⟩ =>
    if p.possible then
      match p.constraints[x]? with
      | none =>
        match s with
        | .trivial => p
        | _ => p.insertConstraint f
      | some ⟨x', t, k⟩ =>
        if h : x = x' then
          let r := s.combine t
          if r = t then
            -- No need to overwrite the existing fact
            -- with the same fact with a more complicated justification
            p
          else
            if r = s then
              -- The new constraint is strictly stronger, no need to combine with the old one:
              p.insertConstraint ⟨x, s, j⟩
            else
              p.insertConstraint ⟨x, s.combine t, j.combine (h ▸ k)⟩
        else
          p -- unreachable
    else
      p

/--
Walk through the equalities, finding either the first equality with minimal coefficient `±1`,
or otherwise the equality with minimal `(r.minNatAbs, r.maxNatAbs)` (ordered lexicographically).

Returns the coefficients of the equality, along with the value of `minNatAbs`.

Although we don't need to run a termination proof here, it's nevertheless important that we use this
ordering so the algorithm terminates in practice!
-/
def selectEquality (p : Problem) : Option (Coeffs × Nat) :=
  p.equalities.fold (init := none) fun
  | none, c => (c, (List.minNatAbs c))
  | some (r, m), c =>
    if 2 ≤ m then
      let m' := (List.minNatAbs c)
      if (m' < m || m' = m && (List.maxNatAbs c) < (List.maxNatAbs r)) then
        (c, m')
      else
        (r, m)
    else
      (r, m)

/--
If we have already solved some equalities, apply those to some new `Fact`.
-/
def replayEliminations (p : Problem) (f : Fact) : Fact :=
  p.eliminations.foldr (init := f) fun (f, i, s) g =>
    match Coeffs.get g.coeffs i with
    | 0 => g
    | y => Fact.combo (-1 * s * y) f 1 g

/--
Solve an "easy" equality, i.e. one with a coefficient that is `±1`.

After solving, the variable will have been eliminated from all constraints.
-/
def solveEasyEquality (p : Problem) (c : Coeffs) : Problem :=
  let i := c.findIdx? (·.natAbs = 1) |>.getD 0 -- findIdx? is always some
  let sign := c.get i |> Int.sign
  match p.constraints[c]? with
  | some f =>
    let init :=
    { assumptions := p.assumptions
      eliminations := (f, i, sign) :: p.eliminations }
    p.constraints.fold (init := init) fun p' coeffs g =>
      match Coeffs.get coeffs i with
      | 0 =>
        p'.addConstraint g
      | ci =>
        let k := -1 * sign * ci
        p'.addConstraint (Fact.combo k f 1 g).tidy
  | _ => p -- unreachable

open Lean in
/--
We deal with a hard equality by introducing a new easy equality.

After solving the easy equality,
the minimum lexicographic value of `(c.minNatAbs, c.maxNatAbs)` will have been reduced.
-/
def dealWithHardEquality (p : Problem) (c : Coeffs) : OmegaM Problem :=
  match p.constraints[c]? with
  | some ⟨_, ⟨some r, some r'⟩, j⟩ => do
    let m := (List.minNatAbs c) + 1
    -- We have to store the valid value of the newly introduced variable in the atoms.
    let x := mkApp3 (.const ``bmod_div_term []) (toExpr m) (toExpr c) (← atomsCoeffs)
    let (i, facts?) ← lookup x
    if hr : r' = r then
      match facts? with
      | none => throwError "When solving hard equality, new atom had been seen before!"
      | some facts => if ! facts.isEmpty then
        throwError "When solving hard equality, there were unexpected new facts!"
      return p.addConstraint { coeffs := _, constraint := _, justification := (hr ▸ j).bmod m r i }
    else
      throwError "Invalid constraint, expected an equation." -- unreachable
  | _ =>
    return p -- unreachable

/--
Solve an equality, by deciding whether it is easy (has a `±1` coefficient) or hard,
and delegating to the appropriate function.
-/
def solveEquality (p : Problem) (c : Coeffs) (m : Nat) : OmegaM Problem :=
  if m = 1 then
    return p.solveEasyEquality c
  else
    p.dealWithHardEquality c

/-- Recursively solve all equalities. -/
partial def solveEqualities (p : Problem) : OmegaM Problem :=
  if p.possible then
    match p.selectEquality with
    | some (c, m) => do (← p.solveEquality c m).solveEqualities
    | none => return p
  else return p

open Constraint

open Lean in
/-- Constructing the proof term for `addInequality`. -/
def addInequality_proof (c : Int) (x : Coeffs) (p : Proof) : Proof := do
  return mkApp4 (so `ineq_sat) (toExpr c) (sparseE x) (← atomsCoeffs) (← p)

open Lean in
/-- Constructing the proof term for `addEquality`. -/
def addEquality_proof (c : Int) (x : Coeffs) (p : Proof) : Proof := do
  return mkApp4 (so `eq_sat) (toExpr c) (sparseE x) (← atomsCoeffs) (← p)

/--
Helper function for adding an inequality of the form `const + Coeffs.dot coeffs atoms ≥ 0`
to a `Problem`.

(This is only used while initializing a `Problem`. During elimination we use `addConstraint`.)
-/
-- We are given `prf? : const + Coeffs.dot coeffs atoms ≥ 0`,
-- and need to transform this to `Coeffs.dot coeffs atoms ≥ -const`.
def addInequality (p : Problem) (const : Int) (coeffs : Coeffs) (prf? : Option Proof) : Problem :=
  let prf := prf?.getD (do mkSorry (← mkFreshExprMVar none) false)
  let i := p.assumptions.size
  let p' := { p with assumptions := p.assumptions.push (addInequality_proof const coeffs prf) }
  let f : Fact :=
  { coeffs
    constraint := { lowerBound := some (-const), upperBound := none }
    justification := .assumption _ _ i }
  let f := p.replayEliminations f
  let f := f.tidy
  p'.addConstraint f

/--
Helper function for adding an equality of the form `const + Coeffs.dot coeffs atoms = 0`
to a `Problem`.

(This is only used while initializing a `Problem`. During elimination we use `addConstraint`.)
-/
def addEquality (p : Problem) (const : Int) (coeffs : Coeffs) (prf? : Option Proof) : Problem :=
  let prf := prf?.getD (do mkSorry (← mkFreshExprMVar none) false)
  let i := p.assumptions.size
  let p' := { p with assumptions := p.assumptions.push (addEquality_proof const coeffs prf) }
  let f : Fact :=
  { coeffs
    constraint := { lowerBound := some (-const), upperBound := some (-const) }
    justification := .assumption _ _ i }
  let f := p.replayEliminations f
  let f := f.tidy
  p'.addConstraint f

/-- Folding `addInequality` over a list. -/
def addInequalities (p : Problem) (ineqs : List (Int × Coeffs × Option Proof)) : Problem :=
  ineqs.foldl (init := p) fun p ⟨const, coeffs, prf?⟩ => p.addInequality const coeffs prf?

/-- Folding `addEquality` over a list. -/
def addEqualities (p : Problem) (eqs : List (Int × Coeffs × Option Proof)) : Problem :=
  eqs.foldl (init := p) fun p ⟨const, coeffs, prf?⟩ => p.addEquality const coeffs prf?

/-- Representation of the data required to run Fourier-Motzkin elimination on a variable. -/
structure FourierMotzkinData where
  /-- Which variable is being eliminated. -/
  var : Nat
  /-- The "irrelevant" facts which do not involve the target variable. -/
  irrelevant : List Fact := []
  /--
  The facts which give a lower bound on the target variable,
  and the coefficient of the target variable in each.
  -/
  lowerBounds : List (Fact × Int) := []
  /--
  The facts which give an upper bound on the target variable,
  and the coefficient of the target variable in each.
  -/
  upperBounds : List (Fact × Int) := []
  /--
  Whether the elimination would be exact, because all of the lower bound coefficients are `±1`.
  -/
  lowerExact : Bool := true
  /--
  Whether the elimination would be exact, because all of the upper bound coefficients are `±1`.
  -/
  upperExact : Bool := true
deriving Inhabited

instance : ToString FourierMotzkinData where
  toString d :=
    let irrelevant := d.irrelevant.map fun ⟨x, s, _⟩ => s!"{x} ∈ {s}"
    let lowerBounds := d.lowerBounds.map fun ⟨⟨x, s, _⟩, _⟩ => s!"{x} ∈ {s}"
    let upperBounds := d.upperBounds.map fun ⟨⟨x, s, _⟩, _⟩ => s!"{x} ∈ {s}"
    s!"Fourier-Motzkin elimination data for variable {d.var}\n"
      ++ s!"• irrelevant: {irrelevant}\n"
      ++ s!"• lowerBounds: {lowerBounds}\n"
      ++ s!"• upperBounds: {upperBounds}"

/-- Select the variable for Fourier-Motzkin elimination and collect its bounds: first count the
lower and upper bounds of each variable and whether they are exact, prefer eliminations that
introduce no new inequalities or are exact, then build the lists for the chosen variable only. -/
def fourierMotzkinFast (p : Problem) : FourierMotzkinData := Id.run do
  let n := p.numVars
  let mut lo : Array Nat := .replicate n 0
  let mut up : Array Nat := .replicate n 0
  let mut loEx : Array Bool := .replicate n true
  let mut upEx : Array Bool := .replicate n true
  for (_, ⟨xs, s, _⟩) in p.constraints do
    let mut i := 0
    for x in (xs : List Int) do
      if i < n && x != 0 then
        -- the bounds of `s.scale x`
        let hasLo := if 0 < x then s.lowerBound.isSome else s.upperBound.isSome
        let hasUp := if 0 < x then s.upperBound.isSome else s.lowerBound.isSome
        if hasLo then
          lo := lo.modify i (· + 1)
          if x.natAbs != 1 then loEx := loEx.set! i false
        if hasUp then
          up := up.modify i (· + 1)
          if x.natAbs != 1 then upEx := upEx.set! i false
      i := i + 1
  -- choose the variable to eliminate
  let mut best : Option (Nat × Nat × Bool) := none
  for i in [:n] do
    if lo[i]! + up[i]! == 0 then continue
    let size := lo[i]! * up[i]!
    let exact := loEx[i]! || upEx[i]!
    match best with
    | none =>
      best := some (i, size, exact)
      if size = 0 then break
    | some (_, bSize, bExact) =>
      if size = 0 || !bExact && exact || (bExact == exact) && size < bSize then
        best := some (i, size, exact)
        if size = 0 then break
  let some (v, _, _) := best | return default
  let mut d : FourierMotzkinData := { var := v }
  for (_, f@⟨xs, s, _⟩) in p.constraints do
    let x := Coeffs.get xs v
    if x = 0 then
      d := { d with irrelevant := f :: d.irrelevant }
    else
      let s' := s.scale x
      if s'.lowerBound.isSome then
        d := { d with
          lowerBounds := (f, x) :: d.lowerBounds
          lowerExact := d.lowerExact && x.natAbs = 1 }
      if s'.upperBound.isSome then
        d := { d with
          upperBounds := (f, x) :: d.upperBounds
          upperExact := d.upperExact && x.natAbs = 1 }
  return d

/-- Remove, again and again, every variable that has bounds on one side only, with the
constraints that mention it. This is what Fourier-Motzkin elimination does to such variables,
one at a time, before any other; doing it in one pass avoids recounting the bounds after each.
Returns `none` when there is no such variable. -/
partial def dropOneSided (p : Problem) : Option Problem := Id.run do
  let n := p.numVars
  let mut lo : Array Bool := .replicate n false
  let mut up : Array Bool := .replicate n false
  for (_, ⟨xs, s, _⟩) in p.constraints do
    let mut i := 0
    for x in (xs : List Int) do
      if i < n && x != 0 then
        if (if 0 < x then s.lowerBound.isSome else s.upperBound.isSome) then lo := lo.set! i true
        if (if 0 < x then s.upperBound.isSome else s.lowerBound.isSome) then up := up.set! i true
      i := i + 1
  let mut bad : Array Bool := .replicate n false
  let mut any := false
  for i in [:n] do
    if lo[i]! != up[i]! then
      bad := bad.set! i true
      any := true
  if !any then return none
  let mut r : Problem := { assumptions := p.assumptions, eliminations := p.eliminations }
  for (_, f@⟨xs, _, _⟩) in p.constraints do
    let mut keep := true
    let mut i := 0
    for x in (xs : List Int) do
      if i < n && x != 0 && bad[i]! then keep := false
      i := i + 1
    if keep then r := r.insertConstraint f
  return some ((dropOneSided r).getD r)

/--
Run Fourier-Motzkin elimination on one variable.
-/
-- This is only in MetaM to enable tracing.
def fourierMotzkin (p : Problem) : MetaM Problem := do
  let ⟨_, irrelevant, lower, upper, _, _⟩ := p.fourierMotzkinFast
  let mut r : Problem := { assumptions := p.assumptions, eliminations := p.eliminations }
  for f in irrelevant do
    r := r.insertConstraint f
  for ⟨f, b⟩ in lower do
    for ⟨g, a⟩ in upper do
      r := r.addConstraint (Fact.combo a f (-b) g).tidy
  return r

mutual

/--
Run the `omega` algorithm (for now without dark and grey shadows!) on a problem.
-/
partial def runOmega (p : Problem) : OmegaM Problem := do
  trace[omega] "Running omega on:\n{p}"
  if p.possible then
    let p' ← p.solveEqualities
    elimination p'
  else
    return p

/-- As for `runOmega`, but assuming the first round of solving equalities has already happened. -/
partial def elimination (p : Problem) : OmegaM Problem :=
  if p.possible then
    if p.isEmpty then
      return p
    else do
      trace[omega] "Running Fourier-Motzkin elimination on:\n{p}"
      if let some p' := p.dropOneSided then
        return ← elimination p'
      runOmega (← p.fourierMotzkin)
  else
    return p

end

end Problem

end WordRAM.FastOmega


open Lean Meta Omega

namespace WordRAM.FastOmega

/-- Match on the two defeq expressions for successor: `n+1`, `n.succ`. -/
def succ? (e : Expr) : Option Expr :=
  match e.getAppFnArgs with
  | (``Nat.succ, #[n]) => some n
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) => do
     if b == toExpr (1 : Nat) then some a else none
  | _ => none

/--
A partially processed `omega` context.

We have:
* a `Problem` representing the integer linear constraints extracted so far, and their proofs
* the unprocessed `facts : List Expr` taken from the local context,
* the unprocessed `disjunctions : List Expr`,
  which will only be split one at a time if we can't otherwise find a contradiction.

We begin with `facts := ← getLocalHyps` and `problem := .trivial`,
and progressively process the facts.

As we process the facts, we may generate additional facts
(e.g. about coercions and integer divisions).
To avoid duplicates, we maintain a `HashSet` of previously processed facts.
-/
structure MetaProblem where
  /-- An integer linear arithmetic problem. -/
  problem : Problem := {}
  /-- Pending facts which have not been processed yet. -/
  facts : List Expr := []
  /--
  Pending disjunctions, which we will case split one at a time if we can't get a contradiction.
  -/
  disjunctions : List Expr := []
  /-- Facts which have already been processed; we keep these to avoid duplicates. -/
  processedFacts : Std.HashSet Expr := ∅

/-- The two sides of an equation of integers, from the type of its proof. -/
def eqSides (h : Expr) : MetaM (Expr × Expr) := do
  let t ← inferType h
  if let some (_, a, b) := t.eq? then return (a, b)
  let t ← whnfR t
  if let some (_, a, b) := t.eq? then return (a, b)
  throwError "omega: not an equation{indentExpr t}"

/-- Transitivity for equations of integers, built without unification. -/
def intTrans (h₁ h₂ : Expr) : MetaM Expr := do
  if h₁.isAppOf ``Eq.refl then return h₂
  if h₂.isAppOf ``Eq.refl then return h₁
  let (a, b) ← eqSides h₁
  let (_, c) ← eqSides h₂
  return mkApp6 (.const ``Eq.trans [1]) (.const ``Int []) a b c h₁ h₂

/-- Symmetry for equations of integers, built without unification. -/
def intSymm (h : Expr) : MetaM Expr := do
  if h.isAppOf ``Eq.refl then return h
  let (a, b) ← eqSides h
  return mkApp4 (.const ``Eq.symm [1]) (.const ``Int []) a b h

/-- Applies a congruence lemma `n {a b c d : Int} (h₁ : a = b) (h₂ : c = d)` without
unification. -/
def intCongr2 (n : Name) (h₁ h₂ : Expr) : MetaM Expr := do
  let (a, b) ← eqSides h₁
  let (c, d) ← eqSides h₂
  return mkApp6 (.const n []) a b c d h₁ h₂

/-- Construct the `rfl` proof that `lc.eval atoms = e`. -/
def mkEvalRflProof (e : Expr) (lc : LinearCombo) : OmegaM Expr := do
  mkEqReflWithExpectedType e (mkApp2 (so `SLin.eval) (slinE lc) (← atomsCoeffs))

/-- If `e : Expr` is the `n`-th atom, construct the proof that
`e = (coordinate n).eval atoms`. -/
def mkCoordinateEvalAtomsEqCore (e : Expr) (n : Nat) : OmegaM Expr := do
  -- `atoms[n]? = some e`, by finding the entry `n` of the list
  let atoms ← atomsCoeffs
  let some_e := mkApp2 (.const ``Option.some [0]) (.const ``Int []) e
  let h := mkApp2 (.const ``Eq.refl [1]) (mkApp (.const ``Option [0]) (.const ``Int [])) some_e
  return mkApp4 (so `SLin.coord_eval_get) atoms (toExpr n) e h

/-- Cached `mkCoordinateEvalAtomsEqCore`, built once for each atom and number of atoms. -/
def mkCoordinateEvalAtomsEq (e : Expr) (n : Nat) : OmegaM Expr := do
  let k := (← getThe State).atoms.size
  if let some r := (← getThe State).coordMemo[(e, k)]? then return r
  let r ← mkCoordinateEvalAtomsEqCore e n
  modifyThe State fun st => { st with coordMemo := st.coordMemo.insert (e, k) r }
  return r

/-- Construct the linear combination (and its associated proof and new facts) for an atom. -/
def mkAtomLinearCombo (e : Expr) : OmegaM (LinearCombo × OmegaM Expr × List Expr) := do
  let (n, facts) ← lookup e
  return ⟨LinearCombo.coordinate n, mkCoordinateEvalAtomsEq e n, facts.getD ∅⟩

mutual

/--
Wrapper for `asLinearComboImpl`,
using a cache for previously visited expressions.

Gives a small (10%) speedup in testing.
I tried using a pointer based cache,
but there was never enough subexpression sharing to make it effective.
-/
partial def asLinearCombo (e : Expr) : OmegaM (LinearCombo × OmegaM Expr × List Expr) := do
  let cache ← get
  match cache.get? e with
  | some (lc, prf) =>
    trace[omega] "Found in cache: {e}"
    return (lc, prf, ∅)
  | none =>
    let (lc, proof, r) ← asLinearComboImpl e
    let cache ← get
    -- the proof is built once for each number of atoms
    let p' : OmegaM' Expr := do
      let k := (← getThe State).atoms.size
      if let some r := (← getThe State).proofMemo[(e, k)]? then return r
      let r ← proof.run' cache
      modifyThe State fun st => { st with proofMemo := st.proofMemo.insert (e, k) r }
      return r
    modifyThe Cache fun cache => cache.insert e (lc, p')
    pure (lc, p', r)

/--
Translates an expression into a `LinearCombo`.
Also returns:
* a proof that this linear combo evaluated at the atoms is equal to the original expression
* a list of new facts which should be recorded:
  * for each new atom `a` of the form `((x : Nat) : Int)`, the fact that `0 ≤ a`
  * for each new atom `a` of the form `x / k`, for `k` a positive numeral, the facts that
    `k * a ≤ x < (k + 1) * a`
  * for each new atom of the form `((a - b : Nat) : Int)`, the fact:
    `b ≤ a ∧ ((a - b : Nat) : Int) = a - b ∨ a < b ∧ ((a - b : Nat) : Int) = 0`

We also transform the expression as we descend into it:
* pushing coercions: `↑(x + y)`, `↑(x * y)`, `↑(x / k)`, `↑(x % k)`, `↑k`
* unfolding `emod`: `x % k` → `x - x / k`
-/
partial def asLinearComboImpl (e : Expr) : OmegaM (LinearCombo × OmegaM Expr × List Expr) := do
  trace[omega] "processing {e}"
  match groundInt? e with
  | some i =>
    let lc := {const := i}
    return ⟨lc, mkEvalRflProof e lc, ∅⟩
  | none =>
    if e.isFVar then
      if let some v ← e.fvarId!.getValue? then
        rewrite e (← mkEqReflWithExpectedType e v)
      else
        mkAtomLinearCombo e
    else match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, e₁, e₂]) => do
    let (l₁, prf₁, facts₁) ← asLinearCombo e₁
    let (l₂, prf₂, facts₂) ← asLinearCombo e₂
    let prf : OmegaM Expr := do
      let q₁ ← prf₁
      let q₂ ← prf₂
      let v ← atomsCoeffs
      let c ← intCongr2 ``Int.add_congr q₁ q₂
      intTrans c (mkApp3 (so `SLin.add_eval) (slinE l₁) (slinE l₂) v)
    pure (l₁ + l₂, prf, facts₁ ++ facts₂)
  | (``HSub.hSub, #[_, _, _, _, e₁, e₂]) => do
    let (l₁, prf₁, facts₁) ← asLinearCombo e₁
    let (l₂, prf₂, facts₂) ← asLinearCombo e₂
    let prf : OmegaM Expr := do
      intTrans (← intCongr2 ``Int.sub_congr (← prf₁) (← prf₂))
        (mkApp3 (so `SLin.sub_eval) (slinE l₁) (slinE l₂) (← atomsCoeffs))
    pure (l₁ - l₂, prf, facts₁ ++ facts₂)
  | (``Neg.neg, #[_, _, e']) => do
    let (l, prf, facts) ← asLinearCombo e'
    let prf' : OmegaM Expr := do
      let q ← prf
      let (a, b) ← eqSides q
      intTrans (mkApp3 (.const ``Int.neg_congr []) a b q)
        (mkApp2 (so `SLin.neg_eval) (slinE l) (← atomsCoeffs))
    pure (-l, prf', facts)
  | (``HMul.hMul, #[_, _, _, _, x, y]) =>
    -- If we decide not to expand out the multiplication,
    -- we have to revert the `OmegaM` state so that any new facts about the factors
    -- can still be reported when they are visited elsewhere.
    let r? ← commitWhen do
      let (xl, xprf, xfacts) ← asLinearCombo x
      let (yl, yprf, yfacts) ← asLinearCombo y
      if xl.coeffs.isZero ∨ yl.coeffs.isZero then
        let prf : OmegaM Expr := do
          let v ← atomsCoeffs
          let lem := if xl.coeffs.isZero then
              mkApp3 (so `SLin.mul_const_left_eval) (toExpr xl.const) (slinE yl) v
            else mkApp3 (so `SLin.mul_const_right_eval) (slinE xl) (toExpr yl.const) v
          intTrans (← intCongr2 ``Int.mul_congr (← xprf) (← yprf)) lem
        pure (some (LinearCombo.mul xl yl, prf, xfacts ++ yfacts), true)
      else
        pure (none, false)
    match r? with
    | some r => pure r
    | none => mkAtomLinearCombo e
  | (``HMod.hMod, #[_, _, _, _, n, k]) =>
    match groundNat? k with
    | some k' => do
      let k' := toExpr (k' : Int)
      rewrite (← mkAppM ``HMod.hMod #[n, k']) (mkApp2 (.const ``Int.emod_def []) n k')
    | none => mkAtomLinearCombo e
  | (``HDiv.hDiv, #[_, _, _, _, x, z]) =>
    match groundInt? z with
    | some 0 => rewrite e (mkApp (.const ``Int.ediv_zero []) x)
    | some i => do
      let e' ← mkAppM ``HDiv.hDiv #[x, toExpr i]
      if i < 0 then
        rewrite e' (mkApp2 (.const ``Int.ediv_neg []) x (toExpr (-i)))
      else
        mkAtomLinearCombo e'
    | _ => mkAtomLinearCombo e
  | (``Min.min, #[_, _, a, b]) =>
    if (← cfg).splitMinMax then
      rewrite e (mkApp2 (.const ``Int.min_def []) a b)
    else
      mkAtomLinearCombo e
  | (``Max.max, #[_, _, a, b]) =>
    if (← cfg).splitMinMax then
      rewrite e (mkApp2 (.const ``Int.max_def []) a b)
    else
      mkAtomLinearCombo e
  | (``HPow.hPow, #[_, _, _, _, b, k]) =>
    match succ? k with /- match for `e+1` and `e.succ` -/
    | none => mkAtomLinearCombo e
    | some k' =>
        match groundInt? b with
        | some _ => rewrite e (mkApp2 (.const ``Int.pow_succ []) b k')
        | none => mkAtomLinearCombo e
  | (``Nat.cast, #[α, i, n]) =>
      match_expr α with
      | Int => handleNatCast e i n
      | _ => mkAtomLinearCombo e
  | (``Prod.fst, #[α, β, p]) => match p with
    | .app (.app (.app (.app (.const ``Prod.mk [u, v]) _) _) x) y =>
      rewrite e (mkApp4 (.const ``Prod.fst_mk [u, v]) α x β y)
    | _ => mkAtomLinearCombo e
  | (``Prod.snd, #[α, β, p]) => match p with
    | .app (.app (.app (.app (.const ``Prod.mk [u, v]) _) _) x) y =>
      rewrite e (mkApp4 (.const ``Prod.snd_mk [u, v]) α x β y)
    | _ => mkAtomLinearCombo e
  | (``Int.negSucc, #[n]) => rewrite e (mkApp (.const ``Int.negSucc_eq []) n)
  | _ => mkAtomLinearCombo e
where
  /--
  Apply a rewrite rule to an expression, and interpret the result as a `LinearCombo`.
  (We're not rewriting any subexpressions here, just the top level, for efficiency.)
  -/
  rewrite (lhs rw : Expr) : OmegaM (LinearCombo × OmegaM Expr × List Expr) := do
    trace[omega] "rewriting {lhs} via {rw} : {← inferType rw}"
    match (← inferType rw).eq? with
    | some (_, _lhs', rhs) =>
      let (lc, prf, facts) ← asLinearCombo rhs
      let prf' : OmegaM Expr := do
        let q ← prf
        intTrans rw q
      pure (lc, prf', facts)
    | none => panic! "Invalid rewrite rule in `asLinearCombo`"
  handleNatCast (e i n : Expr) : OmegaM (LinearCombo × OmegaM Expr × List Expr) := do
    match n with
    | .fvar h =>
      if let some v ← h.getValue? then
        rewrite e (← mkEqReflWithExpectedType e
          (mkApp3 (.const ``Nat.cast [0]) (.const ``Int []) i v))
      else
        mkAtomLinearCombo e
    | _ => match n.getAppFnArgs with
    | (``Nat.succ, #[n]) => rewrite e (.app (.const ``Int.natCast_succ []) n)
    | (``HAdd.hAdd, #[_, _, _, _, a, b]) => rewrite e (mkApp2 (.const ``Int.natCast_add []) a b)
    | (``HMul.hMul, #[_, _, _, _, a, b]) =>
      let (lc, prf, r) ← rewrite e (mkApp2 (.const ``Int.natCast_mul []) a b)
      -- Add the fact that the multiplication is non-negative.
      pure (lc, prf, r.insert (mkApp2 (.const ``Int.ofNat_mul_nonneg []) a b))
    | (``HDiv.hDiv, #[_, _, _, _, a, b]) => rewrite e (mkApp2 (.const ``Int.natCast_ediv []) a b)
    | (``OfNat.ofNat, #[_, n, _]) => rewrite e (.app (.const ``Int.natCast_ofNat []) n)
    | (``HMod.hMod, #[_, _, _, _, a, b]) => rewrite e (mkApp2 (.const ``Int.natCast_emod []) a b)
    | (``HSub.hSub, #[_, _, _, _, mkApp6 (.const ``HSub.hSub _) _ _ _ _ a b, c]) =>
      rewrite e (mkApp3 (.const ``Int.ofNat_sub_sub []) a b c)
    | (``HPow.hPow, #[_, _, _, _, a, b]) =>
      match groundNat? a with
      | some _ => rewrite e (mkApp2 (.const ``Int.ofNat_pow []) a b)
      | none => mkAtomLinearCombo e
    | (``Prod.fst, #[_, β, p]) => match p with
      | .app (.app (.app (.app (.const ``Prod.mk [0, v]) _) _) x) y =>
        rewrite e (mkApp3 (.const ``Int.ofNat_fst_mk [v]) β x y)
      | _ => mkAtomLinearCombo e
    | (``Prod.snd, #[α, _, p]) => match p with
      | .app (.app (.app (.app (.const ``Prod.mk [u, 0]) _) _) x) y =>
        rewrite e (mkApp3 (.const ``Int.ofNat_snd_mk [u]) α x y)
      | _ => mkAtomLinearCombo e
    | (``Min.min, #[_, _, a, b]) => rewrite e (mkApp2 (.const ``Int.ofNat_min []) a b)
    | (``Max.max, #[_, _, a, b]) => rewrite e (mkApp2 (.const ``Int.ofNat_max []) a b)
    | (``Int.toNat, #[n]) => rewrite e (mkApp (.const ``Int.toNat_eq_max []) n)
    | (``HShiftLeft.hShiftLeft, #[_, _, _, _, a, b]) =>
      rewrite e (mkApp2 (.const ``Int.ofNat_shiftLeft_eq []) a b)
    | (``HShiftRight.hShiftRight, #[_, _, _, _, a, b]) =>
      rewrite e (mkApp2 (.const ``Int.ofNat_shiftRight_eq_div_pow []) a b)
    | (``Int.natAbs, #[n]) =>
      if (← cfg).splitNatAbs then
        rewrite e (mkApp (.const ``Int.ofNat_natAbs []) n)
      else
        mkAtomLinearCombo e
    | (``Fin.val, #[n, x]) =>
      handleFinVal e i n x
    | _ => mkAtomLinearCombo e
  handleFinVal (e i n x : Expr) : OmegaM (LinearCombo × OmegaM Expr × List Expr) := do
    match x with
    | .fvar h =>
      if let some v ← h.getValue? then
        rewrite e (← mkEqReflWithExpectedType e
          (mkApp3 (.const ``Nat.cast [0]) (.const ``Int []) i (mkApp2 (.const ``Fin.val []) n v)))
      else
        mkAtomLinearCombo e
    | _ => match x.getAppFnArgs, n.nat? with
      | (``HAdd.hAdd, #[_, _, _, _, a, b]), _ =>
        rewrite e (mkApp3 (.const ``Fin.ofNat_val_add []) n a b)
      | (``HMul.hMul, #[_, _, _, _, a, b]), _ =>
        rewrite e (mkApp3 (.const ``Fin.ofNat_val_mul []) n a b)
      | (``HSub.hSub, #[_, _, _, _, a, b]), some _ =>
        -- Only do this rewrite if `n` is a numeral.
        rewrite e (mkApp3 (.const ``Fin.ofNat_val_sub []) n a b)
      | (``OfNat.ofNat, #[_, y, _]), some m =>
        -- Only do this rewrite if `n` is a nonzero numeral.
        if m = 0 then
          mkAtomLinearCombo e
        else
          match y with
          | .lit (.natVal y) =>
            rewrite e (mkApp4 (.const ``Fin.ofNat_val_natCast [])
              (toExpr (m - 1)) (toExpr y) (.lit (.natVal (y % m))) (← mkEqRefl (toExpr (y % m))))
          | _ =>
            -- This shouldn't happen, we obtained `y` from `OfNat.ofNat`
            mkAtomLinearCombo e
      | _, _ => mkAtomLinearCombo e

end
namespace MetaProblem

/-- The trivial `MetaProblem`, with no facts to process and a trivial `Problem`. -/
def trivial : MetaProblem where
  problem := {}

instance : Inhabited MetaProblem := ⟨trivial⟩

/--
Add an integer equality to the `Problem`.

We solve equalities as they are discovered, as this often results in an earlier contradiction.
-/
def addIntEquality (p : MetaProblem) (h x : Expr) : OmegaM MetaProblem := do
  let (lc, prf, facts) ← asLinearCombo x
  let newFacts : List Expr := facts.filter (p.processedFacts.contains · = false)
  trace[omega] "Adding proof of {lc} = 0"
  pure <|
  { p with
    facts := newFacts ++ p.facts
    problem := ← (p.problem.addEquality lc.const lc.coeffs
      (some do
        let q ← prf
        intTrans (← intSymm q) h)).solveEqualities }

/--
Add an integer inequality to the `Problem`.

We solve equalities as they are discovered, as this often results in an earlier contradiction.
-/
def addIntInequality (p : MetaProblem) (h y : Expr) : OmegaM MetaProblem := do
  let (lc, prf, facts) ← asLinearCombo y
  let newFacts : List Expr := facts.filter (p.processedFacts.contains · = false)
  trace[omega] "Adding proof of {lc} ≥ 0"
  pure <|
  { p with
    facts := newFacts ++ p.facts
    problem := ← (p.problem.addInequality lc.const lc.coeffs
      (some do
        let q ← prf
        let t ← whnfR (← inferType h)
        if t.isAppOfArity ``LE.le 4 then
          let (_, c) ← eqSides q
          return mkApp7 (.const ``le_of_le_of_eq [0]) (.const ``Int []) (t.getArg! 2) (t.getArg! 3) c
            (t.getArg! 1) h q
        mkAppM ``le_of_le_of_eq #[h, q])).solveEqualities }

/-- Given a fact `h` with type `¬ P`, return a more useful fact obtained by pushing the negation. -/
def pushNot (h P : Expr) : MetaM (Option Expr) := do
  let P ← whnfR P
  trace[omega] "pushing negation: {P}"
  match P with
  | .forallE _ t b _ =>
    if (← isProp t) && (← isProp b) then
     return some (mkApp4 (.const ``Decidable.and_not_of_not_imp []) t b
      (.app (.const ``Classical.propDecidable []) t) h)
    else
      return none
  | .app _ _ =>
    match_expr P with
    | LT.lt α _ x y => match_expr α with
      | Nat => return some (mkApp3 (.const ``Nat.le_of_not_lt []) x y h)
      | Int => return some (mkApp3 (.const ``Int.le_of_not_lt []) x y h)
      | Fin n => return some (mkApp4 (.const ``Fin.le_of_not_lt []) n x y h)
      | _ => return none
    | LE.le α _ x y => match_expr α with
      | Nat => return some (mkApp3 (.const ``Nat.lt_of_not_le []) x y h)
      | Int => return some (mkApp3 (.const ``Int.lt_of_not_le []) x y h)
      | Fin n => return some (mkApp4 (.const ``Fin.lt_of_not_le []) n x y h)
      | _ => return none
    | Eq α x y => match_expr α with
      | Nat => return some (mkApp3 (.const ``Nat.lt_or_gt_of_ne []) x y h)
      | Int => return some (mkApp3 (.const ``Int.lt_or_gt_of_ne []) x y h)
      | Fin n => return some (mkApp4 (.const ``Fin.lt_or_gt_of_ne []) n x y h)
      | _ => return none
    | Dvd.dvd α _ k x => match_expr α with
      | Nat => return some (mkApp3 (.const ``Nat.emod_pos_of_not_dvd []) k x h)
      | Int =>
        -- This introduces a disjunction that could be avoided by checking `k ≠ 0`.
        return some (mkApp3 (.const ``Int.emod_pos_of_not_dvd []) k x h)
      | _ => return none
    | Prod.Lex _ _ _ _ _ _ => return some (← mkAppM ``Prod.of_not_lex #[h])
    | Not P =>
      return some (mkApp3 (.const ``Decidable.of_not_not []) P
        (.app (.const ``Classical.propDecidable []) P) h)
    | And P Q =>
      return some (mkApp5 (.const ``Decidable.or_not_not_of_not_and []) P Q
        (.app (.const ``Classical.propDecidable []) P)
        (.app (.const ``Classical.propDecidable []) Q) h)
    | Or P Q =>
      return some (mkApp3 (.const ``and_not_not_of_not_or []) P Q h)
    | Iff P Q =>
      return some (mkApp5 (.const ``Decidable.and_not_or_not_and_of_not_iff []) P Q
        (.app (.const ``Classical.propDecidable []) P)
        (.app (.const ``Classical.propDecidable []) Q) h)
    | _ => return none
  | _ => return none

/--
Parse an `Expr` and extract facts, also returning the number of new facts found.
-/
partial def addFact (p : MetaProblem) (h : Expr) : OmegaM (MetaProblem × Nat) := do
  if ! p.problem.possible then
    return (p, 0)
  else
    let t ← instantiateMVars (← whnfR (← inferType h))
    trace[omega] "adding fact: {t}"
    match t with
    | .forallE _ x y _ =>
      if ← pure t.isArrow <&&> isProp x <&&> isProp y then
        p.addFact (mkApp4 (.const ``Decidable.not_or_of_imp []) x y
          (.app (.const ``Classical.propDecidable []) x) h)
      else
        trace[omega] "rejecting forall: it's not an arrow, or not propositional"
        return (p, 0)
    | .app _ _ =>
      match_expr t with
      | Eq α x y =>
        match_expr α with
        | Int =>
          match y.int? with
          | some 0 => pure (← p.addIntEquality h x, 1)
          | _ => p.addFact (mkApp3 (.const ``Int.sub_eq_zero_of_eq []) x y h)
        | Nat => p.addFact (mkApp3 (.const ``Int.ofNat_congr []) x y h)
        | Fin n => p.addFact (mkApp4 (.const ``Fin.val_congr []) n x y h)
        | _ => pure (p, 0)
      | LE.le α _ x y =>
        match_expr α with
        | Int =>
          match x.int? with
          | some 0 => pure (← p.addIntInequality h y, 1)
          | _ => p.addFact (mkApp3 (.const ``Int.sub_nonneg_of_le []) y x h)
        | Nat => p.addFact (mkApp3 (.const ``Int.ofNat_le_of_le []) x y h)
        | Fin n => p.addFact (mkApp4 (.const ``Fin.val_le_of_le []) n x y h)
        | _ => pure (p, 0)
      | LT.lt α _ x y =>
        match_expr α with
        | Int => p.addFact (mkApp3 (.const ``Int.add_one_le_of_lt []) x y h)
        | Nat => p.addFact (mkApp3 (.const ``Int.ofNat_lt_of_lt []) x y h)
        | Fin n => p.addFact (mkApp4 (.const ``Fin.val_add_one_le_of_lt []) n x y h)
        | _ => pure (p, 0)
      | GT.gt α _ x y =>
        match_expr α with
        | Int => p.addFact (mkApp3 (.const ``Int.lt_of_gt []) x y h)
        | Nat => p.addFact (mkApp3 (.const ``Nat.lt_of_gt []) x y h)
        | Fin n => p.addFact (mkApp4 (.const ``Fin.val_add_one_le_of_gt []) n x y h)
        | _ => pure (p, 0)
      | GE.ge α _ x y =>
        match_expr α with
        | Int => p.addFact (mkApp3 (.const ``Int.le_of_ge []) x y h)
        | Nat => p.addFact (mkApp3 (.const ``Nat.le_of_ge []) x y h)
        | Fin n => p.addFact (mkApp4 (.const ``Fin.val_le_of_ge []) n x y h)
        | _ => pure (p, 0)
      | Ne α x y =>
        match_expr α with
        | Int => p.addFact (mkApp3 (.const ``Int.lt_or_gt_of_ne []) x y h)
        | Nat => p.addFact (mkApp3 (.const ``Nat.lt_or_gt_of_ne []) x y h)
        | _ => pure (p, 0)
      | Dvd.dvd α _ k x =>
        match_expr α with
        | Int => p.addFact (mkApp3 (.const ``Int.emod_eq_zero_of_dvd []) k x h)
        | Nat => p.addFact (mkApp3 (.const ``Nat.mod_eq_zero_of_dvd []) k x h)
        | _ => pure (p, 0)
      | Not P => match ← pushNot h P with
        | none => return (p, 0)
        | some h' => p.addFact h'
      | Prod.Lex _ _ _ _ _ _ => p.addFact (← mkAppM ``Prod.of_lex #[h])
      | And t₁ t₂ => do
          let (p₁, n₁) ← p.addFact (mkApp3 (.const ``And.left []) t₁ t₂ h)
          let (p₂, n₂) ← p₁.addFact (mkApp3 (.const ``And.right []) t₁ t₂ h)
          return (p₂, n₁ + n₂)
      | Exists α P =>
        p.addFact (mkApp3 (.const ``Exists.choose_spec [← getLevel α]) α P h)
      | Subtype α P =>
        p.addFact (mkApp3 (.const ``Subtype.property [← getLevel α]) α P h)
      | Iff P₁ P₂ =>
        p.addFact (mkApp4 (.const ``Decidable.and_or_not_and_not_of_iff [])
          P₁ P₂ (.app (.const ``Classical.propDecidable []) P₂) h)
      | Or _ _ =>
        if (← cfg).splitDisjunctions then
          return ({ p with disjunctions := p.disjunctions.insert h }, 1)
        else
          return (p, 0)
      | _ => pure (p, 0)
    | _ => pure (p, 0)

/--
Process all the facts in a `MetaProblem`, returning the new problem, and the number of new facts.

This is partial because new facts may be generated along the way.
-/
partial def processFacts (p : MetaProblem) : OmegaM (MetaProblem × Nat) := do
  match p.facts with
  | [] => pure (p, 0)
  | h :: t =>
    if p.processedFacts.contains h then
      processFacts { p with facts := t }
    else
      let (p₁, n₁) ← MetaProblem.addFact { p with
        facts := t
        processedFacts := p.processedFacts.insert h } h
      let (p₂, n₂) ← p₁.processFacts
      return (p₂, n₁ + n₂)

end MetaProblem

/--
Helpful error message when omega cannot find a solution
-/
def formatErrorMessage (p : Problem) : OmegaM MessageData := do
  if p.possible then
    if p.isEmpty then
      return m!"No usable constraints found. You may need to unfold definitions so `omega` can see \
      linear arithmetic facts about `Nat` and `Int`, which may also involve multiplication, \
      division, and modular remainder by constants."
    else
      let as ← atoms
      return .ofLazyM (es := as) do
        let mask ← mentioned as p.constraints
        let names ← varNames mask
        return m!"a possible counterexample may satisfy the constraints\n" ++
          m!"{prettyConstraints names p.constraints}\nwhere\n{prettyAtoms names as mask}"
  else
    -- formatErrorMessage should not be used in this case
    return "it is trivially solvable"
where
  varNameOf (i : Nat) : String :=
    let c : Char := .ofNat ('a'.toNat + (i % 26))
    let suffix := if i < 26 then "" else s!"_{i / 26}"
    s!"{c}{suffix}"

  inScope (s : String) : MetaM Bool := do
    let n := .mkSimple s
    if (← resolveGlobalName n).isEmpty then
      if ((← getLCtx).findFromUserName? n).isNone then
        return false
    return true

  -- Assign ascending names a, b, c, …, z, a1 … to all atoms mentioned according to the mask
  -- but avoid names in the local or global scope
  varNames (mask : Array Bool) : MetaM (Array String) := do
    let mut names := #[]
    let mut next := 0
    for h : i in *...mask.size do
      if mask[i] then
        while ← inScope (varNameOf next) do next := next + 1
        names := names.push (varNameOf next)
        next := next + 1
      else
        names := names.push "(masked)"
    return names

  -- We sort the constraints; otherwise the order is dependent on details of the hashing
  -- and this can cause test suite output churn
  prettyConstraints (names : Array String) (constraints : Std.HashMap Coeffs Fact) : String :=
    constraints.toList
      |>.toArray
      |>.qsort (·.1 < ·.1)
      |>.map (fun ⟨coeffs, ⟨_, cst, _⟩⟩ => "  " ++ prettyConstraint (prettyCoeffs names coeffs) cst)
      |>.toList
      |> "\n".intercalate

  prettyConstraint (e : String) : Constraint → String
    | ⟨none, none⟩ => s!"{e} is unconstrained" -- should not happen in error messages
    | ⟨none, some y⟩ => s!"{e} ≤ {y}"
    | ⟨some x, none⟩ => s!"{e} ≥ {x}"
    | ⟨some x, some y⟩ =>
      if y < x then "∅" else -- should not happen in error messages
      s!"{x} ≤ {e} ≤ {y}"

  prettyCoeffs (names : Array String) (coeffs : Coeffs) : String :=
    coeffs.toList.zipIdx
      |>.filter (fun (c,_) => c ≠ 0)
      |>.mapIdx (fun j (c,i) =>
        (if j > 0 then if c > 0 then " + " else " - " else if c > 0 then "" else "- ") ++
        (if Int.natAbs c = 1 then names[i]! else s!"{c.natAbs}*{names[i]!}"))
      |> String.join

  mentioned (atoms : Array Expr) (constraints : Std.HashMap Coeffs Fact) : MetaM (Array Bool) := do
    let initMask := .replicate atoms.size false
    return constraints.fold (init := initMask) fun mask coeffs _ =>
      coeffs.zipIdx.foldl (init := mask) fun mask (c, i) =>
        if c = 0 then mask else mask.set! i true

  prettyAtoms (names : Array String) (atoms : Array Expr) (mask : Array Bool) : MessageData :=
    (Array.zip names atoms).toList.zipIdx
      |>.filter (fun (_, i) => mask.getD i false)
      |>.map (fun ((n, a),_) => m!" {n} := {a}")
      |> m!"\n".joinSep

mutual

/--
Split a disjunction in a `MetaProblem`, and if we find a new usable fact
call `omegaImpl` in both branches.
-/
partial def splitDisjunction (m : MetaProblem) : OmegaM Expr := do
  match m.disjunctions with
    | [] => throwError "omega could not prove the goal:\n{← formatErrorMessage m.problem}"
    | h :: t => do
      let hType ← whnfD (← inferType h)
      trace[omega] "Case splitting on {hType}"
      let_expr Or hType₁ hType₂ := hType | throwError "Unexpected disjunction {hType}"
      let p?₁ ← withoutModifyingState do withLocalDeclD `h₁ hType₁ fun h₁ => do
        withTraceNode `omega (msg := fun _ => do pure m!"Assuming fact:{indentExpr hType₁}") do
        let m₁ := { m with facts := [h₁], disjunctions := t }
        let (m₁, n) ← m₁.processFacts
        if 0 < n then
          let p₁ ← omegaImpl m₁
          let p₁ ← mkLambdaFVars #[h₁] p₁
          return some p₁
        else
          return none
      if let some p₁ := p?₁ then
        -- a proof that does not use the first case proves `False` by itself
        if let .lam _ _ b _ := p₁ then
          if !b.hasLooseBVars then
            return b
        withLocalDeclD `h₂ hType₂ fun h₂ => do
          withTraceNode `omega (msg := fun _ => do pure m!"Assuming fact:{indentExpr hType₂}") do
          let m₂ := { m with facts := [h₂], disjunctions := t }
          let p₂ ← omegaImpl m₂
          let p₂ ← mkLambdaFVars #[h₂] p₂
          return mkApp6 (mkConst ``Or.elim) hType₁ hType₂ (mkConst ``False) h p₁ p₂
      else
        trace[omega] "No new facts found."
        splitDisjunction { m with disjunctions := t }

/-- Implementation of the `omega` algorithm, and handling disjunctions. -/
partial def omegaImpl (m : MetaProblem) : OmegaM Expr := do
  let (m, _) ← m.processFacts
  guard m.facts.isEmpty
  let p := m.problem
  trace[omega] "Extracted linear arithmetic problem:\nAtoms: {← atomsList}\n{p}"
  let p' ← if p.possible then p.elimination else pure p
  trace[omega] "After elimination:\nAtoms: {← atomsList}\n{p'}"
  match h₁ : p'.possible, h₂ : p'.proveFalse?, p'.proveFalse?_spec with
  | true, _, _ =>
    splitDisjunction m
  | false, .some prf, _ =>
    trace[omega] "Justification:\n{p'.explanation?.get}"
    let prf ← instantiateMVars (← prf)
    trace[omega] "omega found a contradiction, proving {← inferType prf}"
    return prf
  | false, none, h₃ => by simp [h₁, h₂] at h₃

end

/--
Given a collection of facts, try prove `False` using the omega algorithm,
and close the goal using that.
-/
def omega (facts : List Expr) (g : MVarId) (cfg : OmegaConfig := {}) : MetaM Unit :=
  g.withContext do
    let prf ← OmegaM.run (omegaImpl { facts }) cfg
    g.assign prf

end WordRAM.FastOmega
