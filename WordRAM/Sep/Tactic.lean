module

public import WordRAM.Sep.TacticApply
public import WordRAM.Sep.FastSet
public import WordRAM.Sep.FastLinarith
public meta import WordRAM.Sep.TacticApply

/-!
# Proving procedures with the symbolic executor

This file has the tactics that turn `Meets w p f S` into a few goals about values: `sep_enter`
(entry), `sep_for` (counter loops) and `sep_while` (`while` loops), with `sep_step` and
`sep_run` (`WordRAM/Sep/TacticRun.lean`), `sep_apply` (`WordRAM/Sep/TacticApply.lean`) and
`sep_entail` (`WordRAM/Sep/Entail.lean`). The tactics only build terms from theorems of the
logic, which Lean's kernel checks: the rules of `WordRAM/Sep/Exec.lean`,
`WordRAM/Sep/ExecLoop.lean`, `WordRAM/Sep/ExecLoopAny.lean` and `WordRAM/Sep/EntailRules.lean`,
and a few lemmas next to the tactics. A complete example, from the program text to a statement
about `RunsTo`, is in `WordRAM/Sep/GuideExamples.lean`.

## How to prove a procedure

1. **Write the procedure** with `wram_def` (`WordRAM/Syntax.lean`). The names of its registers
   are then known, and the goals show them. `sep_enter` unfolds the body and the
   specification. In the file that defines them this always works. In another file it works
   only when they are exposed, so a file whose procedures are proved or called in other files
   puts its definitions in an `@[expose] public section`.
2. **Write the specification**, a `Spec α`. The value `x : α` names what the proof talks
   about (such as a list). The pre is `⨆ a …, ⌜args = [a, …] ∧ φ⌝ * H₁ * ⋯ * $ c`: the
   arguments, the facts, the owned parts of memory (`a ↦ v`, `Assn.list a xs`,
   `Assn.tank h n`, or your own assertions), and the credits `c` that pay for the steps. The
   post is `⨆ a …, ⌜args = [a, …] ∧ v = …⌝ * H₁' * ⋯`. Credits that are left over, and owned
   parts that the post does not name, are thrown away. An owned part can be thrown away only if
   its assertion has an `Affine` instance (it holds no debt). The layouts of the library have
   one. For an assertion of your own without one, the end of the body stays as a goal
   `$ c * A ≤ gc`. Its word facts (point 8) come from an `AtomWords` instance
   (`WordRAM/Sep/Exec.lean`).
3. **Enter the body** with `sep_enter pat`. It needs `hp : p.procs[f]? = some body` in the
   context. The pattern names the value `x` (such as `⟨xs, ys⟩`); the values of `⨆` in the
   pre get their own names, and the facts of the pre become hypotheses, named `h`, `h_1`, … in
   order. Name them yourself with `sep_enter pat with n₁ n₂ …` (`_` keeps the free name): a
   new fact in the specification then breaks the `with` line only, not every proof that used
   `h_3`. The goal is now
   `⟬a := a, n := xs.length, i := 0 | c | [H₁, …]⟭ body ⟬Q⟭`: the registers by name, the
   credits left, the owned atoms, the statement, and the post. For a recursive procedure, first
   `refine meets_of_below μ hp fun N hN => ?_` (`WordRAM/Sep/Spec.lean`): `hN` is the
   specification for the calls of measure below `N`, and the goal is a `Meets` goal again.
4. **Run the statements** with `sep_run`. Each assignment gives the new value a name, the name
   of the register, with an equation `hr : r = …`. A small value is put in place instead, with
   no equation: a variable, a closed term, or one operation on these (such as `x + 1` or
   `1 <<< b`). If the name is taken, the new value gets a suffix (`r_1`, `hr_1`). One case
   differs from this. When the old local `r` has an equation named `hr` and nothing else uses
   the old `r`, the tactic takes it for an earlier value of the register that is no longer
   needed: it removes both, and the new value takes the names `r` and `hr`. While the old `r`
   is still used, in the goal or in another hypothesis, it keeps its name and its equation.
   So no fact about a value in use is lost. A local `r` of yours with an equation `hr : r = …`
   is removed only when nothing else mentions it. A load
   or store finds its cell among the atoms (`@[sep_cell]` lemmas: `a ↦ v`, a cell of
   `Assn.list`, a cell of `Assn.free`). The address is matched up to `omega`. The index in a
   list is the address without the base, also through a subtraction (`a + i - q - 1` in
   `Assn.list a xs` is the cell `xs[i - q - 1]` when `q + 1 ≤ i` follows from the context).
   During the step, the facts that the cell's address and value are words are in the context
   (`hcell`, `hval`), for the side conditions. They cannot be named in your proof: in a goal
   that stays open they show as `hcell✝` and `hval✝`. `sep_words` (point 8) puts the word
   facts of the registers and the atoms in the context for good.
   If no atom has the cell, the error names the side conditions (such as `k < xs.length`)
   that an atom of the right form needed. An `if` splits the goal, with the test as `hcond`.
   A branch whose test contradicts the context (by `omega`) is closed. A call `r := f(…)` uses
   a hypothesis `Meets w p f S'` in the context: the pre of `S'` is matched against the atoms,
   the rest is the frame, and the post of `S'` comes back as atoms (also when the call is the
   last statement of a body). The value that `S'` names is found from the arguments and the
   atoms. A part of it that only the facts of the pre mention (such as the base `b` of
   `Limbs b xs`) is found from your hypotheses, when they all agree on it. Else give the value
   by hand: `sep_step from (b, _, _)`, with `_` for the parts that the tactic finds. The
   equation of the result is substituted, and the equations of the post that name only locals
   of the post substitute them. The equations that relate your own values stay as hypotheses.
   `sep_run` stops at loops, and `sep_step` does one step.
   `sep_step with n₁ n₂ …` names the new facts of the step, in the order of the context.
5. **Loops.** An invariant is a function from an index to an `SInv`, the record of the state
   at the top of the loop: the registers `regs`, a fact `fact`, the credits `credits`, and the
   owned atoms `own`.
   * `sep_for J` for `for i in lo .. hi { … }`, with `J : ℕ → SInv`. The value of the counter
     register in `(J i).regs` must be `i`. The tactic pays the cost of the loop's control from
     the credits at the entry: `hi.size + 8` credits per turn and `hi.size + lo.size + 6` once
     (`+ 5` when the loop is the last statement), where `e.size` is the number of nodes of the
     expression `e` (so `9` per turn and `8` once for `for i in 0 .. n`). The credits at the
     entry must cover `(hi - lo) * (hi.size + 8) + (hi.size + lo.size + 6)` plus the credits of
     `J lo`. When this goal stays open, the tactic says the cost that it charged. The credits of
     `J i` pay for the bodies of the turns `i` to `hi - 1` and for what comes after the loop.
     Two goals stay: the body, from `J i` to `J (i + 1)`, with `hlo : lo ≤ i`, `hhi : i < hi`
     and `hinv`, and the code after the loop, from `J hi`. When the loop is the last statement
     of the body, there is no code after it: the tactic gives the end, from `J hi`, to
     `sep_entail`, and only what that leaves stays.
   * `sep_for J with pat`, with `J : ℕ → β → SInv`, when the body sets a register before it
     reads it (a temporary, such as `s` in `s := mem[a + i]; mem[b + i] := s`). Its value at
     the top of turn `i` is the second index of `J`, which the pattern names. It is chosen anew
     at each turn, and found by matching at the entry. Write the binder type:
     `sep_for (fun i (t : ℕ) => ⟨[…, i, t], …⟩) with t`, or `(t : ℕ × ℕ)` with `⟨t₁, t₂⟩`.
   * `sep_while I μ from a₀ with pat` for `while e { … }`, with `I : α → SInv` and a measure
     `μ : α → ℕ` that each turn makes smaller. The index at the entry is `a₀`. Without
     `from`, it is found by matching the state at the entry against `I`. The pattern names the
     parts of the index (without it, the index gets a free name such as `a` or `a_1`). Two
     goals stay: the body, from `I a` to some `I b` with `μ b < μ a`, with the test as
     `hcond`, and the code after the loop, from `I a` with the test false. When the loop is the
     last statement, that end goes to `sep_entail`, as for `sep_for`. An exit test
     `x = e` on a part `x` of the index is substituted. A temporary register is a part of the
     index, like any other register.
   The conjuncts of the fact of the invariant come in as `hinv`, `hinv_1`, ….
6. **The end of a body** is an entailment `$ c * [H₁, …].prod ≤ Q * gc`, which the step tactics
   give to `sep_entail`. It cancels equal atoms (arguments of type `ℕ` up to `sep_omega`, also
   through `Function.update` and `getD`), finds the values of `⨆` on the right by matching
   atoms (also an atom `X a` whose head is a local), and splits off `⌜φ⌝`. An equation `x = e`
   of the left side with `x` a local and `e` a local or a constructor (such as `ρ = ρ₀`) is
   substituted, and a fact that is `False` or equates two different constructors (such as
   `.returned v = .normal`) closes the goal. `sep_entail` also takes any other entailment
   `P ≤ R` of `Assn`, such as the pre and post goals of the rules `Tri.conseq` or
   `TriPos.mono_pre`. When `gc` is a factor of `R` somewhere (also under a `⨆`), the rest goes
   there. When `R` has no `gc`, the entailment must be exact (all atoms matched, the credits
   equal). Unfold your own definitions first (`simp only [simInv]`). What it cannot close stays
   as goals: facts of the post, equations of lists, the credit inequality. At the end of a body,
   if a value of a `⨆` stays open, the step tactic leaves the whole entailment as it is (a
   direct call of `sep_entail` leaves the value as a goal of its own). Then the atoms may need a
   lemma first (`sep_apply`), or the value must be given with `sep_exists e₁, …, eₖ`, which
   puts `eᵢ` for the first `k` values of `⨆` on the right and runs `sep_entail`.
7. **Lemmas about your assertions** are used with `sep_apply e`, where `e : A ≤ B * gc`,
   `e : A ≤ B` or `e : A = B`. `A` is an atom or a product of atoms, and each must be among the
   atoms of the goal (an `SE` goal, the entailment at the end of a body, or any entailment
   `P ≤ R`). For example, a lemma that opens the first node of a linked list, or one that adds a
   node at the end of a segment. An equation that does not change the atoms is an error (an
   inequality that changes nothing is accepted).
8. **Side conditions** (a value is a word, an index is in range, a credit inequality) go to
   the discharger `trySide` (`WordRAM/Sep/TacticBase.lean`). It tries these steps in order.
   * `assumption`, then `sep_omega`.
   * `sep_omega` after the length lemmas of the simp set `sep_len`, on the goal and the
     hypotheses. Add your own with `attribute [sep_len] …`.
   * `sep_omega` after `subst_vars`.
   * For a goal whose head is a definition (such as a relation `outRel o o' ρ hp`), the same
     after unfolding it.
   * For a goal `∀ i < n, …`, `simp` with the facts of the context (bounds by `sep_omega`).
   * For a goal with `Function.update` or `getD`, the same after rewriting them (`sep_update`,
     and `getD` to `getElem`).
   * For an equation, an `≠` or an `↔`: `rfl`, `simp`, `simp [*]`, and `congr 1` when the
     arguments that differ are numbers (such as `List.replicate l.length 0 = List.replicate n 0`).
   * For an order or an equation of numbers: each `a - b` of natural numbers with `b ≤ a` is
     cast, then `push_cast`, `ring_nf` and `sep_omega_prods`.
   * For an order: `wram_fit_core`, and `nlinarith` if the goal has a product of two unknowns.

   `sep_omega` is `omega` that also knows `0 ≤ ↑a / ↑b` for the quotients `a / b` of natural
   numbers of the goal (`omega` reads `n / b` as an atom of no sign), `0 < 2 ^ e` for the powers
   of the goal and the hypotheses, and `a * b = b * a` for the products of the goal and the
   hypotheses with the same factors in another order (`omega` reads each order as its own
   atom). `sep_update` rewrites `Function.update f a v b` when `sep_omega` proves `b = a` or
   `b ≠ a`. `sep_omega_prods` also knows the sign of each product of the goal (such as
   `↑t * ↑K * ↑k` in a credit goal with the constant `K` of a callee). You can use all three in
   your own proofs. Each tactic has its own heartbeat budget, so a side condition out of reach
   fails fast and stays as a goal. A side condition that fails still costs the budgets of the
   tactics it reaches. So if a proof runs out of heartbeats, look for side conditions that stay
   open, and state the fact that closes them before the step (or name a big term with
   `generalize`). During a step, the context also has the word facts of the registers and of
   the atoms (for `Assn.list a l`: `0 < l.length → a + l.length ≤ 2 ^ w` and the values of `l`
   are words). `sep_words` puts them in the context for good, as hypotheses named `hwords`,
   `hwords_1`, …, with the facts `x < 2 ^ w` of the registers.
   A register that holds `0` is a word with no side condition. The test of a `while` loop
   and the bound of a `for` loop are evaluated with the same facts, those of the registers
   and atoms of the invariant (and of the cells that the test reads).
9. **Proofs with the rules.** In a proof with `Tri.conseq`, `TriPos.pure_pre` and the like,
   do not open facts with `fun ⟨h₁, h₂⟩ => ?_`: Lean makes the goal `?_` inside a `match`, and
   the facts are then hidden from `omega`. Write `fun hh => ?_` and `obtain ⟨h₁, h₂⟩ := hh`, or
   leave the facts in the entailment and let `sep_entail` split them.

The credits of each statement are its expression sizes plus a constant (`WordRAM/Sep/Exec.lean`).
A cost that is wrong shows as a credit inequality that does not hold.

The tests show the points above in small cases. Those in `WordRAM/Sep/ExecTests.lean` show
binary search, a call through a `Meets` hypothesis with allocation from the tank, a linked list
with a recursive assertion, and a cost up to a constant. Those in `WordRAM/Sep/ExecTests2.lean`
show posts with `withCost`, names and substitutions, credits with products, temporaries in
counter loops, a call last in a loop body, `sep_exists`, a recursive procedure, the error of a
load, and a load in the test of a `while` loop. Those in `WordRAM/Std/ExecTests4.lean` show a call
that finds the base `b` from the facts (or takes the value with `from`), a quotient in a load
index, and a credit goal with the constant of a callee. Those in `WordRAM/Sep/ExecTests5.lean`
show the names of facts, entailments with `gc` inside or with no `gc`, and the side conditions
of point 8.

### Small complete example

```lean
open WordRAM WordRAM.Sep

wram_def fillZero (a, len) {
  for i in 0 .. len {
    mem[a + i] := 0
  }
  return a + len
}

def fillZeroSpec (w : ℕ) : Spec (List ℕ) where
  pre xs args := ⨆ a, ⌜args = [a, xs.length] ∧ a + xs.length < 2 ^ w⌝ * Assn.list a xs *
    $ (14 * xs.length + 12)
  post xs args v := ⨆ a, ⌜args = [a, xs.length] ∧ v = a + xs.length⌝ *
    Assn.list a (List.replicate xs.length 0)

theorem set_replicate_append_drop {xs : List ℕ} {i : ℕ} (v : ℕ) (h : i < xs.length) :
    (List.replicate i v ++ xs.drop i).set i v = List.replicate (i + 1) v ++ xs.drop (i + 1) := by
  rw [List.set_append_right _ _ (by simp), List.length_replicate, Nat.sub_self,
    List.drop_eq_getElem_cons h, List.set_cons_zero, List.replicate_succ', List.append_assoc]
  rfl

theorem fillZero_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some fillZero) : Meets w p f (fillZeroSpec w) := by
  sep_enter xs
  -- the counter `i`, the list with `i` zeros in front, and 5 credits per turn left
  sep_for fun i => ⟨[a, xs.length, i], i ≤ xs.length, 5 * (xs.length - i) + 4,
    [Assn.list a (List.replicate i 0 ++ xs.drop i)]⟩
  · -- the body: the store sets the cell `i` of the list
    sep_run
    exact set_replicate_append_drop 0 hhi
  · -- after the loop: `return a + len`, and the post
    sep_run
```

After `sep_enter xs`, the goal is

```text
⟬a := a, len := xs.length, i := 0 | 14 * ↑xs.length + 12 | [Assn.list a xs]⟭
  (forRange 2 (Expr.const 0) (Expr.reg 1) (…) ;; Stmt.ret (…)) ⟬…⟭
```

In the body, `sep_run` finds the cell `a + i` in `Assn.list a (…)` (it is the cell of index `i`,
by `omega`), stores `0`, and gives the end of the turn to `sep_entail`. That leaves one goal,
the new list equals the list of `J (i + 1)`; `hhi : i < xs.length` is in the context. After the
loop, `sep_run` closes everything: `a + xs.length` is a word by the pre, the list
`List.replicate xs.length 0 ++ List.drop xs.length xs` is the list of the post by `simp`, and
the credits left are not negative by `omega`.
-/

public section

namespace WordRAM

namespace SepImpl

open Lean Meta Elab Tactic

/-! ### Cleaning the arguments of a goal -/

/-- Replace a cast `((n : ℕ) : ℤ)` of a closed number by its numeral. -/
meta partial def foldCasts (e : Lean.Expr) : MetaM Lean.Expr := do
  if e.isAppOfArity ``Nat.cast 3 && !(e.getArg! 2).hasFVar && !(e.getArg! 2).hasMVar then
    let n ← reduce (e.getArg! 2)
    if let some k := n.rawNatLit? <|> n.nat? then return ← intLit k
  match e with
  | .app f a => return mkApp (← foldCasts f) (← foldCasts a)
  | _ => return e

/-- Clean the registers, the pool, the oracle state, and the atoms of an `SE`/`OSE` goal, and
normalize it. -/
meta def cleanSE (g : MVarId) : TacticM (Option MVarId) := g.withContext do
  let some G ← getSEG? g | return some g
  let l ← clean G.l
  let c ← foldCasts (← clean G.c)
  let Hs ← clean G.Hs
  let s ← clean G.s
  let oracle ← G.oracle.mapM fun (σ, O, ds) => return (σ, O, ← clean ds)
  let G' := { G with l := l, c := c, Hs := Hs, s := s, oracle := oracle }
  normSE (← g.replaceTargetDefEq G'.expr)

/-- Clean the type of a hypothesis. -/
meta def cleanHyp (g : MVarId) (h : FVarId) : MetaM MVarId := g.withContext do
  let t ← instantiateMVars (← h.getType)
  let t' ← clean t
  if t == t' then return g
  g.replaceLocalDeclDefEq h t'

/-- Split a hypothesis `a ∧ b` into hypotheses `a` and `b`, again and again. The first part
keeps the name; the others get fresh names made from `base`. -/
meta partial def splitHyp (g : MVarId) (h : FVarId) (base : Name) : MetaM MVarId :=
  g.withContext do
  let n ← h.getUserName
  let t ← instantiateMVars (← h.getType)
  let some (a, b) := t.and? | return g
  let pa ← mkAppM ``And.left #[mkFVar h]
  let pb ← mkAppM ``And.right #[mkFVar h]
  let g ← (← (← g.assert `b b pb).assert `a a pa).tryClear h
  let (ha, g) ← g.intro n
  let nb ← g.withContext do return (← getLCtx).getUnusedName base
  let (_, g) ← g.intro nb
  let g ← splitHyp g ha base
  g.withContext do
  let some d := (← getLCtx).findFromUserName? nb | return g
  splitHyp g d.fvarId base

/-- Introduce one hypothesis with a name, clean its type, and split its conjunctions. -/
meta def introClean (g : MVarId) (n : Name) : MetaM MVarId := do
  let n := (← g.getDecl).lctx.getUnusedName n
  let (h, g) ← g.intro n
  let g ← cleanHyp g h
  g.withContext do
  let some d := (← getLCtx).findFromUserName? n | return g
  splitHyp g d.fvarId n

/-- The largest register that a statement uses, plus one. -/
meta partial def stmtRegs (s : Lean.Expr) : MetaM ℕ := do
  let s ← whnfHead isStmtHead s
  let ex (e : Lean.Expr) : MetaM ℕ := exprRegs e
  match s.getAppFnArgs with
  | (``Stmt.assign, #[r, e]) => return max ((← natOf r) + 1) (← ex e)
  | (``Stmt.store, #[a, e]) => return max (← ex a) (← ex e)
  | (``Stmt.rand, #[r]) => return (← natOf r) + 1
  | (``Stmt.ret, #[e]) => ex e
  | (``Stmt.seq, #[a, b]) => return max (← stmtRegs a) (← stmtRegs b)
  | (``Stmt.cond, #[e, a, b]) => return max (← ex e) (max (← stmtRegs a) (← stmtRegs b))
  | (``Stmt.loop, #[e, b]) => return max (← ex e) (← stmtRegs b)
  | (``Stmt.call, #[r, _, args]) =>
    let mut m := (← natOf r) + 1
    if let some as ← reduceList? args then
      for a in as do m := max m (← ex a)
    return m
  | (``forRange, #[r, lo, hi, b]) =>
    return max ((← natOf r) + 1) (max (← ex lo) (max (← ex hi) (← stmtRegs b)))
  | _ => return 0
where
  exprRegs (e : Lean.Expr) : MetaM ℕ := do
    let e ← whnfHead isExprHead e
    match e.getAppFnArgs with
    | (``WordRAM.Expr.reg, #[r]) => return (← natOf r) + 1
    | (``WordRAM.Expr.load, #[a]) => exprRegs a
    | (``WordRAM.Expr.bin, #[_, a, b]) => return max (← exprRegs a) (← exprRegs b)
    | _ => return 0

/-! ### Entry -/

/-- From a goal `Meets w p f S` or `OMeets O w p f S` to the `SE`/`OSE` goal of the body. The
hypothesis `p.procs[f]? = some body` is found in the context (and for `OMeets`, `O.call f = none`
is found in the context or proved by `rfl`/`decide`/`simp`). The named value is introduced by `pat`. -/
meta def enter (g : MVarId) (pat : Option (TSyntax `rintroPat))
    (factNames : Array (TSyntax ``binderIdent) := #[]) :
    StepM (List MVarId) := g.withContext do
  let tgt := (← instantiateMVars (← g.getType)).consumeMData
  let isOracle := tgt.isAppOfArity ``OMeets 7
  let find ← applyWith g (if isOracle then ``OSE.meets else ``SE.meets)
  if isOracle then
    let hO ← find `hO
    let hOTy ← instantiateMVars (← inferType hO)
    let mut foundO := false
    for d in (← getLCtx).decls.toList.reverse do
      let some d := d | continue
      if d.isImplementationDetail then continue
      let s ← (saveState : MetaM Meta.SavedState)
      if ← isDefEq d.type hOTy then
        premAssign hO d.toExpr
        foundO := true
        break
      s.restore
    unless foundO do
      let mO ← premGoal hO
      unless ← runTac mO (← `(tactic| first | rfl | decide | simp)) do
        pushUser [mO]
  let hp ← find `hp
  let hpTy ← instantiateMVars (← inferType hp)
  let mut found := false
  for d in (← getLCtx).decls.toList.reverse do
    let some d := d | continue
    if d.isImplementationDetail then continue
    let s ← (saveState : MetaM Meta.SavedState)
    if ← isDefEq d.type hpTy then
      premAssign hp d.toExpr
      found := true
      break
    s.restore
  unless found do
    throwError "sep_enter: no hypothesis{indentExpr hpTy}"
  let body ← instantiateMVars (← find `body)
  let namesM ← find `names
  let namesE ← do
    let some n := body.getAppFn.constName? | pure none
    let env ← getEnv
    if env.contains (n ++ `vars) then
      match ← reduceList? (mkConst (n ++ `vars)) with
      | some xs => pure (some (← mkListLit (mkConst ``String) xs))
      | none => pure none
    else pure none
  let namesE ← match namesE with
    | some e => pure e
    | none => mkListLit (mkConst ``String) []
  premAssign namesM namesE
  let m ← premGoal (← find `h)
  let m ← match pat with
    | some pat =>
      let gs ← Tactic.run m (evalTactic (← `(tactic| rintro $pat:rintroPat)))
      match gs with
      | [m'] => pure m'
      | _ => throwError "sep_enter: the pattern gives more than one goal"
    | none => pure (← m.intro `x).2
  let (_, m) ← m.intro `args
  let m ← if isOracle then pure (← m.intro ((← m.getDecl).lctx.getUnusedName `ds)).2 else pure m
  let old ← localIds m
  let some m ← normSE m | return []
  -- the names of the user for the facts of the pre, in their order
  let m ← renameFacts m old factNames "sep_enter"
  m.withContext do
  let some G ← getSEG? m | return [m]
  let some regs ← reduceList? G.l |
    throwError "sep_enter: the pre does not fix the arguments to a list{indentExpr G.l}"
  let nNames := (← reduceList? G.names).map (·.length) |>.getD 0
  let k := max (max nNames (← stmtRegs G.s)) regs.length
  let m ← ensureLen m k
  m.withContext do
  let some G ← getSEG? m | return [m]
  let s ← whnfHead isStmtHead G.s
  return [← m.replaceTargetDefEq { G with s }.expr]

/-! ### Counter loops -/

/-- The value of the test `e` of a loop under the registers `regs` and the atoms `own` of an
invariant, with a proof `EvalsToW` (or `EvalsToOW` when `isPriv = some ip`); the value is `target`
if it is given (an equation of the two values is then a side condition). The cells are found first;
then the evaluation gets the same word facts as a statement (`addFacts`), from
`EvalsToW.of_regs` / `EvalsToOW.of_regs`. -/
meta def evalUnder (w regs own e : Lean.Expr) (target : Option Lean.Expr := none)
    (isPriv : Option Lean.Expr := none) : StepM Val := do
  let some rs ← reduceList? regs | throwError "sep: the registers are not a list{indentExpr regs}"
  let some atoms ← reduceList? own | throwError "sep: the atoms are not a list{indentExpr own}"
  let ctx : ECtx := ⟨w, ← mkAppM ``argRegs #[regs], own, rs.toArray,
    rs.toArray.map (fun _ => none), atoms, #[], isPriv⟩
  let (v, cells) ← (dryEval ctx e : StateRefT (Array Cell) TacticM Lean.Expr).run #[]
  let v := target.getD v
  let H ← assnProd own
  let lem ← match isPriv with
    | some ip => mkAppOptM ``EvalsToOW.of_regs #[ip, w, regs, H, e, v]
    | none => mkAppOptM ``EvalsToW.of_regs #[w, regs, H, e, v]
  let .forallE _ innerTy _ _ ← inferType lem |
    throwError "sep: unexpected type of `EvalsToW.of_regs`"
  let inner ← mkFreshExprSyntheticOpaqueMVar innerTy
  let (hl, m) ← inner.mvarId!.intro `hregs
  let (hW, m) ← m.intro (← mkFreshUserName `hW)
  let (m, _, ctx) ← addFacts m ctx regs cells hl hW
  let m ← m.tryClear hW
  m.withContext do
    let ve ← evalE ctx e
    if ← isDefEq ve.v v then m.assign ve.pf
    else
      let congrLem := if isPriv.isSome then ``EvalsToO.congr_val else ``EvalsTo.congr_val
      m.assign (← mkAppM congrLem #[ve.pf, ← side (← mkEq ve.v v)])
  return { v, pf := mkApp lem inner }

/-- Whether `e` is built from variables, numerals, arithmetic and `List.length` only. A
credit goal of this form that the side conditions do not close most likely does not hold; one
with a function of the user (such as a cost function) may need it unfolded first. -/
meta def plainArith (e : Lean.Expr) : MetaM Bool := do
  let roots := [`Nat, `Int, `HAdd, `HSub, `HMul, `HDiv, `HMod, `HPow, `OfNat, `NatCast,
    `IntCast, `Neg, `LE, `LT, `List]
  let mut ok := true
  for c in e.getUsedConstants do
    if roots.contains c.getRoot || (← isInstance c) then continue
    ok := false
  return ok

/-- Introduce one value with the pattern `pat`. -/
meta def introPat (m : MVarId) (pat : TSyntax `rintroPat) : TacticM MVarId := do
  match ← Tactic.run m (evalTactic (← `(tactic| rintro $pat:rintroPat))) with
  | [m'] => pure m'
  | _ => throwError "sep: the pattern gives more than one goal"

/-- The step of a counter loop `for i in lo .. hi { body }` with the invariant `J`. With a
pattern, `J : ℕ → β → SInv` has a second index for the values of temporary registers (the rules
of `WordRAM/Sep/ExecLoopAny.lean`), and the pattern names it. -/
meta def forStep (g : MVarId) (Jstx : Syntax) (pat : Option (TSyntax `rintroPat) := none) :
    StepM (List MVarId) := do
  let some g ← normSE g | return []
  g.withContext do
  let some G ← getSEG? g | throwError "sep_for: not an `SE` goal"
  let s ← whnfHead isStmtHead G.s
  let (loop, t?) ← match s.getAppFnArgs with
    | (``Stmt.seq, #[a, t]) => pure (← whnfHead isStmtHead a, some t)
    | _ => pure (s, none)
  unless loop.isAppOfArity ``forRange 4 do
    throwError "sep_for: the first statement is not a counter loop{indentExpr loop}"
  let la := loop.getAppArgs
  let (r, lo, hi, body) := (la[0]!, la[1]!, la[2]!, la[3]!)
  let β ← mkFreshTypeMVar
  let invTy := match G.oracle with
    | some (σ, _, _) => mkApp (mkConst ``OSInv) σ
    | none => mkConst ``SInv
  let Jty ← match pat with
    | some _ => mkArrow natTy (← mkArrow β invTy)
    | none => mkArrow natTy invTy
  let J ← instantiateMVars (← elabTermEnsuringType Jstx Jty)
  let β ← instantiateMVars β
  let rN ← natOf r
  let g ← ensureLen g (rN + 1)
  let P ← prepare g [lo, hi]
  P.g.withContext do
  let some G ← getSEG? P.g | throwError "sep_for: not an `SE` goal"
  let vlo ← evalE P.ctx lo
  let vhi ← evalE P.ctx hi
  let hiS ← exprSize hi
  let loS ← exprSize lo
  let A := mkNatLit (hiS + 8)
  let B := mkNatLit (hiS + loS + (if t?.isSome then 6 else 5))
  let tFix := match t? with | some t => [(`t, t)] | none => []
  let b₀ ← if pat.isSome then mkVal β else pure (mkConst ``Unit.unit)
  let (rule, bFix) := match pat, t? with
    | some _, some _ => (G.lem "for_seq_any_words", [(`b₀, b₀)])
    | some _, none => (G.lem "for_any_words", [(`b₀, b₀)])
    | none, some _ => (G.lem "for_seq_words", [])
    | none, none => (G.lem "for_words", [])
  let find ← applyWith P.g rule
    ([(`J, J), (`r, r), (`lo, lo), (`hi, hi), (`body, body), (`i₀, vlo.v), (`n, vhi.v),
      (`A, A), (`B, B)] ++ tFix ++ bFix)
  -- `J` at `i` (and at a value `b` of the temporaries)
  let lamJ (k : Lean.Expr → MetaM Lean.Expr) : MetaM Lean.Expr :=
    withLocalDeclD `i natTy fun i => do
      if pat.isSome then
        withLocalDeclD `b β fun b => do mkLambdaFVars #[i, b] (← k (mkApp2 J i b))
      else mkLambdaFVars #[i] (← k (mkApp J i))
  premAssign (← find `hw) (← hwProof G.w)
  premAssign (← find `hn) (← match vhi.fit with
    | some f => pure f
    | none => side (← wordLt G.w vhi.v))
  premAssign (← find `hi₀) (← side (← mkAppM ``LE.le #[vlo.v, vhi.v]))
  premAssign (← find `hlo) vlo.pf
  premAssign (← find `hA) (← mkEqRefl A)
  premAssign (← find `hB) (← mkEqRefl B)
  let regsProj := if G.isOracle then ``OSInv.regs else ``SInv.regs
  premAssign (← find `hr) (← lamJ fun Ji => do
    mkDecideProof (← clean (← mkAppM ``LT.lt #[r, ← mkAppM ``List.length
      #[← mkAppM regsProj #[Ji]]])))
  premAssign (← find `hJr) (← lamJ fun Ji => do
    mkEqRefl (← clean (← mkAppM regsProj #[Ji])))
  -- the entry: registers, oracle state, fact, and atoms
  let hl ← find `hl
  let hds? ← if G.isOracle then some <$> find `hds else pure none
  let hf ← find `hf
  let hentG ← premGoal (← find `hent)
  let ((), st) ← (do
      premAssign hl (← solvePure (← clean (← instantiateMVars (← inferType hl))))
      if let some hds := hds? then
        premAssign hds (← solvePure (← clean (← instantiateMVars (← inferType hds))))
      premAssign hf (← solvePure (← clean (← instantiateMVars (← inferType hf))))
      entLoop (← toEntGoal hentG) : EntM Unit).run {}
  let left ← entFinish st
  -- a credit goal of the entry that stays: say what the control of the loop costs
  for m in left do
    let t ← instantiateMVars (← m.getType)
    if t.isAppOfArity ``LE.le 4 && (t.getArg! 0).isConstOf ``Int && (← plainArith t) then
      logInfo m!"sep_for: the control of the loop costs {A} credits per turn (the size of the \
        bound plus 8) and {B} once (the sizes of both bounds plus \
        {if t?.isSome then "6" else "5"}), that is `({vhi.v} - {vlo.v}) * {A} + {B}`. The credits \
        at the entry must pay this and the credits of the invariant at the first index; \
        this goal stays:{indentExpr t}"
  pushUser left
  if pat.isSome && (← instantiateMVars b₀).hasExprMVar then
    throwError "sep_for: the entry does not fix the values of the temporaries{indentExpr (← instantiateMVars b₀)}"
  let introB (m : MVarId) : TacticM MVarId := do
    match pat with | some pt => introPat m pt | none => pure m
  -- the bound of the loop under the invariant
  let hhi ← premGoal (← find `hhi)
  let nm := (← getLCtx).getUnusedName (← regName G rN)
  let hhi ← introClean hhi nm
  let hhi ← introB hhi
  let hhi ← introClean hhi `hlo
  let hhi ← introClean hhi `hhi
  let hhi ← introClean hhi `hinv
  hhi.withContext do
    let t ← clean (← instantiateMVars (← hhi.getType))
    let some (regs, own, n) := (do
      if G.isOracle then
        guard (t.isAppOfArity ``EvalsToOW 6)
        let a := t.getAppArgs
        pure (a[2]!.appArg!, a[3]!.appArg!, a[5]!)
      else
        guard (t.isAppOfArity ``EvalsToW 5)
        let a := t.getAppArgs
        pure (a[1]!.appArg!, a[2]!.appArg!, a[4]!)) |
        throwError "sep_for: unexpected goal{indentExpr t}"
    hhi.assign (← evalUnder G.w regs own hi (some n) G.isPriv?).pf
  -- the body and the rest
  let mb ← premGoal (← find `hbody)
  let mb ← cleanup P mb
  let mb ← introClean mb nm
  let mb ← introB mb
  let mb ← introClean mb `hlo
  let mb ← introClean mb `hhi
  let mb ← introClean mb `hinv
  let mut out := []
  if let some mb ← cleanSE mb then out := out ++ [mb]
  let me ← premGoal (← find `hexit)
  let me ← cleanup P me
  let me ← introB me
  let me ← introClean me `hinv
  if t?.isSome then
    if let some me ← cleanSE me then out := out ++ [me]
  else
    finalEnt me
  return out

/-! ### `while` loops -/

/-- The step of a `while` loop with the invariant `I` and the measure `μ`. The index at the
entry is `a₀stx` if it is given; else it is found by matching the entry state. -/
meta def whileStep (g : MVarId) (Istx μstx : Syntax) (a₀stx : Option Syntax)
    (pat : Option (TSyntax `rintroPat)) : StepM (List MVarId) := do
  let some g ← normSE g | return []
  g.withContext do
  let some G ← getSEG? g | throwError "sep_while: not an `SE` goal"
  let s ← whnfHead isStmtHead G.s
  let (loop, t?) ← match s.getAppFnArgs with
    | (``Stmt.seq, #[a, t]) => pure (← whnfHead isStmtHead a, some t)
    | _ => pure (s, none)
  unless loop.isAppOfArity ``Stmt.loop 2 do
    throwError "sep_while: the first statement is not a `while` loop{indentExpr loop}"
  let e := loop.getArg! 0
  let body := loop.getArg! 1
  -- the word facts of the registers and atoms, for the entry
  let Pw ← prepare g []
  let g := Pw.g
  g.withContext do
  let α ← mkFreshTypeMVar
  let invTy := match G.oracle with
    | some (σ, _, _) => mkApp (mkConst ``OSInv) σ
    | none => mkConst ``SInv
  let I ← instantiateMVars (← elabTermEnsuringType Istx (← mkArrow α invTy))
  let α ← instantiateMVars α
  let μ ← instantiateMVars (← elabTermEnsuringType μstx (← mkArrow α natTy))
  let a₀ ← match a₀stx with
    | some t => instantiateMVars (← elabTermEnsuringType t α)
    | none => mkVal α
  let tFix := match t? with | some t => [(`t, t)] | none => []
  let find ← applyWith g (G.lem (if t?.isSome then "while_seq_words" else "while_words"))
    ([(`μ, μ), (`I, I), (`a₀, a₀), (`e, e), (`body, body)] ++ tFix)
  let hl ← find `hl
  let hds? ← if G.isOracle then some <$> find `hds else pure none
  let hf ← find `hf
  let hentG ← premGoal (← find `hent)
  let ((), st) ← (do
      premAssign hl (← solvePure (← clean (← instantiateMVars (← inferType hl))))
      if let some hds := hds? then
        premAssign hds (← solvePure (← clean (← instantiateMVars (← inferType hds))))
      entLoop (← toEntGoal hentG)
      premAssign hf (← solvePure (← clean (← instantiateMVars (← inferType hf))))
      : EntM Unit).run {}
  pushUser (← entFinish st)
  if (← instantiateMVars a₀).hasExprMVar then
    throwError "sep_while: the entry does not fix the index of the invariant{indentExpr (← instantiateMVars a₀)}"
  -- each turn
  let m ← premGoal (← find `hstep)
  let minIdx := (← m.getDecl).lctx.decls.size
  let m ← match pat with
    | some pat =>
      let gs ← Tactic.run m (evalTactic (← `(tactic| rintro $pat:rintroPat)))
      match gs with
      | [m'] => pure m'
      | _ => throwError "sep_while: the pattern gives more than one goal"
    | none => pure (← m.intro ((← m.getDecl).lctx.getUnusedName `a)).2
  let m ← introClean m `hinv
  m.withContext do
  let t0 ← instantiateMVars (← m.getType)
  let t ← clean t0
  let some (_, Pc) := t.app2? ``Exists | throwError "sep_while: unexpected goal{indentExpr t}"
  let some (_, P) := (← whnfR t0).app2? ``Exists | throwError "sep_while: unexpected goal{indentExpr t0}"
  -- the test under the invariant at `a`
  let some (evTy, _) := (← whnfR (Pc.bindingBody!.instantiate1 (mkNatLit 0))).app2? ``And |
    throwError "sep_while: unexpected goal{indentExpr t}"
  let regs := (evTy.getArg! (if G.isOracle then 2 else 1)).appArg!
  let own := (evTy.getArg! (if G.isOracle then 3 else 2)).appArg!
  let v ← evalUnder G.w regs own e none G.isPriv?
  let inst ← whnfR (P.beta #[v.v]).headBeta
  let some (_, rest) := inst.app2? ``And | throwError "sep_while: unexpected goal{indentExpr inst}"
  let some (tyB, tyC) := (← whnfR rest).app2? ``And |
    throwError "sep_while: unexpected goal{indentExpr rest}"
  let mB ← mkFreshExprSyntheticOpaqueMVar tyB
  let mC ← mkFreshExprSyntheticOpaqueMVar tyC
  let pf ← mkAppM ``And.intro #[v.pf, ← mkAppM ``And.intro #[mB, mC]]
  m.assign (← mkAppOptM ``Exists.intro #[natTy, P, v.v, pf])
  let mut out := []
  let mB ← cleanup Pw mB.mvarId!
  let mC ← cleanup Pw mC.mvarId!
  let mB ← introTest mB
  unless ← tryContra mB do
    if let some mB ← cleanSE mB then out := out ++ [mB]
  let mC ← introTest mC
  -- the exit test `x = e` for a part `x` of the index is substituted
  let mC ← substLast mC minIdx
  unless ← tryContra mC do
    if t?.isSome then
      if let some mC ← cleanSE mC then out := out ++ [mC]
    else
      finalEnt mC
  return out

/-! ### Atoms -/

/-- Put the word facts of all atoms in the context. -/
meta def wordsStep (g : MVarId) : StepM (List MVarId) := do
  let some g ← normSE g | return []
  let mut g := g
  let some G ← getSEG? g | throwError "sep_words: not an `SE` goal"
  let some hs ← reduceList? G.Hs | throwError "sep_words: the atoms are not a list"
  for i in [:hs.length] do
    let r ← g.withContext do
      let s ← (saveState : TacticM Tactic.SavedState)
      try
        let find ← applyWith g (G.lem "atom_words") [(`pre, ← atomsLit (hs.take i)),
          (`post, ← atomsLit (hs.drop (i + 1))), (`A, hs[i]!)]
        let m ← premGoal (← find `h)
        let m ← introClean m `hwords
        pure (some (← cleanGoal m))
      catch _ =>
        (s.restore : TacticM Unit)
        pure none
    if let some m := r then g := m
  -- the registers whose value is not a numeral, once each
  let g₀ := g
  let some regs ← g₀.withContext do reduceList? G.l | return [g₀]
  let (hl, m) ← g₀.withContext do
    let find ← applyWith g₀ (G.lem "regs_words") []
    (← premGoal (← find `h)).intro `hregs
  g := m
  let len ← g.withContext do mkAppM ``List.length #[G.l]
  let mut seen : Array Lean.Expr := #[]
  for i in [:regs.length] do
    let x := regs[i]!
    if x.nat?.isSome || seen.contains x then continue
    seen := seen.push x
    g ← g.withContext do
      let hi ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit i, len])
      let pf ← mkAppM ``SE.reg_word #[mkFVar hl, hi]
      let nm := (← getLCtx).getUnusedName `hwords
      let (_, g') ← (← g.assert nm (← wordLt G.w x) pf).intro1P
      pure g'
  return [← g.tryClear hl]

end SepImpl

open Lean Elab Tactic SepImpl

/-- Enter the body of a procedure: from `Meets w p f S` to the `SE` goal of the body, with the
pre of `S` in normal form. The pattern names the value of the specification; `with n₁ n₂ …`
names the facts of the pre in their order (`_` keeps the free name). -/
syntax "sep_enter" (ppSpace colGt rintroPat)? (" with" (ppSpace colGt binderIdent)+)? : tactic

elab_rules : tactic
  | `(tactic| sep_enter $[$pat]? $[with $ns*]?) => do
    let (gs, st) ← (enter (← getMainGoal) pat (ns.getD #[])).run {}
    replaceMainGoal (gs ++ st.user.toList)

/-- A counter loop `for i in lo .. hi { body }` with the invariant `J : ℕ → SInv`. With
`with pat`, the invariant is `J : ℕ → β → SInv`, whose second index (named by `pat`) gives the
values of temporary registers at the top of each turn. -/
syntax "sep_for " term (" with " rintroPat)? : tactic

elab_rules : tactic
  | `(tactic| sep_for $J $[with $pat]?) => do
    let (gs, st) ← (forStep (← getMainGoal) J pat).run {}
    replaceMainGoal (gs ++ st.user.toList)

/-- A `while` loop with the invariant `I : α → SInv` and the measure `μ : α → ℕ`. The index at
the entry is the term after `from`, or else it is found from the state. The pattern names the
components of the index. -/
syntax "sep_while " term:max ppSpace term:max (" from " term:max)? (" with " rintroPat)? : tactic

elab_rules : tactic
  | `(tactic| sep_while $I $μ $[from $a₀]? $[with $pat]?) => do
    let (gs, st) ← (whileStep (← getMainGoal) I μ (a₀.map (·.raw)) pat).run {}
    replaceMainGoal (gs ++ st.user.toList)

/-- Put the word facts of the owned atoms (instances of `AtomWords`) and of the registers (each
value that is not a numeral is a word) in the context, named `hwords`, `hwords_1`, …. -/
elab "sep_words" : tactic => do
  let (gs, st) ← (wordsStep (← getMainGoal)).run {}
  replaceMainGoal (gs ++ st.user.toList)

/-! ### Display -/

/-- A register and its value, in the display of an `SE` goal. -/
declare_syntax_cat sepReg
syntax ident " := " term : sepReg

/-- The display of `SE w p names l c Hs s Q`: the registers with their names, the pool, the
atoms, the statement and the post. -/
syntax "⟬" sepReg,* " | " term " | " term "⟭ " term:max " ⟬" term "⟭" : term

/-- The display of `OSE O w p names l ds c Hs s Q`: the registers with their names, the oracle
state, the pool, the atoms, the statement and the post. -/
syntax "⟬" sepReg,* " | " term " | " term " | " term "⟭ " term:max " ⟬" term "⟭" : term

open PrettyPrinter Delaborator SubExpr in
/-- The elements of a list literal at the current position. -/
meta partial def delabElems : ℕ → DelabM (List Term)
  | 0 => pure []
  | k + 1 => do
    let h ← withNaryArg 1 delab
    let t ← withNaryArg 2 (delabElems k)
    pure (h :: t)

open PrettyPrinter Delaborator SubExpr in
/-- Show an `SE` goal with the names of the registers. -/
@[delab app.WordRAM.SE]
meta def delabSE : Delab := do
  let e ← getExpr
  unless e.getAppNumArgs == 8 do failure
  let args := e.getAppArgs
  let some ns ← listLit? args[2]! | failure
  let names ← ns.mapM fun n => match n with
    | .lit (.strVal s) => pure s
    | _ => failure
  let some vals ← listLit? args[3]! | failure
  unless names.length == vals.length do failure
  let vs ← withNaryArg 3 (delabElems vals.length)
  let c ← withNaryArg 4 delab
  let hs ← withNaryArg 5 delab
  let s ← withNaryArg 6 delab
  let q ← withNaryArg 7 delab
  let regs ← (names.zip vs).toArray.mapM fun (n, v) =>
    `(sepReg| $(mkIdent (Name.mkSimple n)):ident := $v)
  `(⟬ $regs,* | $c | $hs ⟭ $s ⟬$q⟭)

open PrettyPrinter Delaborator SubExpr in
/-- Show an `OSE` goal with the names of the registers and the oracle state. -/
@[delab app.WordRAM.OSE]
meta def delabOSE : Delab := do
  let e ← getExpr
  unless e.getAppNumArgs == 11 do failure
  let args := e.getAppArgs
  let some ns ← listLit? args[4]! | failure
  let names ← ns.mapM fun n => match n with
    | .lit (.strVal s) => pure s
    | _ => failure
  let some vals ← listLit? args[5]! | failure
  unless names.length == vals.length do failure
  let vs ← withNaryArg 5 (delabElems vals.length)
  let ds ← withNaryArg 6 delab
  let c ← withNaryArg 7 delab
  let hs ← withNaryArg 8 delab
  let s ← withNaryArg 9 delab
  let q ← withNaryArg 10 delab
  let regs ← (names.zip vs).toArray.mapM fun (n, v) =>
    `(sepReg| $(mkIdent (Name.mkSimple n)):ident := $v)
  `(⟬ $regs,* | $ds | $c | $hs ⟭ $s ⟬$q⟭)

end WordRAM
