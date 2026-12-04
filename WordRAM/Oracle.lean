module

public import WordRAM.Exec

/-!
# Oracle semantics for WordRAM

This file defines an operational semantics parameterized by an `Oracle σ`:

* `Oracle σ` specifies an optional set of private memory addresses `isPriv : ℕ → Bool` (default
  `fun _ => false`) and a partial map `call : ℕ → Option (σ → List ℕ → Option (ℕ × σ))` naming
  the procedure indices answered by the oracle.
* `execO O w p ω fuel s st ds` runs statement `s` with oracle `O` and abstract oracle state
  `ds : σ`. Calls to an index with `O.call f = some fn` are answered by `fn ds vs` at cost
  `argsSize args + 1` (requiring the returned value to fit in `w` bits); all other statements run
  as in `exec`, guarding non-oracle loads and stores against `O.isPriv`.
* With `Oracle.none`, `execO`, `runO`, `RunsO`, and `RunsToO` coincide with `exec`, `run`, `Runs`,
  and `RunsTo` (`execO_none`, `runsO_none_iff`, `runO_none`, `runsToO_none_iff`).

Execution properties and call-graph transfer are in `WordRAM/OracleExec.lean`; bit locality and
measurability are in `WordRAM/OracleProb.lean`.
-/

@[expose] public section

namespace WordRAM

/-! ### Oracles -/

/-- An oracle with abstract state `σ`.
* `isPriv a`: memory addresses reserved for the oracle's implementation; non-oracle loads and
  stores cannot access them (default `fun _ => false`).
* `call f`: `some fn` means calling procedure `f` invokes `fn ds vs`, returning `some (u, ds')`
  at cost `argsSize args + 1` (provided `u < 2 ^ w`); `none` runs `p.procs[f]?` as usual. -/
structure Oracle (σ : Type) where
  isPriv : ℕ → Bool := fun _ => false
  call : ℕ → Option (σ → List ℕ → Option (ℕ × σ))

namespace Oracle

/-- The empty oracle: no private addresses and no oracle procedures. -/
def none : Oracle Unit where
  isPriv := fun _ => false
  call := fun _ => Option.none

@[simp] theorem none_isPriv : Oracle.none.isPriv = fun _ => false := rfl
@[simp] theorem none_call (f : ℕ) : Oracle.none.call f = Option.none := rfl

/-- An oracle with private addresses `isPriv` and no oracle procedures. -/
def priv (isPriv : ℕ → Bool) : Oracle Unit where
  isPriv := isPriv
  call := fun _ => Option.none

/-- Build an oracle from a procedure predicate `isHash`, private memory predicate `isPriv`, and a
transition model `M : σ → ℕ → List ℕ → Option (ℕ × σ)`. -/
def ofModel {σ : Type} (isHash isPriv : ℕ → Bool)
    (M : σ → ℕ → List ℕ → Option (ℕ × σ)) : Oracle σ where
  isPriv := isPriv
  call f := if isHash f then some (fun ds vs => M ds f vs) else Option.none

/-- Augment an oracle so that its state records the list of `(f, vs)` calls made to it. -/
def withLog {σ : Type} (O : Oracle σ) : Oracle (σ × List (ℕ × List ℕ)) where
  isPriv := O.isPriv
  call f :=
    (O.call f).map fun fn => fun (ds, ops) vs =>
      (fn ds vs).map fun (u, ds') => (u, (ds', ops ++ [(f, vs)]))

end Oracle

/-! ### Expression evaluation outside private memory -/

/-- Expression evaluation guarding loads against `isPriv`. When `isPriv = fun _ => false`, this is
identically `Expr.eval`. -/
def Expr.evalOut (w : ℕ) (isPriv : ℕ → Bool) (st : State) : Expr → Option ℕ
  | .const k => if k < 2 ^ w then some k else none
  | .reg r => some (st.regs r)
  | .load a =>
    match a.evalOut w isPriv st with
    | none => none
    | some x => if isPriv x then none else some (st.mem x)
  | .bin op a b =>
    match a.evalOut w isPriv st, b.evalOut w isPriv st with
    | some x, some y => if op.eval x y < 2 ^ w then some (op.eval x y) else none
    | _, _ => none

/-- Argument-list evaluation guarding loads against `isPriv`. -/
def evalArgsOut (w : ℕ) (isPriv : ℕ → Bool) (st : State) : List Expr → Option (List ℕ)
  | [] => some []
  | e :: es =>
    match e.evalOut w isPriv st, evalArgsOut w isPriv st es with
    | some v, some vs => some (v :: vs)
    | _, _ => none

theorem Expr.evalOut_false (w : ℕ) (st : State) (e : Expr) :
    e.evalOut w (fun _ => false) st = e.eval w st := by
  induction e with
  | const _ => rfl
  | reg _ => rfl
  | load a ih =>
    simp only [Expr.evalOut, Expr.eval, ih]
    cases a.eval w st <;> rfl
  | bin op a b iha ihb =>
    simp only [Expr.evalOut, Expr.eval, iha, ihb]
    rfl

theorem evalArgsOut_false (w : ℕ) (st : State) (args : List Expr) :
    evalArgsOut w (fun _ => false) st args = evalArgs w st args := by
  induction args with
  | nil => rfl
  | cons e es ih =>
    simp only [evalArgsOut, evalArgs, Expr.evalOut_false, ih]
    rfl

theorem Expr.evalOut_eq_eval {w : ℕ} {isPriv : ℕ → Bool} {st : State} {e : Expr} {v : ℕ}
    (h : e.evalOut w isPriv st = some v) : e.eval w st = some v := by
  induction e generalizing v with
  | const _ => exact h
  | reg _ => exact h
  | load a ih =>
    simp only [Expr.evalOut] at h
    cases ha : a.evalOut w isPriv st with
    | none => simp [ha] at h
    | some x =>
      simp only [ha] at h
      cases hp : isPriv x with
      | true => simp [hp] at h
      | false =>
        simp only [hp, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
        rw [Expr.eval, ih ha]; simp [h]
  | bin op a b iha ihb =>
    simp only [Expr.evalOut] at h
    cases ha : a.evalOut w isPriv st with
    | none => simp [ha] at h
    | some x =>
      cases hb : b.evalOut w isPriv st with
      | none => simp [ha, hb] at h
      | some y =>
        simp only [ha, hb] at h
        rw [Expr.eval, iha ha, ihb hb]; exact h

theorem evalArgsOut_eq_evalArgs {w : ℕ} {isPriv : ℕ → Bool} {st : State} {args : List Expr}
    {vs : List ℕ} (h : evalArgsOut w isPriv st args = some vs) : evalArgs w st args = some vs := by
  induction args generalizing vs with
  | nil => exact h
  | cons e es ih =>
    simp only [evalArgsOut] at h
    cases he : e.evalOut w isPriv st with
    | none => simp [he] at h
    | some v =>
      cases hes : evalArgsOut w isPriv st es with
      | none => simp [he, hes] at h
      | some vs' =>
        simp only [he, hes] at h
        rw [evalArgs, Expr.evalOut_eq_eval he, ih hes]; exact h

theorem Expr.evalOut_lt {w : ℕ} {isPriv : ℕ → Bool} {st : State} {e : Expr} {v : ℕ}
    (hregs : ∀ r, st.regs r < 2 ^ w) (hmem : ∀ a, st.mem a < 2 ^ w)
    (he : e.evalOut w isPriv st = some v) : v < 2 ^ w :=
  Expr.eval_lt hregs hmem (Expr.evalOut_eq_eval he)

theorem evalArgsOut_lt {w : ℕ} {isPriv : ℕ → Bool} {st : State} {args : List Expr} {vs : List ℕ}
    (hregs : ∀ r, st.regs r < 2 ^ w) (hmem : ∀ a, st.mem a < 2 ^ w)
    (hargs : evalArgsOut w isPriv st args = some vs) : ∀ v ∈ vs, v < 2 ^ w :=
  evalArgs_lt hregs hmem (evalArgsOut_eq_evalArgs hargs)

theorem Expr.evalOut_with_pos (w : ℕ) (isPriv : ℕ → Bool) (st : State) (q : ℕ) (e : Expr) :
    e.evalOut w isPriv { st with pos := q } = e.evalOut w isPriv st := by
  induction e with
  | const _ => rfl
  | reg _ => rfl
  | load a ih => simp [Expr.evalOut, ih]
  | bin _ a b iha ihb => simp [Expr.evalOut, iha, ihb]

theorem evalArgsOut_with_pos (w : ℕ) (isPriv : ℕ → Bool) (st : State) (q : ℕ) (args : List Expr) :
    evalArgsOut w isPriv { st with pos := q } args = evalArgsOut w isPriv st args := by
  induction args with
  | nil => rfl
  | cons e es ih => simp [evalArgsOut, Expr.evalOut_with_pos, ih]

/-! ### Oracle execution semantics -/

/-- Run statement `s` of program `p` under oracle `O`, from state `st` and oracle state `ds`, at
word size `w` and with random bits `ω`. Calls to an oracle procedure `f` (`O.call f = some fn`)
are answered by `fn ds vs` at cost `argsSize args + 1`; all other statements run as in `exec`,
guarding non-oracle loads and stores against `O.isPriv`. -/
def execO {σ : Type} (O : Oracle σ) (w : ℕ) (p : Program) (ω : ℕ → Bool) :
    ℕ → Stmt → State → σ → Option (Outcome × State × σ × ℕ)
  | 0, _, _, _ => none
  | fuel + 1, s, st, ds =>
    match s with
    | .nop => some (.normal, st, ds, 1)
    | .assign r e =>
      match e.evalOut w O.isPriv st with
      | none => none
      | some v => some (.normal, { st with regs := Function.update st.regs r v }, ds, e.size + 1)
    | .store a e =>
      match a.evalOut w O.isPriv st, e.evalOut w O.isPriv st with
      | some x, some v =>
        if O.isPriv x then none
        else some (.normal, { st with mem := Function.update st.mem x v }, ds, a.size + e.size + 1)
      | _, _ => none
    | .rand r =>
      some (.normal,
        { st with regs := Function.update st.regs r (readWord ω st.pos w), pos := st.pos + w },
        ds, 1)
    | .seq s t =>
      match execO O w p ω fuel s st ds with
      | none => none
      | some (.returned v, st', ds', c) => some (.returned v, st', ds', c + 1)
      | some (.normal, st', ds', c) =>
        match execO O w p ω fuel t st' ds' with
        | none => none
        | some (o, st'', ds'', c') => some (o, st'', ds'', c + c' + 1)
    | .cond e s t =>
      match e.evalOut w O.isPriv st with
      | none => none
      | some v =>
        match execO O w p ω fuel (if v = 0 then t else s) st ds with
        | none => none
        | some (o, st', ds', c) => some (o, st', ds', e.size + c + 1)
    | .loop e body =>
      match e.evalOut w O.isPriv st with
      | none => none
      | some v =>
        if v = 0 then some (.normal, st, ds, e.size + 1) else
        match execO O w p ω fuel body st ds with
        | none => none
        | some (.returned u, st', ds', c) => some (.returned u, st', ds', e.size + c + 1)
        | some (.normal, st', ds', c) =>
          match execO O w p ω fuel (.loop e body) st' ds' with
          | none => none
          | some (o, st'', ds'', c') => some (o, st'', ds'', e.size + c + c' + 1)
    | .call r f args =>
      match evalArgsOut w O.isPriv st args with
      | none => none
      | some vs =>
        match O.call f with
        | some fn =>
          match fn ds vs with
          | none => none
          | some (u, ds') =>
            if u < 2 ^ w then
              some (.normal, { st with regs := Function.update st.regs r u }, ds',
                argsSize args + 1)
            else none
        | none =>
          match p.procs[f]? with
          | none => none
          | some body =>
            match execO O w p ω fuel body { st with regs := fun i => vs.getD i 0 } ds with
            | none => none
            | some (o, st', ds', c) =>
              some (.normal, { st' with regs := Function.update st.regs r o.value }, ds',
                argsSize args + c + 1)
    | .ret e =>
      match e.evalOut w O.isPriv st with
      | none => none
      | some v => some (.returned v, st, ds, e.size + 1)

/-- Big-step oracle execution: statement `s` started in `(st, ds)` ends in `(o, st', ds')` at
cost `c`. -/
def RunsO {σ : Type} (O : Oracle σ) (w : ℕ) (p : Program) (ω : ℕ → Bool) (s : Stmt)
    (st : State) (ds : σ) (o : Outcome) (st' : State) (ds' : σ) (c : ℕ) : Prop :=
  ∃ fuel, execO O w p ω fuel s st ds = some (o, st', ds', c)

/-- Run program `p` on `input` under oracle `O` starting from oracle state `ds₀`, returning the
output list, final oracle state, and cost (requiring output cells to lie outside `O.isPriv`). -/
def runO {σ : Type} (O : Oracle σ) (w : ℕ) (p : Program) (ds₀ : σ) (ω : ℕ → Bool)
    (input : List ℕ) (fuel : ℕ) : Option (List ℕ × σ × ℕ) :=
  match execO O w p ω fuel (.call 0 0 [.const input.length])
      { mem := initMem input, regs := fun _ => 0, pos := 0 } ds₀ with
  | none => none
  | some (_, st, ds', c) =>
    if (List.range (st.regs 0)).all (fun i => !O.isPriv i) then
      some ((List.range (st.regs 0)).map st.mem, ds', c)
    else none

/-- Whole-program oracle run predicate. -/
def RunsToO {σ : Type} (O : Oracle σ) (w : ℕ) (p : Program) (ds₀ : σ) (input : List ℕ)
    (ω : ℕ → Bool) (out : List ℕ) (ds' : σ) (cost : ℕ) : Prop :=
  ∃ fuel, runO O w p ds₀ ω input fuel = some (out, ds', cost)

/-- One procedure call under oracle `O` (either an oracle step at body cost `0`, or running
`p.procs[f]?`). -/
def RunsCallO {σ : Type} (O : Oracle σ) (w : ℕ) (p : Program) (ω : ℕ → Bool)
    (f : ℕ) (vs : List ℕ) (mem : ℕ → ℕ) (pos : ℕ) (ds : σ)
    (u : ℕ) (mem' : ℕ → ℕ) (pos' : ℕ) (ds' : σ) (k : ℕ) : Prop :=
  match O.call f with
  | some fn => fn ds vs = some (u, ds') ∧ u < 2 ^ w ∧ mem' = mem ∧ pos' = pos ∧ k = 0
  | none => ∃ body o st', p.procs[f]? = some body ∧
      RunsO O w p ω body (startState vs mem pos) ds o st' ds' k ∧
      u = o.value ∧ mem' = st'.mem ∧ pos' = st'.pos

/-! ### Equivalence with `exec` when there is no oracle -/

/-- With `Oracle.none`, `execO` coincides identically with `exec`. -/
theorem execO_none (w : ℕ) (p : Program) (ω : ℕ → Bool) (fuel : ℕ) (s : Stmt) (st : State) :
    execO Oracle.none w p ω fuel s st () =
      (exec w p ω fuel s st).map fun (o, st', c) => (o, st', (), c) := by
  induction fuel generalizing s st with
  | zero => rfl
  | succ fuel ih =>
    cases s with
    | nop => rfl
    | assign r e =>
      simp only [execO, exec, Oracle.none_isPriv, Expr.evalOut_false]
      cases e.eval w st <;> rfl
    | store a e =>
      simp only [execO, exec, Oracle.none_isPriv, Expr.evalOut_false]
      cases a.eval w st <;> cases e.eval w st <;> rfl
    | rand r => rfl
    | seq s t =>
      simp only [execO, exec, ih s st]
      cases hs : exec w p ω fuel s st with
      | none => rfl
      | some res₁ =>
        rcases res₁ with ⟨o₁, st₁, c₁⟩
        cases o₁ with
        | returned v => rfl
        | normal =>
          simp only [Option.map_some, ih t st₁]
          cases exec w p ω fuel t st₁ <;> rfl
    | cond e s t =>
      simp only [execO, exec, Oracle.none_isPriv, Expr.evalOut_false]
      cases he : e.eval w st with
      | none => rfl
      | some v =>
        dsimp only
        rw [ih (if v = 0 then t else s) st]
        cases exec w p ω fuel (if v = 0 then t else s) st <;> rfl
    | loop e body =>
      simp only [execO, exec, Oracle.none_isPriv, Expr.evalOut_false]
      cases he : e.eval w st with
      | none => rfl
      | some v =>
        dsimp only
        by_cases hv : v = 0
        · simp [hv]
        · simp only [hv, ↓reduceIte]
          rw [ih body st]
          cases hb : exec w p ω fuel body st with
          | none => rfl
          | some res₁ =>
            rcases res₁ with ⟨o₁, st₁, c₁⟩
            cases o₁ with
            | returned u => rfl
            | normal =>
              simp only [Option.map_some]
              rw [ih (.loop e body) st₁]
              cases exec w p ω fuel (.loop e body) st₁ <;> rfl
    | call r f args =>
      simp only [execO, exec, Oracle.none_isPriv, Oracle.none_call, evalArgsOut_false]
      cases evalArgs w st args with
      | none => rfl
      | some vs =>
        cases p.procs[f]? with
        | none => rfl
        | some body =>
          dsimp only
          rw [ih body { st with regs := fun i => vs.getD i 0 }]
          cases exec w p ω fuel body { st with regs := fun i => vs.getD i 0 } with
          | none => rfl
          | some res =>
            rcases res with ⟨o₁, st₁, c₁⟩
            cases o₁ <;> rfl
    | ret e =>
      simp only [execO, exec, Oracle.none_isPriv, Expr.evalOut_false]
      cases e.eval w st <;> rfl

/-- With `Oracle.none`, `RunsO` is equivalent to `Runs`. -/
theorem runsO_none_iff {w : ℕ} {p : Program} {ω : ℕ → Bool} {s : Stmt} {st : State}
    {o : Outcome} {st' : State} {c : ℕ} :
    RunsO Oracle.none w p ω s st () o st' () c ↔ Runs w p ω s st o st' c := by
  simp only [RunsO, Runs, execO_none, Option.map_eq_some_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨fuel, ⟨o₁, st₁, c₁⟩, h, rfl, rfl, -, rfl⟩
    exact ⟨fuel, h⟩
  · rintro ⟨fuel, h⟩
    exact ⟨fuel, (o, st', c), h, rfl, rfl, trivial, rfl⟩

/-- With `Oracle.none`, `runO` coincides with `run`. -/
theorem runO_none (w : ℕ) (p : Program) (ω : ℕ → Bool) (input : List ℕ) (fuel : ℕ) :
    runO Oracle.none w p () ω input fuel =
      (run w p ω input fuel).map fun (out, c) => (out, (), c) := by
  unfold runO run
  rw [execO_none]
  cases exec w p ω fuel (.call 0 0 [.const input.length])
      { mem := initMem input, regs := fun _ => 0, pos := 0 } with
  | none => rfl
  | some res =>
    rcases res with ⟨o, st, c⟩
    simp [Oracle.none]

/-- With `Oracle.none`, `RunsToO` is equivalent to `RunsTo`. -/
theorem runsToO_none_iff {w : ℕ} {p : Program} {input : List ℕ} {ω : ℕ → Bool}
    {out : List ℕ} {cost : ℕ} :
    RunsToO Oracle.none w p () input ω out () cost ↔ RunsTo w p input ω out cost := by
  simp only [RunsToO, RunsTo, runO_none, Option.map_eq_some_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨fuel, ⟨out₁, c₁⟩, h, rfl, -, rfl⟩
    exact ⟨fuel, h⟩
  · rintro ⟨fuel, h⟩
    exact ⟨fuel, (out, cost), h, rfl, trivial, rfl⟩

end WordRAM
