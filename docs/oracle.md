# Design Note: Oracle Procedures in WordRAM

This note describes the design for oracle procedures in `WordRAM`: an operational semantics
parameterized by an oracle (`WordRAM/Oracle.lean`), a matching separation logic and symbolic
executor (`WordRAM/Sep/Oracle*.lean`), and oracle-parametric probability triples.

The model (`WordRAM/Model.lean`) does not change, and all existing judgments (`Runs`, `Tri`,
`Meets`, `TriP`, `MeetsP`, `SE`) keep their definitions and proofs unchanged.

## 1. Purpose

Randomized algorithms often rely on a randomized dynamic dictionary (such as a hashmap with
restarts) whose operations run in `O(1)` time with high probability. The standard conditioning
argument (as in `HashCond.combine`) splits the proof into two parts:

1. Analyze the algorithm in an **oracle semantics**, where every call to a dictionary procedure
   is answered deterministically by a pure abstract specification at cost `argsSize args + 1`,
   and the algorithm never accesses the dictionary's private memory region `isPriv`.
2. Analyze the real dictionary procedures on any fixed valid sequence of operations `ops` drawn
   by the algorithm, using an independent stream of random bits.

To prove the algorithm part with WordRAM's separation logic and symbolic executor, the logic and
its tactics must support oracle procedures directly.

## 2. Where the Oracle's State Lives

There are two natural choices for storing the oracle's state:

* **Option A (Memory-encoded oracle):** The oracle acts on a private memory region `isPriv` inside
  `State.mem : ℕ → ℕ`, encoding the dictionary's contents as `w`-bit words in those cells so that
  the dictionary's state is an ordinary heap assertion `Assn`.
* **Option B (Abstract state threaded beside `State`):** The oracle carries an abstract state
  `ds : σ` of any Lean type `σ` threaded alongside `State`, plus an optional predicate
  `isPriv : ℕ → Bool` (defaulting to `fun _ => false`) of private addresses forbidden to
  non-oracle loads and stores.

We choose **Option B** for five reasons:

1. **Direct match with `HashCond.combine` and operation logging.**
   Conditioning on the hashmap event requires both an abstract dictionary state `ds` and an
   operation log `ops : List (ℕ × List ℕ)` (including multi-session bounds such as summing
   capacities across resets). Under Option A, `isPriv` has only `O(m)` `w`-bit cells and is
   zeroed between sessions, so it cannot hold a log of `O(m log n)` operations or cross-session
   totals. Under Option B, `σ` can be `σ_dict × List (ℕ × List ℕ)` directly (via
   `Oracle.withLog`), so `ValidOps ops` can be stated and proved inside the separation logic
   postcondition.
2. **No encoding overhead in algorithm proofs.**
   Under Option B, `σ` is an ordinary mathematical type (for example `ℕ → Option ℕ` or
   `ℕ × ℕ → Option ℕ`). Proving that a lookup returns what was inserted is `Function.update_self`,
   with no word-level encoding or decoding of a table in memory.
3. **No `isPriv` side conditions on ordinary loads and stores.**
   For `HashCond.combine` to be sound, non-oracle loads and stores must stay outside `isPriv`:
   otherwise a program could read a cell in `isPriv` before and after a dictionary call and
   branch on whether the real dictionary modified it. Under Option B, the oracle state lives
   outside `Heap`, so every owned heap cell is non-private (`Heap.AddrOkO isPriv w h`: every
   owned address satisfies `a < 2 ^ w ∧ isPriv a = false`). Thus every load (`EvalsToO.load`)
   and store (`OTri.store`) gets `isPriv x = false` automatically from owning the cell, with zero
   extra proof obligations for the user. Under Option A, `Heap` must own both public cells and
   private oracle cells, so `AddrOk` cannot exclude `isPriv` and every load/store would need an
   explicit `isPriv x = false` side condition.
4. **The assertion layer `Assn` stays unchanged.**
   By passing `ds : σ` alongside `Regs` in triples (`P : Regs → σ → Assn`,
   `Q : Outcome → Regs → σ → Assn`) and specifications (`OSpec σ α`), `Heap`, `Assn`, all memory
   layouts (`Assn.list`, `Assn.free`, `Assn.tank`, `Assn.record`, …), `WordFact`, `CellAt`,
   `Affine`, and `sep_entail` remain completely unchanged.
5. **Clean specialization to `exec` and transfer of existing proofs.**
   With `Oracle.none : Oracle Unit := ⟨fun _ => false, fun _ => none⟩`, `execO Oracle.none` is
   identical to `exec`.

## 3. Semantics and the Role of `isPriv`

```lean
structure Oracle (σ : Type) where
  isPriv : ℕ → Bool := fun _ => false
  call : ℕ → Option (σ → List ℕ → Option (ℕ × σ))
```

In `execO O w p ω fuel s st ds`:

* Expressions evaluate via `Expr.evalOut w O.isPriv st e`, which fails (`none`) if a `.load`
  reads an address `x` with `O.isPriv x = true`. Similarly `.store` fails if `O.isPriv x = true`.
  When `O.isPriv = fun _ => false`, `evalOut` is identically `Expr.eval`.
* A call `.call r f args` evaluates `args` to `vs`. If `O.call f = some fn`, it runs `fn ds vs`;
  when this returns `some (u, ds')` with `u < 2 ^ w`, the call finishes normally with `u` in
  register `r`, new oracle state `ds'`, unchanged memory and random position, and cost
  `argsSize args + 1`. Checking `u < 2 ^ w` guarantees `RunsO.wordsOk` unconditionally for every
  oracle. If `O.call f = none`, the call runs `p.procs[f]?` as in `exec`.
* Every other statement runs identically to `exec`, threading `ds` unchanged.

### Transfer of non-oracle procedures

Two transfer theorems connect non-oracle procedures to oracle proofs:

* **From existing `Meets` / `MeetsP` (when `O.isPriv = fun _ => false`):**
  If a procedure `f` and every procedure it can reach have `O.call g = none`, then `RunsO O`
  agrees identically with `Runs` (keeping `ds` unchanged). Hence every existing `Meets w p f S`
  (and `MeetsP w p f S δ`) transfers directly to `OMeets O w p f (S.toOSpec σ)` (and `OMeetsP`).
* **Between any two oracles with the same `isPriv`:**
  If `O₁.isPriv = O₂.isPriv` and `f` never reaches any index where `O₁.call g` or `O₂.call g` is
  `some`, then `RunsO O₁` and `RunsO O₂` agree identically, so `OMeets O₁` transfers to `OMeets O₂`
  (in particular from `Oracle.priv isPriv` to any dictionary oracle with `O.isPriv = isPriv`).

Note why `O.isPriv = fun _ => false` is necessary for transferring an arbitrary existing `Meets`
proof: the statement `x := mem[priv]; ret 0` satisfies `Meets` (for `priv < 2 ^ w`, since `exec`
allows reading unowned cells) yet fails `evalOut` whenever `isPriv priv = true`.

## 4. Specifications, Triples, Probability, and Tactics

* **`OSpec σ α`** has `pre : α → List ℕ → σ → Assn` and
  `post : α → List ℕ → σ → ℕ → σ → Assn` (receiving the pre-call oracle state `ds₀`, return value
  `v`, and post-call oracle state `ds₁`). Passing `ds₀` to `post` avoids duplicating `ds₀` inside
  `α` and lets `Spec.toOSpec (S : Spec α) σ` keep the exact same named-value type `α`.
* **`OTri O w p P s Q`** and **`OMeets O w p f S`** mirror `Tri` and `Meets`. For an oracle index
  `O.call f = some fn`, `OMeets.of_oracle` and `OMeets.of_oracle_pure` turn a pure contract on
  `fn` directly into `OMeets O w p f S` at zero body cost (so each call costs `argsSize args + 1`).
* **`OEndsOk`, `OTriAt`, `OTriP`, `OMeetsP`** mirror `WordRAM/Sep/Prob*.lean`, including
  measurability (`measurableSet_exists_runsO`), `OTriP.seq`, `OTriP.cond`, `OTriP.loop_nat`,
  `OTriP.rand_seq`, `OTriP.call`, and the entry theorems `runsToO_of_omeets_entry` and
  `runsToO_of_omeetsP_entry`.
* **`OSE` and `OSInv`** mirror `SE` and `SInv` with an explicit oracle state `ds : σ`. The
  existing tactics (`sep_enter`, `sep_step`, `sep_run`, `sep_for`, `sep_while`, `sep_apply`,
  `sep_norm`, `sep_words`) recognize both `SE`/`Meets` and `OSE`/`OMeets`, leaving non-oracle
  proofs untouched.
