# Guide

How to state and prove things with the library. The model and what the library is for are in
`README.md`. Every code block here is copied from `WordRAM/Sep/GuideExamples.lean`, which is
compiled with the library.

## The first layer

| File | Contents |
| --- | --- |
| `WordRAM/Model.lean` | the model: `Expr`, `Stmt`, `Program`, `exec`, `run`, `RunsTo`, `wordSize`, `coins` |
| `WordRAM/Contract.lean` | `Contract`, `MeetsContract` (for every outcome of the random bits), `MeetsProbContract` (with a failure probability), `Program.HasAt` for programs assembled from modules |
| `WordRAM/Exec.lean`, `Expr.lean`, `Memory.lean` | execution lemmas, expression evaluation, memory layouts (`ListAt`, `ZeroFrom`) |
| `WordRAM/Logic.lean` | `Triple`, a Hoare triple with a cost bound; rules for every statement, counter and measure loops (`forRange`, `forUp`, `Triple.loop_measure`), and the bridges `meetsContract_of_triple` and `meetsContract_of_runs`. Its header is a guide to proving a procedure. |
| `WordRAM/Entry.lean` | from procedure `0` to `RunsTo` (`runsTo_of_entry`), the initial memory, and what fits in a word at `wordSize c input` |
| `WordRAM/Tactic.lean` | symbolic execution: `wram_step` and `wram_run` step through a body (expressions, overflow side conditions, branches, calls by contract), `wram_cost` closes the cost inequality; `meetsContract_of_rec` for recursive procedures |
| `WordRAM/DataStructure.lean` | data structures: an abstract state, a hidden representation in memory with a footprint and a potential, and calls in the heap discipline with amortized bounds (`DataStructure`, `DSRep.Implements`) |
| `WordRAM/Layout.lean` | length-prefixed lists, tables, and `heapContract` for procedures that allocate |
| `WordRAM/CopyWords.lean` | a verified procedure that copies a block of memory |
| `WordRAM/LinkDefs.lean`, `Link.lean` | `runner Q c b`: run a whole program `Q`, proved on its own, as a procedure of a larger program (`runner_spec`) |
| `WordRAM/Coins.lean`, `CoinsFresh.lean` | random words are uniform and independent under `coins` |
| `WordRAM/ProbRuns.lean`, `Prob.lean` | `ProbTriple`, a Hoare triple with a failure probability, and rules for sequencing and calls |
| `WordRAM/ProbBridge.lean` | the law of a program's results as a Mathlib `PMF` (`SubLaw`, `ExactSubLaw`) |

A procedure is specified by a contract and proved with the logic. For example,
`WordRAM/CopyWords.lean` proves `copyWords_meetsContract`, used here as

```lean
example {w : ℕ} {p : Program} {b : ℕ} (hp : p.HasAt b [copyWords]) :
    MeetsContract w p b (copyWordsContract w) :=
  copyWords_meetsContract hp
```

This holds in every program `p` that has `copyWords` at procedure `b`. Theorems about modules
are stated this way, so that a program can be assembled from modules proved separately.

## The second layer

### What it is for

Large proofs built on the first layer spent about two thirds of their lines on proofs at the
level of the machine, while the program texts were small. The lines went to the same kinds of work again and again: stepping through code with
registers named by numbers, facts that a call left other cells unchanged, specifications that must
name a mathematical object that is not in memory, cost arithmetic with explicit constants,
side conditions `x < 2 ^ w`, and small procedures written many times.

The second layer gives general tools for this work.

* **Owned memory.** An assertion owns some memory cells and some time credits. A triple says
  what a statement does to what it owns, and everything else is unchanged by the definition of
  the triple. So "this call left those cells unchanged" is never proved by hand: it is the frame
  rule.
* **Credits for time.** One credit pays for one step. The cost of a procedure is the credits in
  its precondition, and an amortized bound is a potential held as credits inside the assertion of
  a data structure. Credits are integers, so paying `k` steps is a rewrite, and one inequality at
  the end of a proof shows that no debt is left.
* **Specifications with named values.** A `Spec α` may name a value `x : α` that is not in
  memory, such as the list that an array holds or the graph that adjacency arrays hold.
* **A symbolic executor.** Tactics step through a procedure written with named variables, find
  the owned cell of each load and store, prove most side conditions, call procedures through
  their specifications, and leave a few goals about values.
* **Costs up to a constant.** A statement gives the shape of a cost, such as `n + 1`, and not the
  constant, which changes whenever the code changes.

### Why it adds nothing to trust

`WordRAM/Model.lean` is the same file as in the first layer. Every notion of the second layer is
a definition, and every rule is a theorem. The triple `Tri w p P s Q` is defined by `Runs`, which
is the `exec` function of the model run with some fuel. The rules of the logic are theorems about
`Runs`, and the entry theorems (`runsTo_of_meets_entry`, `runsTo_of_meetsP_entry`) end in
`RunsTo` of the model. The tactics only build terms from these theorems, and Lean's kernel checks
the terms. There is no `sorry`, `admit`, `native_decide` or new `axiom`. Every declaration uses
only the axioms `propext`, `Classical.choice` and `Quot.sound`.

### Where things are

| Topic | Files | Main names |
| --- | --- | --- |
| assertions | `Sep/Heap.lean`, `Sep/Assn.lean` | `Assn`, `a ↦ v`, `$ z`, `⌜φ⌝`, `*`, `gc` (with `open WordRAM.Sep`) |
| the triple and its rules | `Sep/Tri.lean`, `Sep/Eval.lean`, `Sep/Rules.lean` | `Tri`, `Tri.frame`, `Tri.conseq`, a rule for each statement, `Tri.loop` |
| procedures | `Sep/Spec.lean` | `Spec`, `Meets`, `Tri.call`, `meets_of_below` (recursion) |
| to the model | `Sep/Adequacy.lean`, `Sep/Entry.lean` | `Tri.runs`, `entrySpec`, `runsTo_of_meets_entry` |
| layouts | `Sep/Layout.lean`, `Sep/Layouts.lean`, `Sep/Record.lean` | `Assn.list`, `Assn.free`, `Assn.tank`, `Assn.cells`, `Assn.table`, `Assn.block`, `Assn.seq`, `Assn.vec`, `Assn.record` |
| costs up to a constant | `Cost/Dominated.lean`, `Sep/CostSpec.lean` | `Dominated`, `Spec.withCost`, `MeetsO` |
| word-size bounds | `Fit.lean` | `wram_fit` |
| probability | `Sep/Prob.lean`, `Sep/ProbLoop.lean`, `Sep/ProbSpec.lean` | `TriP`, `MeetsP`, `runsTo_of_meetsP_entry` |
| bridges to the first layer | `Sep/Bridge.lean`, `Sep/BridgeHeap.lean`, `Sep/BridgeDS.lean`, `Sep/BridgeRunner.lean`, `Sep/HighMem.lean` | see [the bridges](#old-and-new-proofs-together) |
| the executor | `Sep/Exec.lean`, `Sep/ExecLoop.lean`, `Sep/ExecLoopAny.lean`, `Sep/EntailRules.lean` (its rules); `Sep/Tactic*.lean`, `Sep/Entail.lean` (the tactics) | `SE`, `SInv`; the guide is the header of `Sep/Tactic.lean` |
| programs with names | `Syntax.lean` | `wram_def` |
| modules and linking | `Module.lean`, `ModuleExample.lean` | `Module`, `link`, `linkIndex`, `Module.Placed`, `link_placed`, `link_hasAt` |
| standard library | `Std/` | see [the table](#the-standard-library) |
| wide words | `Wide/` | `wide_wordSize`, `slowdown_le` |
| linear space | `Space.lean`, `Derec/` | `linearWordSize`, `Program.IsNonRecursive`, `RunsToD`, `derec_runsToD`, `guarded`, `Program.IsGuarded`, `derec_linear` |
| examples and tests | `Sep/GuideExamples.lean`, `Sep/Examples.lean`, `Sep/LayoutsExamples.lean`, `Sep/BridgeExamples.lean`, `Sep/CostSpecExamples.lean`, `Sep/ProbExamples.lean`, `Sep/ExecTests*.lean`, `Std/ExecTests4.lean` | |

All paths are under `WordRAM/`.

## A complete example

This section goes from a program text to a statement about `RunsTo`. The code is in
`WordRAM/Sep/GuideExamples.lean`, which imports

```lean
public import WordRAM.Sep.Tactic
public import WordRAM.Sep.Entry
public import WordRAM.Std.ListFacts
public import WordRAM.Syntax
public import WordRAM.Module
public import WordRAM.CopyWords
```

and opens `WordRAM`, `WordRAM.Sep` (for the notation of assertions) and `WordRAM.Std` (for two
lemmas on lists). Its definitions are in an `@[expose] public section`, so that a proof in another
file can unfold the bodies and the specifications.

### A procedure, its specification and its proof

The procedure `parity` replaces each word of a list in memory by its lowest bit. It is written
with `wram_def`, which gives the variables registers (parameters first) and expands to a plain
`Stmt` term.

The specification names the list `xs` that is in memory. Its pre says what the arguments are,
owns the list at `a`, and holds the credits that pay for the run. Its post says what the procedure
returns and owns the new list. The cells that the pre does not own are not mentioned at all: the
frame rule keeps them.

The proof enters the body, gives the invariant of the loop, and runs the statements. The
invariant is a record: the registers at the top of turn `i`, a fact, the credits left, and the
owned atoms. The control of `for i in 0 .. n` costs `9` credits per turn and `8` once, and the
store costs `10`, so the pre holds `19 * n + 10` credits and the invariant keeps `10` for each
turn left. What stays for the user is one equation of lists in the body of the loop.

```lean
/-- Replace each of the `n` words from `a` on by its lowest bit, and return `n`. -/
wram_def parity (a, n) {
  for i in 0 .. n {
    mem[a + i] := mem[a + i] % 2
  }
  return n
}

/-- The named value is the list `xs` at `a`. The pre owns the list and holds `19 * n + 10`
credits, for `n` the length of `xs`. The post owns the list of the lowest bits. -/
def paritySpec : Spec (List ℕ) where
  pre xs args := ⨆ a, ⌜args = [a, xs.length]⌝ * Assn.list a xs * $ (19 * xs.length + 10)
  post xs args v := ⨆ a, ⌜args = [a, xs.length] ∧ v = xs.length⌝ *
    Assn.list a (xs.map (· % 2))

theorem parity_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 2 < 2 ^ w)
    (hp : p.procs[f]? = some parity) : Meets w p f paritySpec := by
  sep_enter xs
  -- After `i` turns the first `i` cells hold their lowest bits. The invariant keeps 10 credits
  -- for each turn left (the body) and 2 for the `return`.
  sep_for fun i => ⟨[a, xs.length, i], i ≤ xs.length, 10 * (xs.length - i) + 2,
    [Assn.list a ((xs.map (· % 2)).take i ++ xs.drop i)]⟩
  · sep_run
    rw [getElem_take_append_drop (by simpa using hhi) (by simp)]
    exact set_take_append_drop (by simpa using hhi) (by simp) (by simp)
  · sep_run
```

`Meets w p f paritySpec` holds in every program `p` that has `parity` at index `f`. The
hypothesis `2 < 2 ^ w` is there because the constant `2` of `% 2` must be a word.

### The whole program, and the statement about the model

The entry point calls `parity` on the input. It names the procedure by a Lean parameter `par`,
and the module gives that parameter from the index function of the linker. `link` puts the modules
one after another and chooses all indices. `prog_parity` gets the place of `parity` from the
general theorem `link_placed`, so no proof unfolds the linked program.

`entrySpec w T Good` is the specification of procedure `0` of a whole program: the input list is
at address `0`, every other cell below `2 ^ w` is owned and zero, `T input` credits are held, and
at the end the output list is at `0`, its length is returned, and it satisfies `Good`.
`runsTo_of_meets_entry` turns it into `RunsTo`, with `2` more steps for the call of procedure
`0`.

```lean
/-- The entry point: `parity (0, n)` on the input, then return `n`, the output length. -/
wram_def mainBody (par : ℕ) (n) {
  r := par(0, n)
  return n
}

/-- The module of the entry point. Its body names `parity` by the index function `idx`. -/
def mainMod : Module String := ⟨[("main", fun idx => mainBody (idx "parity"))]⟩

/-- The module of `parity`. -/
def parityMod : Module String := ⟨[("parity", fun _ => parity)]⟩

/-- The modules, in order. `"main"` comes first, so it is procedure `0`. -/
def mods : List (Module String) := [mainMod, parityMod]

/-- The linked program. -/
def prog : Program := link mods

/-- `"main"` is procedure `0`. -/
theorem prog_main : prog.procs[0]? = some (mainBody (linkIndex mods "parity")) :=
  (link_hasAt [] [parityMod] mainMod).head

/-- `parity` is at the index that the linker gave to its name. -/
theorem prog_parity : prog.procs[linkIndex mods "parity"]? = some parity :=
  (link_placed (nodup_of_check (by decide)) (by unfold mods; wram_module_mem) :
    parityMod.Placed prog (linkIndex mods)).get (List.mem_cons_self ..)

/-- What the output of the whole program is. -/
def Good (input out : List ℕ) : Prop := out = input.map (· % 2)

/-- Procedure `0` meets the specification of a whole program. -/
theorem main_meets {w : ℕ} (hw : 2 < 2 ^ w) :
    Meets w prog 0 (entrySpec w (fun input => 19 * input.length + 16) Good) := by
  have hpar := parity_meets hw prog_parity
  have hp := prog_main
  sep_enter input
  sep_run

/-- **The statement about the model.** On every input of words whose length is a word, `prog`
halts with the lowest bit of each input word as its output, in at most `19 * n + 18` steps. -/
theorem prog_runsTo {w : ℕ} (hw : 2 < 2 ^ w) {input : List ℕ} (hlen : input.length < 2 ^ w)
    (hwords : ∀ x ∈ input, x < 2 ^ w) (ω : ℕ → Bool) :
    ∃ cost, RunsTo w prog input ω (input.map (· % 2)) cost ∧
      cost ≤ 19 * input.length + 18 := by
  obtain ⟨out, cost, hrun, hgood, hcost⟩ :=
    runsTo_of_meets_entry (main_meets hw) hlen hwords ω
  rw [hgood] at hrun
  exact ⟨cost, hrun, by wr_omega⟩

/-- The same at the word size of the model, `wordSize c input`, for any constant `c ≥ 1`. -/
theorem prog_runsTo_wordSize {c : ℕ} (hc : 1 ≤ c) (input : List ℕ) (ω : ℕ → Bool) :
    ∃ cost, RunsTo (wordSize c input) prog input ω (input.map (· % 2)) cost ∧
      cost ≤ 19 * input.length + 18 := by
  have h2 : 2 < 2 ^ wordSize c input :=
    lt_of_le_of_lt (le_trans (by wr_omega) (Nat.le_self_pow (by wr_omega) _))
      (pow_lt_two_pow_wordSize hc input)
  exact prog_runsTo h2 (length_lt_two_pow_wordSize hc input)
    (fun _ hx => lt_two_pow_wordSize_of_mem hc hx) ω
```

In `main_meets`, `sep_run` finds `hpar` in the context and uses it for the call. The pre of
`paritySpec` is matched against what the entry owns: the input list. The free cells after the
input are the frame. After the call, the post of `paritySpec` comes back as the new list, and the
end of the body is an entailment that `sep_run` proves: the output is the new list, and the
credits left are not negative.

## The tactics

The guide to these tactics is the header of `WordRAM/Sep/Tactic.lean`. Small tests of each of
them are in `WordRAM/Sep/ExecTests*.lean` and `WordRAM/Std/ExecTests4.lean`.

| Tactic | Goal | What it does |
| --- | --- | --- |
| `sep_enter pat` | `Meets w p f S` | finds `hp : p.procs[f]? = some body` in the context and gives the goal of the body: the registers by name, the credits, the owned atoms, the statement, the post. `pat` names the value of `S`; `with n₁ n₂ …` names the facts of the pre. |
| `sep_step` | goal of a body | runs one statement. A call `r := f(…)` uses a hypothesis `Meets w p f S'`; `from v` gives its named value by hand. |
| `sep_run` | goal of a body | runs `sep_step` until each goal is closed or starts with a loop. At the end of the body it runs `sep_entail`. |
| `sep_for J` | a goal that starts with `for i in lo .. hi` | the invariant `J : ℕ → SInv`; leaves the body and the code after the loop. `with pat` for temporary registers. |
| `sep_while I μ` | a goal that starts with `while e` | the invariant `I : α → SInv` and the measure `μ : α → ℕ`; `from a₀` gives the index at the entry, `with pat` names its parts. |
| `sep_entail` | `P ≤ R` of assertions | cancels atoms, finds the values of `⨆`, splits off facts, and throws away (into `gc`) what the right side does not name. Leaves the facts and the credit goal it cannot prove. |
| `sep_exists e₁, …` | `P ≤ R` | gives the first values of `⨆` on the right, then `sep_entail`. |
| `sep_frame` | `P ≤ Q * ?F` | finds the frame `?F`. |
| `sep_apply e` | goal of a body, or `P ≤ R` | uses a lemma `e : A ≤ B * gc`, `A ≤ B` or `A = B` on the atoms, such as a lemma that opens a node of a linked list. |
| `sep_norm` | goal of a body | puts the atoms in normal form. |
| `sep_words` | goal of a body | puts the facts that the registers and the owned values are words in the context. |
| `sep_omega` | arithmetic | `omega`, with the signs of quotients and powers of two, and `a * b = b * a`. |
| `sep_omega_prods` | arithmetic | `sep_omega`, with the signs of products, for credit goals. |
| `sep_update` | a goal with `Function.update f a v b` | rewrites it when `sep_omega` decides `b = a`. |
| `wram_fit` | `e < 2 ^ w`, `e ≤ T` | bounds a polynomial `e` by a budget fact such as `(N + 2) ^ 5 ≤ 2 ^ w` in the context. |
| `wram_dominated` | `Dominated f g`, `DominatedOn P f g` | proves a bound up to a constant, and leaves the pointwise goals it cannot close. |
| `wram_no_rand` | `Module.NoRand m`, `(link ms).IsDeterministic` | checks that bodies have no `rand`. |
| `wram_module_mem` | `m ∈ [m₁, …]` | for module constants, without unfolding them. |
| `wram_step`, `wram_run`, `wram_cost`, `eval_expr` | goals of the first layer | the executor of the first layer (`WordRAM/Tactic.lean`), unchanged. |

The second layer also provides faster versions of four standard tactics for large contexts:
`wr_omega` (shares proof terms, tries facts linked to the goal first, and at the end tries
hypotheses up to instances), `wr_linarith` and `wr_nlinarith` (try facts linked to the goal first,
then fall back to `linarith`/`nlinarith`), and `wr_set` (replaces occurrences directly instead of
running `rewrite ... at *`, falling back to `set` when needed). Importing WordRAM does not change
any standard tactic (`omega`, `linarith`, `nlinarith`, `set` keep their default behavior).

## The standard library

Each procedure is written with `wram_def` and proved with the executor. Each has two theorems:
`foo_meets` with the cost written out, and `foo_meetsO` with a cost up to a constant
(`MeetsO w p f fooSpec g`: some `K` gives the cost `K * g`). Each file ends with a module, and
one theorem gives all `MeetsO` of the module in every program that places it. The costs are for
lists of length `n` (and `n₁`, `n₂`), graphs of `n` vertices and `m` edges, and long numbers of
`k` limbs. A cost that names a callee is the cost of the callee plus the constant.

**Arrays** (`Std/Array.lean`, module `arrayMod`, theorem `arrayMod_meetsO`)

| Procedure | What it does | Cost | `O` |
| --- | --- | --- | --- |
| `copy (src, dst, n)` | copies a list over another one (owning both says that they do not overlap) | `17n + 10` | `n + 1` |
| `copyDown (src, dst, n)` | copies from the top down, for `src ≤ dst` with overlap | `20n + 10` | `n + 1` |
| `fill (a, n, v)` | writes `v` in each cell | `14n + 10` | `n + 1` |
| `equal (a, b, n)` | compares two lists | `21n + 10` | `n + 1` |
| `reverse (a, n)` | reverses in place | `21n + 20` | `n + 1` |
| `sum (a, n)` | the sum, when it is a word | `20n + 20` | `n + 1` |
| `argmax (a, n)` | the first index of a maximum, for `n > 0` | `30n + 30` | `n + 1` |
| `prefixSums (a, n)` | prefix sums in place | `22n + 15` | `n + 1` |
| `copySlice (src, i, dst, k, m)` | copies `m` cells from index `i` to index `k` of another list | `21m + 15` | `m + 1` |

**Search and bits** (`Std/Search.lean`, `Std/Bits.lean`, modules `searchMod`, `bitsMod`)

| Procedure | What it does | Cost | `O` |
| --- | --- | --- | --- |
| `find (a, n, key)` | the first index of `key`, or `n` | `20n + 20` | `n + 1` |
| `lowerBound (a, n, key)` | binary search in a sorted list: the first index whose value is at least `key` | `24 ⌈log₂ (n + 1)⌉ + 20` | `log₂ n + 1` |
| `bitLength (x)` | `Nat.size x`, the number of bits | `12 · size x + 10` | `size x + 1` |
| `log2 (x)`, `clog2 (x)` | `Nat.log 2 x`, `Nat.clog 2 x`, by one call of `bitLength` | callee `+ 7`, `+ 9` | `size x + 1` |

**Sorting** (`Std/Sort.lean`, `Std/SortRec.lean`, modules `sortMod`, `sortRecMod`; they call `copy`
and `copySlice`)

| Procedure | What it does | Cost | `O` |
| --- | --- | --- | --- |
| `merge (a, n₁, b, n₂, d)` | merges two lists, as `List.merge` | `43(n₁ + n₂) + 20` | `n₁ + n₂ + 1` |
| `msort (a, t, n)` | merge sort with a buffer at `t`; the result is `xs.mergeSort`, sorted, a permutation, stable | `msortCost` | `n ⌈log₂ n⌉ + n + 1` |
| `sort (a, n, h)` | takes the buffer from the tank at the heap pointer `h` and calls `msort` | callee `+ 10` | `n ⌈log₂ n⌉ + n + 1` |
| `dedup (a, n)` | removes adjacent repeats in place | `33n + 30` | `n + 1` |
| `mergeRec`, `msortRec`, `sortRec` | the same for records of width `m`, sorted by one key field, stable | see `SortRec.lean` | `(m + 1)(n₁ + n₂ + 1)` for `mergeRec`, `(m + 1)(n ⌈log₂ n⌉ + n + 1)` for the sorts |

**Stacks and queues** (`Std/Stack.lean`, module `stackMod`): `stackNew`, `stackPush`,
`stackPop`, `stackSize`, `queueNew`, `enqueue`, `dequeue`, `queueSize`, each of cost at most
`24`, that is `O(1)`.

**Union-find** (`Std/UnionFind.lean`, module `ufMod`): union by size, without path compression.
`ufInit` costs `25n + 20`, `ufFind` costs `15 log₂ n + 12`, and `ufUnion` costs twice its
`find` plus `67`, so `O(log n)`.

**Graphs** (`Std/Adjacency.lean`, `Std/Bfs.lean`, modules `adjMod`, `bfsMod`): `adjBuild` builds
adjacency arrays from a list of `m` edges in `94m + 30n + 120` steps (with `adjCount` and
`adjFill`). `bfs` writes the distance of each vertex from a source, or the mark `n` when the
source does not reach it, in `100n + 45m + 65` steps (with `bfsScan`).

**Long numbers** (`Std/Limbs*.lean`): lists of limbs, lowest first, in base `2 ^ b` with
`2b ≤ w`.

| Procedure | What it does | Cost |
| --- | --- | --- |
| `limbsAdd`, `limbsSub`, `limbsMulLimb` | add, subtract, multiply by one limb, with the carry | `50k + 30`, `60k + 30`, `50k + 30` |
| `limbsCmp`, `limbsEq`, `limbsIsZero` | compare, test equality, test for zero | `40k + 20`, `30k + 20`, `30k + 20` |
| `limbsOfWord`, `limbsTrunc` | a word as a long number, cut or pad to `k` limbs | `30k + 20` |
| `limbsAnd`, `limbsOr`, `limbsXor` | bitwise operations | `25k + 15` |
| `limbsShl`, `limbsShr`, `limbsLtPow` | shifts by a word, the test `X < 2 ^ n` | `65k + 40`, `65k + 40`, `40k + 20` |
| `limbsMul` | schoolbook product of `ka` and `kb` limbs | `(50ka + 60) kb + 30` |
| `limbsDivMod` | quotient and remainder, bit by bit, with `X / 0 = 0` and `X % 0 = X` | `O(b k (k + 1) + k + 1)` |

The module theorems are `limbsMod_meets`, `limbsBitsMod_meets`, `limbsMulMod_meets` and
`limbsDivModMod_meets`.

## Wide words

A program written for words of `w'` bits can run on a machine with smaller words, `w` bits, if
each wide word is kept as `D` limbs of `h` bits. `WordRAM/Wide/` gives a compiler from such a
guest program `Q` to a host program `P.prog Q`, and proves it correct.

The compiled code keeps the guest registers in frames of limbs, the guest memory in a trie whose
key is the guest address, and computes each operation of the guest with the long-number
procedures of `WordRAM/Std/`. It reads `D` host words for each guest random word.

**`wide_wordSize`** (`WordRAM/Wide/WordSize.lean`) is the main theorem in the form of the model.
Take a guest program `Q` with words of `w'` bits, a limb size `h`, and the sizes
`P = Par.ofGuest Q w' h` (so `D = ⌈w' / h⌉` limbs). Take a time bound `a * (n + 2) ^ e` on the
guest cost plus the output length, for inputs of `n` words, and a constant
`c ≥ P.wordConst a e`. If the guest runs on input `x` to output `y` with cost `k`, then the host
runs at word size `wordSize c` of its input on the encoded input, to the encoded output, with
cost at most

```text
P.cost n l k = (72 D + 17 L + 80) n + (P.A + 90 D + 57 L + 200) k + (62 D + 37 L + 80) l + 56 L + 185
```

for `n` input words and `l` output words, where `P.A` is the cost of one wide operation. The
guest reads its random bits from the host bits through a map that keeps the fair coins
(`coins_map_wideBits`), so `wide_wordSize_prob` gives the same statement in probability. One host
program serves inputs of every length.

**`slowdown_le`.** The host steps per guest step are at most `(127 h + 600) (D + 1) ^ 2`. With
`h` about `w / 2`, this is `O(w)` for `w' ≤ w` and `O(w' ^ 2 / w)` for `w' ≥ w`. The factor `h`
comes from the long division, which is bit by bit. `WordRAM/Wide/Example.lean` runs the theorem
on a guest program of two lines.

## Linear space

The model counts time, not space. A statement bounds space with the two definitions of
`WordRAM/Space.lean`, without a change to the model:

* **`linearWordSize c input`** is `⌊log₂ N⌋ + 1 + c` bits, for `N = len + max + 2`. Addresses are
  words, so a run at this word size reaches at most `2 ^ (c + 1) * N` cells
  (`two_pow_linearWordSize_le`). Values above that need long numbers (`WordRAM/Std/Limbs*`).
* **`Program.IsNonRecursive`**: procedure `i` calls only procedures `j > i`, so the call stack,
  which is outside memory, holds at most one frame per procedure.

Proofs may still use recursion. The compiler of `WordRAM/Derec/Main.lean` runs any program `Q`
by a program without recursion that keeps `Q`'s frames in memory, at one more bit of word size:
**`derec_runsToD`** and **`derec_probD`** take a run of `Q` with at most `D` frames at once
(`RunsToD`, `WordRAM/Derec/Depth.lean`) and need `F * D ≤ 2 ^ w` for a constant `F` of `Q`. The
depth is then a fact to prove about the run. For recursion of logarithmic depth it comes for free:
a procedure is **guarded** (`guarded i rest`, `WordRAM/Derec/Guard.lean`) when register `i` is a
counter: the body never ends if it is zero, `rest` never writes it, and every recursive call passes
it shifted right by one bit. A program whose calls go to procedures of smaller rank, except
recursive calls of guarded procedures, has `Program.IsGuarded`, its depth is at most
`procs * (w + 1)` (`Program.IsGuarded.runsToD`), and **`derec_linear`** turns it into a program
without recursion, at `linearWordSize (c + 1)`, with the same output and probability and a
constant factor more steps. So: write the guest with guarded recursion at `linearWordSize c`, give
each guarded procedure the precondition `2 ^ (levels left) ≤ counter`, and apply `derec_linear` at
the end.

Memory is never freed in the heap discipline, so the memory of a run grows like its time. In
linear space, a procedure called many times must give its scratch cells back zeroed (as the
long-number procedures do), or the caller zeroes them and takes back the heap pointer.

## Oracle procedures

Some randomized algorithms use an external data structure (such as a randomized dictionary) whose
high-probability `O(1)` time guarantee is conditioned on separately. The oracle layer lets proofs
treat selected procedure indices as pure abstract oracles answered in `argsSize args + 1` steps,
without changing `WordRAM/Model.lean`. See `docs/oracle.md` for the design rationale and
`WordRAM/Sep/OracleExamples.lean` for worked examples.

* **Semantics** (`WordRAM/Oracle.lean`, `WordRAM/OracleExec.lean`, `WordRAM/OracleProb.lean`):
  `Oracle σ` provides `isPriv : ℕ → Bool` (default `fun _ => false`) and
  `call : ℕ → Option (σ → List ℕ → Option (ℕ × σ))`. `execO`, `RunsO`, and `RunsToO` execute
  oracle calls in one step and guard normal memory accesses against `isPriv`. At `Oracle.none`,
  `execO` and `RunsO` coincide with `exec` and `Runs` (`execO_none`, `runsO_none_iff`).
* **Logic and specs** (`WordRAM/Sep/OracleTri.lean`, `WordRAM/Sep/OracleSpec.lean`):
  `OTri O w p P s Q` and `OMeets O w p f S` (with `OSpec σ α`) mirror `Tri` and `Meets`.
  `OMeets.of_oracle` and `OMeets.of_oracle_pure` turn an oracle contract into an `OMeets`
  judgment at cost `argsSize args + 1`. `OMeets.transfer` and `Meets.toOracle` lift existing
  non-oracle procedure proofs into any oracle whose call indices are unreachable (`Program.NoOracle`).
* **Symbolic executor** (`WordRAM/Sep/OracleExec.lean`, `WordRAM/Sep/OracleExecLoop.lean`):
  `OSE` and `OSInv σ` mirror `SE` and `SInv`. The tactics `sep_enter`, `sep_step`, `sep_run`,
  `sep_for`, `sep_while`, `sep_apply`, `sep_norm`, and `sep_words` handle `OMeets` and `OSE`
  goals directly alongside `Meets` and `SE`.
* **Probability** (`WordRAM/Sep/OracleProb.lean`, `WordRAM/Sep/OracleProbLoop.lean`,
  `WordRAM/Sep/OracleProbSpec.lean`): `OTriP` and `OMeetsP` mirror `TriP` and `MeetsP`, with
  uniform `OTriP.call`, transfer (`MeetsP.toOracle`), and entry bridges
  (`runsToO_of_omeetsP_entry`, `runsToO_of_omeetsP_entryFull`).

## Old and new proofs together

Large developments have procedures proved in the first layer. The bridges let a proof in either
layer call procedures proved in the other.

**From the second layer to the first.**

* `Meets.meetsContract` (`WordRAM/Sep/Adequacy.lean`): a procedure that meets a specification
  `S`, with no debt in its post, meets the first-layer contract `S.contract w x h₀ c₀` for every
  named value `x`, owned heap `h₀` and credits `c₀`. Its post says that every cell outside `h₀`
  is unchanged. `MeetsP.meetsProbContract` is the same for specifications that may fail.
* `Tri.runs` gives a plain statement about `Runs` from one state, and `runsTo_of_meets_entry`
  and `runsTo_of_meetsP_entry` give `RunsTo` for a whole program.

**From the first layer to the second.**

* `MeetsContract.meets` (`WordRAM/Sep/Bridge.lean`): a contract that is local to a set of cells
  `D args` (`Contract.LocalTo`: its pre and its cost read only those cells, and its post keeps
  every other cell) gives `Meets` for `C.specOn D`, which owns the cells of `D args`.
  `Meets.weaken` then changes it into the specification you want.
* `MeetsContract.meets_heap` (`WordRAM/Sep/BridgeHeap.lean`): the same for a procedure in the
  heap discipline (`heapContract`). Since such a procedure assumes that every cell from the heap
  pointer on is zero, its specification owns all free cells up to `2 ^ w`.
* `DSRep.Implements.meets_init` and `DSRep.Implements.meets_op` (`WordRAM/Sep/BridgeDS.lean`):
  a data structure of the first layer becomes the assertion `R.Rep b s`, which owns the footprint
  and holds the potential as credits. The amortized bound becomes the credit count.
* `runner_meets` (`WordRAM/Sep/BridgeRunner.lean`): `runner Q c b`, which runs a whole program
  `Q` inside another one, as a `Meets`.

`WordRAM/Sep/BridgeExamples.lean` proves the second-layer specification of `copyWords` from its
first-layer proof.

## Known limits

* **The executor needs a fixed program text.** Code that is a function of a parameter, such as
  the compiled code of `WordRAM/Wide/`, is proved with the rules, and only the entailments go to
  `sep_entail`.
* **Invariants give every register.** A loop invariant gives each register as a function of the
  index. A register that the body sets before it reads it needs `sep_for … with` or a part of
  the index of `sep_while`.
* **Side conditions may stay.** The tactics leave the side conditions that they cannot prove as
  goals. Lengths and bounds built from products or from your own list functions often need a
  `have` before the step, or a length lemma in the simp set `sep_len`. A side condition that fails
  still costs heartbeats, so a proof that runs out of heartbeats usually has one that stays open.
* **Some witnesses are given by hand.** A value of `⨆` that no atom fixes is given with
  `sep_exists`. A value that holds proofs (a subtype) is never found by matching.
* **Names of old values.** When a register is assigned again, its old value keeps its name and
  its equation `hr : r = …` while anything still uses it. Once nothing uses it, both are removed
  and the new value takes the names. A local `r` of yours with an equation named `hr` is treated
  the same way, so it is removed only when nothing else mentions it.
* **`wram_fit`** uses no lower bounds on the size parameter (shift it by hand, `N = M + 2`), and
  replaces each atom by its bound only once. **`wram_dominated`** tries its steps in a fixed order,
  and leaves pointwise goals when the first split that applies is the wrong one.
* **Names of procedures.** The kernel check that names are distinct takes minutes for thousands
  of `String` names and seconds for number names. Use numbers, or an inductive type, for large
  programs.
* **`wram_def`.** A call is the whole right side of an assignment, and the index of a called
  procedure is not a variable.
* **The heap bridges** give an old procedure all free cells up to `2 ^ w`, and the post of a
  `heapContract` cannot name the returned heap pointer. For the bridge of a data structure, the
  pre, the cost and the space of an operation must not read its footprint through memory.
* **Wide words.** A node of the trie has `2 ^ h` cells, so the memory of the host and the
  constant `P.wordConst` grow with `2 ^ h`. The slowdown has the factor `h` of the bit-by-bit
  division.
