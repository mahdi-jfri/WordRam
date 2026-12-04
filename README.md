# WordRAM

A randomized word RAM in Lean 4, with tools for proving that programs are correct and how long
they run.

The model is small enough to read in one sitting (`WordRAM/Model.lean`, about 270 lines), and it is
the only part a reader has to trust: a statement such as "there is a program that solves this
problem in `O(m log m)` steps" is stated against it, and everything else in the library is proved
from it. The rest of the library is the tooling for proving such statements about large
algorithms.

## The model

* **Words.** A run has a word size `w`. Every value the program computes or stores must be less
  than `2 ^ w`; an operation whose result does not fit stops the run with no answer. The word size
  of a run on an input is `wordSize c input`, that is `c` times the number of bits of the input's
  length and largest number, for a constant `c` that each statement picks.
* **Unit cost.** Each operation on words costs one: `+ - * / %`, comparisons, bitwise
  operations and shifts. Subtraction stops at `0`, and division by `0` gives `0`.
* **Memory.** One memory `ℕ → ℕ`. It starts with the input at addresses `0, …, len - 1` and zero
  elsewhere, and the program writes its output at the start of memory.
* **Procedures.** A program is a list of procedures; procedure `0` is the entry point. Each
  running procedure has its own registers, named by constants in the program text, so a call costs
  as much as a constant-size stack frame. Statements are `assign`, `store`, `rand`, sequencing,
  `cond`, `loop`, `call` and `ret`, over expressions built from constants, registers, `load` and
  binary operations.
* **Randomness.** A run reads an infinite sequence of random bits; `rand r` puts the next `w` of
  them into register `r` as one word, at unit cost. Probabilities are taken under `coins`, the
  product of fair coins. A program with no `rand` statement is deterministic
  (`Program.IsDeterministic`).

`RunsTo w p input ω out cost` says that program `p`, at word size `w` and with random bits `ω`,
halts on `input` with output `out` after `cost` steps.

## What the library provides

| Part | Where | What it gives |
| --- | --- | --- |
| The model | `WordRAM/Model.lean` | programs, runs, cost, word size, random bits |
| First layer | `WordRAM/*.lean` | contracts, Hoare triples with cost bounds, data structures with amortized bounds, linking, failure probability |
| Separation logic | `WordRAM/Sep/` | specifications that own memory and hold time credits, a frame rule, failure probability, bridges to and from the first layer |
| Symbolic executor | `WordRAM/Sep/Tactic.lean` | tactics that step through a procedure and leave the facts that need a real argument |
| Programs and linking | `WordRAM/Syntax.lean`, `WordRAM/Module.lean` | programs with named variables, procedures linked by name |
| Costs | `WordRAM/Cost/`, `WordRAM/Fit.lean` | costs up to a constant, values that fit in a word |
| Standard library | `WordRAM/Std/` | arrays, search, sorting, stacks and queues, union-find, adjacency arrays, breadth-first search, long-number arithmetic |
| Wide words | `WordRAM/Wide/` | any program for a machine with wider words, run on the model with the same output and failure probability |
| Linear space | `WordRAM/Space.lean`, `WordRAM/Derec/` | the word size `linearWordSize`, at which a run reaches linear memory; programs without recursion, whose call stack is bounded; a compiler from any program whose call stack fits in memory to a program without recursion, with no depth to prove for guarded (logarithmic-depth) recursion |

Every rule and every tactic step is a theorem about runs of the model, so none of this adds
anything to trust. `GUIDE.md` explains how to use each part, with a complete example.

## Using it

Add the package to your `lakefile.toml`:

```toml
[[require]]
name = "wordram"
git = "https://github.com/mahdi-jfri/WordRam.git"
rev = "main"
```

and `import WordRAM`. The package uses Lean `v4.35.0` and Mathlib at commit `56a0058`;
a project that requires it must use the same versions.

To build it on its own:

```sh
lake exe cache get
lake build
```

Every declaration uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## License

Apache 2.0; see `LICENSE`.
