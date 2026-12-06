module

public import WordRAMCslib.Defs
import WordRAMCslib.ToCslib.Main
import WordRAMCslib.OfCslib.Main

/-!
# The word RAM of this library and the word RAM of cslib-frontier

This file states that the two models compute the same things with the same running time and
memory, up to constant factors. Each proof here is one line that applies a theorem of the files
named in the last section.

The model of this library is `WordRAM` (`WordRAM/Model.lean`). The other model is
`Cslib.WordRAM` of cslib-frontier (`CslibFrontier/Computability/WordRAM/Defs.lean`), over its
standard operations `Cslib.WordRAM.Basis.standard`. Both have words of `w` bits whose overflow
stops the run, the same arithmetic and bitwise operations, and unit cost. They differ in these
ways.

* **Programs.** Ours are structured statements in procedures, and each call has its own registers
  on a call stack outside memory. Theirs are lists of instructions with jumps over a fixed set of
  registers, with no stack.
* **Input and output.** Ours start with the input at cells `0, …, n - 1` and its length in a
  register, and end with the output at cells `0, …, ℓ - 1`, where `ℓ` is the value that procedure
  `0` returns. Theirs start with `n` at cell `0` and the input at cells `1, …, n`, and end with
  `halt v`, where the output is the list of the `mem v` cells after `v`
  (`Cslib.WordRAM.ExecutesList`).
* **Word size.** Our programs cannot read `w`. Theirs can (`Cslib.WordRAM.Program.ReadsWidth`).
* **Randomness.** Our `rand` gives `w` fair bits, so a uniform number in `[0, 2 ^ w)`. Their
  `rand` gives a uniform number in `[0, k]` for any `k` held in a register.

**Memory.** Neither model counts memory. In both, every address is a word, so a run at word size
`w` reaches at most `2 ^ w` cells, and `WordRAM/Space.lean` measures memory this way, together with
the call stack, which has constant size in a program without recursion
(`WordRAM.Program.IsNonRecursive`). The statements keep the word size within two bits, so memory
is the same up to a factor of `4`:

* from our model to theirs, `w` becomes `w + 1` for a program without recursion, and `w + 2` for a
  program with recursion whose stack fits in memory (`D` frames with `F * D ≤ 2 ^ w`);
* from their model to ours, `w` stays `w`, and our program has no recursion.

The stack is the only memory that needs an assumption: ours does not count it, and theirs has
none, so it has to go into memory.

**Time.** Each step costs a constant number of steps in the other model, a constant that depends
on the program. From their model to ours there are two more terms. Their output may lie anywhere
in memory, while ours must start at cell `0`, so it is copied: `O(ℓ)` steps. And a program of
theirs that reads `w`, or that uses `rand`, needs `w` in ours, which our program computes from the
input: a scan for its largest number, and the number of bits of a number, which takes `O(log w)`
steps since neither model has an instruction for it. So `O(n + log w)` steps.

**Randomness.** From our model to theirs, a `rand` of ours is a `rand` of theirs with bound
`2 ^ w - 1`: the outputs have the same distribution, and every run keeps its time bound. From their
model to ours, a uniform number in `[0, k]` comes from fair bits only by trying again until a
number falls in range, with at most `2` tries in expectation but no bound. No bound is possible
when `k + 1` is not a power of `2`, since a program that reads at most `t` bits gives every outcome
a probability of the form `a / 2 ^ t`. So the outputs have the same distribution, and for every `t`,
the time bound with `O(t)` more steps fails with probability at most `2 ^ (-t)`.

The probabilities in the randomized statements are `WordRAMCslib.wramProb` and
`WordRAMCslib.cslibProb` (`WordRAMCslib/Defs.lean`).

## Main statements

* `WordRAMCslib.det_toCslib`, `WordRAMCslib.det_toCslib_depth`: deterministic programs, from our
  model to theirs, without recursion and with recursion whose stack fits in memory.
* `WordRAMCslib.det_ofCslib`, `WordRAMCslib.det_ofCslib_width`: deterministic programs, from their
  model to ours, for programs that do not read the word size and for all programs.
* `WordRAMCslib.rand_toCslib`, `WordRAMCslib.rand_toCslib_depth`: randomized programs, from our
  model to theirs.
* `WordRAMCslib.rand_ofCslib`: randomized programs, from their model to ours.

## How the proofs go

* **From our model to theirs** (`WordRAMCslib/ToCslib/`). A compiler turns our program into a
  structured program of theirs (`Cslib.WordRAM.Code`). It inlines calls and gives each procedure
  its own registers. For randomized programs it also compares every value with `2 ^ w`, and turns
  our `rand` into theirs with bound `2 ^ w - 1`. `Sim.lean` shows that their program follows ours
  step by step. `Back.lean` shows the converse, needed for equal distributions: when their
  program halts, ours halts with the same output. A program with recursion first goes through
  `WordRAM.derec_runsToD`, which removes recursion.
* **From their model to ours** (`WordRAMCslib/OfCslib/`). Our program runs theirs one instruction
  at a time in a loop (`Sim.lean`), after it computes the word size from the input (`Width.lean`).
  Their `rand` becomes a call of our rejection sampler `WordRAMCslib.OurLib.rejSample`. One step
  lemma and one loop lemma serve the three theorems (`Main.lean`).
* **Probability** (`WordRAMCslib/Prob/`). Their randomized machine, run on our random bits with
  rejection sampling, has the law of their semantics `Cslib.WordRAM.evalRand` (`Law.lean`), and
  rejection sampling reads few words except with small probability. `WordRAMCslib.DrivenExec`
  relates their structured programs to these runs, in both directions (`DrivenExecRuns.lean`).
-/

@[expose] public section

namespace WordRAMCslib

open MeasureTheory

/-! ## Deterministic programs -/

/-- **Deterministic, from our model to theirs, without recursion.** Every deterministic program `P`
without recursion has a program `Q` of theirs, which reads neither random numbers nor the word
size, such that whenever `P` halts at word size `w` on an input of words with an output after
`cost` steps, `Q` halts at word size `w + 1` on the same input with the same output after at most
`K * (cost + 1)` steps. -/
theorem det_toCslib (P : WordRAM.Program) (hdet : P.IsDeterministic)
    (hrec : P.IsNonRecursive) :
    ∃ (r : ℕ) (Q : Cslib.WordRAM.Program .standard r) (K : ℕ),
      Q.IsRandFree ∧ ¬Q.ReadsWidth ∧
      ∀ (w : ℕ) (input : List ℕ), (∀ v ∈ input, v < 2 ^ w) →
        ∀ (ω : ℕ → Bool) (out : List ℕ) (cost : ℕ), WordRAM.RunsTo w P input ω out cost →
          ∃ n, Cslib.WordRAM.ExecutesList (w + 1) Q (.init input) out n ∧
            n ≤ K * (cost + 1) :=
  ToCslib.det_toCslib_proof P hdet hrec

/-- **Deterministic, from our model to theirs, with recursion.** Every deterministic program `P`
has a program `Q` of theirs, which reads neither random numbers nor the word size, such that
whenever `P` halts at word size `w ≥ W` on an input of words with an output after `cost` steps and
never more than `D` frames on its stack, where `F * D ≤ 2 ^ w`, `Q` halts at word size `w + 2` on
the same input with the same output after at most `K * (cost + n + ℓ + 1)` steps, where `n` and `ℓ`
are the lengths of the input and the output. -/
theorem det_toCslib_depth (P : WordRAM.Program) (hdet : P.IsDeterministic) :
    ∃ (r : ℕ) (Q : Cslib.WordRAM.Program .standard r) (K F W : ℕ),
      Q.IsRandFree ∧ ¬Q.ReadsWidth ∧
      ∀ w, W ≤ w → ∀ (input : List ℕ), (∀ v ∈ input, v < 2 ^ w) → ∀ D, F * D ≤ 2 ^ w →
        ∀ (ω : ℕ → Bool) (out : List ℕ) (cost : ℕ), WordRAM.RunsToD w P D input ω out cost →
          ∃ n, Cslib.WordRAM.ExecutesList (w + 2) Q (.init input) out n ∧
            n ≤ K * (cost + input.length + out.length + 1) :=
  ToCslib.det_toCslib_depth_proof P hdet

/-- **Deterministic, from their model to ours.** Every program `Q` of theirs that does not read
the word size has a deterministic program `P` without recursion such that whenever `Q` halts at
word size `w ≥ W` on an input that fits with an output after `n` steps, `P` halts at word size `w`
on the same input with the same output after at most `K * (n + ℓ + 1)` steps, where `ℓ` is the
length of the output. -/
theorem det_ofCslib {r : ℕ} (Q : Cslib.WordRAM.Program .standard r) (hwidth : ¬Q.ReadsWidth) :
    ∃ (P : WordRAM.Program) (K W : ℕ), P.IsDeterministic ∧ P.IsNonRecursive ∧
      ∀ w, W ≤ w → ∀ (input : List ℕ), Cslib.WordRAM.InputFits w input →
        ∀ (out : List ℕ) (n : ℕ), Cslib.WordRAM.ExecutesList w Q (.init input) out n →
          ∃ cost, (∀ ω, WordRAM.RunsTo w P input ω out cost) ∧
            cost ≤ K * (n + out.length + 1) :=
  OfCslib.det_ofCslib Q hwidth

/-- **Deterministic, from their model to ours, for programs that read the word size.** Our
programs run at the word size `ws input`, either `WordRAM.wordSize c input` or
`WordRAM.linearWordSize c input`. Every program `Q` of theirs has a deterministic program `P`
without recursion such that whenever `Q` halts at word size `ws input ≥ W` on an input that fits
with an output after `n` steps, `P` halts at the same word size on the same input with the same
output after at most `K * (n + len + ℓ + log₂ w + 1)` steps, where `len` and `ℓ` are the lengths of
the input and the output and `w = ws input`. The terms `len` and `log₂ w` pay for computing the word
size from the input. -/
theorem det_ofCslib_width {r : ℕ} (Q : Cslib.WordRAM.Program .standard r) (c : ℕ)
    (ws : List ℕ → ℕ) (hws : ws = WordRAM.wordSize c ∨ ws = WordRAM.linearWordSize c) :
    ∃ (P : WordRAM.Program) (K W : ℕ), P.IsDeterministic ∧ P.IsNonRecursive ∧
      ∀ (input : List ℕ), W ≤ ws input → Cslib.WordRAM.InputFits (ws input) input →
        ∀ (out : List ℕ) (n : ℕ), Cslib.WordRAM.ExecutesList (ws input) Q (.init input) out n →
          ∃ cost, (∀ ω, WordRAM.RunsTo (ws input) P input ω out cost) ∧
            cost ≤ K * (n + input.length + out.length + Nat.log 2 (ws input) + 1) :=
  OfCslib.det_ofCslib_width Q c ws hws

/-! ## Randomized programs -/

/-- **Randomized, from our model to theirs, without recursion.** Every program `P` without
recursion has a program `Q` of theirs such that, at word size `w` for `P` and `w + 1` for `Q`, on
every input of words:
* the outputs have the same distribution: for every set `S` of outputs, the probability that `Q`
  halts with an output in `S` is the probability that `P` does;
* the time bound holds on every run: the probability that `Q` halts with an output in `S` within
  `K * (T + 1)` steps is at least the probability that `P` halts with an output in `S` after at
  most `T` steps. -/
theorem rand_toCslib (P : WordRAM.Program) (hrec : P.IsNonRecursive) :
    ∃ (r : ℕ) (Q : Cslib.WordRAM.Program .standard r) (K : ℕ),
      ∀ (w : ℕ) (input : List ℕ), (∀ v ∈ input, v < 2 ^ w) →
        (∀ S : Set (List ℕ),
          ⨆ T, cslibProb (w + 1) Q input T S = wramProb w P input fun out _ => out ∈ S) ∧
        (∀ (S : Set (List ℕ)) (T : ℕ),
          wramProb w P input (fun out cost => out ∈ S ∧ cost ≤ T) ≤
            cslibProb (w + 1) Q input (K * (T + 1)) S) :=
  ToCslib.rand_toCslib_proof P hrec

/-- **Randomized, from our model to theirs, with recursion.** Every program `P` has a program `Q`
of theirs such that at word size `w ≥ W` for `P` and `w + 2` for `Q`, on every input of words, for
every set `S` of outputs and all `T` and `L`: the probability that `Q` halts with an output in `S`
within `K * (T + n + L + 1)` steps, where `n` is the length of the input, is at least the
probability that `P` halts with an output in `S` of length at most `L` after at most `T` steps
and never more than `D` frames on its stack, where `F * D ≤ 2 ^ w`. -/
theorem rand_toCslib_depth (P : WordRAM.Program) :
    ∃ (r : ℕ) (Q : Cslib.WordRAM.Program .standard r) (K F W : ℕ),
      ∀ w, W ≤ w → ∀ (input : List ℕ), (∀ v ∈ input, v < 2 ^ w) → ∀ D, F * D ≤ 2 ^ w →
        ∀ (S : Set (List ℕ)) (T L : ℕ),
          WordRAM.coins {ω | ∃ out cost, WordRAM.RunsToD w P D input ω out cost ∧
              out ∈ S ∧ out.length ≤ L ∧ cost ≤ T} ≤
            cslibProb (w + 2) Q input (K * (T + input.length + L + 1)) S :=
  ToCslib.rand_toCslib_depth_proof P

/-- **Randomized, from their model to ours.** Our programs run at the word size `ws input`, either
`WordRAM.wordSize c input` or `WordRAM.linearWordSize c input`. Every program `Q` of theirs has a
program `P` without recursion such that, at the word size `ws input ≥ W` for both, on every input
that fits:
* the outputs have the same distribution: for every set `S` of outputs, the probability that `P`
  halts with an output in `S` is the probability that `Q` does;
* for every `t`, the time bound with `O(t)` more steps fails with probability at most `2 ^ (-t)`:
  the probability that `P` halts with an output `out ∈ S` after at most
  `K * (T + t + n + ℓ + log₂ w + 1)` steps, where `n` and `ℓ` are the lengths of the input and of
  `out` and `w = ws input`, is at least the probability that `Q` halts with an output in `S` within
  `T` steps, minus `2 ^ (-t)`. -/
theorem rand_ofCslib {r : ℕ} (Q : Cslib.WordRAM.Program .standard r) (c : ℕ)
    (ws : List ℕ → ℕ) (hws : ws = WordRAM.wordSize c ∨ ws = WordRAM.linearWordSize c) :
    ∃ (P : WordRAM.Program) (K W : ℕ), P.IsNonRecursive ∧
      ∀ (input : List ℕ), W ≤ ws input → Cslib.WordRAM.InputFits (ws input) input →
        (∀ S : Set (List ℕ),
          wramProb (ws input) P input (fun out _ => out ∈ S) =
            ⨆ T, cslibProb (ws input) Q input T S) ∧
        (∀ (S : Set (List ℕ)) (T t : ℕ),
          cslibProb (ws input) Q input T S ≤
            wramProb (ws input) P input
                (fun out cost => out ∈ S ∧
                  cost ≤ K * (T + t + input.length + out.length + Nat.log 2 (ws input) + 1)) +
              2⁻¹ ^ t) :=
  OfCslib.rand_ofCslib Q c ws hws

end WordRAMCslib
