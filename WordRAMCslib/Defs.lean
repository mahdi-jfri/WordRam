module

public import WordRAM.Derec.Depth
public import CslibFrontier.Computability.WordRAM.ListOutput
public import CslibFrontier.Computability.WordRAM.Randomized.Defs

/-!
# Definitions for the statements of `WordRAMCslib/Statements.lean`

* `WordRAMCslib.wramProb`: the probability that a run of our model halts with an output and a cost
  of a given kind.
* `WordRAMCslib.HaltedWith`, `WordRAMCslib.cslibProb`: a halted configuration of the randomized
  word RAM of cslib-frontier and its output, and the probability that a run of that machine halts
  within a number of steps with an output in a given set.
* `WordRAMCslib.rejLimit`, `WordRAMCslib.rejIndex`: the largest word that rejection sampling
  accepts, and the index of the word it accepts. Both simulations of random numbers use this
  rule, so that they read the random bits in the same way. To draw a uniform number in `[0, k]` at
  word size `w`, read words `u` of `w` random bits (as `WordRAM.readWord`) until
  `u ≤ rejLimit w k`, and return `u % (k + 1)`. The accepted words are the first `q * (k + 1)`
  words, for `q = (2 ^ w - 1 - k) / (k + 1) + 1`, so the result is uniform, and at least half of
  all words are accepted. When `k + 1` divides `2 ^ w`, every word is accepted.
-/

@[expose] public section

namespace WordRAMCslib

open MeasureTheory

/-! ## Probabilities in the two models -/

/-- The probability that our program `P`, at word size `w`, halts on `input` with an output `out`
after `cost` steps such that `E out cost`, for random bits drawn from `WordRAM.coins`. -/
noncomputable def wramProb (w : ℕ) (P : WordRAM.Program) (input : List ℕ)
    (E : List ℕ → ℕ → Prop) : ENNReal :=
  WordRAM.coins {ω | ∃ out cost, WordRAM.RunsTo w P input ω out cost ∧ E out cost}

/-- A configuration of their randomized machine at word size `w` has halted with the output `l`,
in the convention of `Cslib.WordRAM.ExecutesList`: `halt` returned an address `v`, the list `l` is
the `mem v` cells after `v` in the memory before the halting step, and its last address is a
word. -/
def HaltedWith {r : ℕ} (w : ℕ) (l : List ℕ) : Cslib.WordRAM.RandCfg r → Prop
  | .halted v d => Cslib.WordRAM.outputList d.mem v = l ∧ Cslib.WordRAM.Fits w (v + l.length)
  | _ => False

/-- The probability that their program `Q`, at word size `w`, halts on `input` within `T` steps
with an output in `S` (`Cslib.WordRAM.evalRand`). -/
noncomputable def cslibProb {r : ℕ} (w : ℕ) (Q : Cslib.WordRAM.Program .standard r)
    (input : List ℕ) (T : ℕ) (S : Set (List ℕ)) : ENNReal :=
  (Cslib.WordRAM.evalRand w Q T (.init input)).toOuterMeasure {cfg | ∃ l ∈ S, HaltedWith w l cfg}

/-! ## Rejection sampling -/

/-- The largest word that rejection sampling for a uniform number in `[0, k]` at word size `w`
accepts: `q * (k + 1) - 1` for `q = (2 ^ w - 1 - k) / (k + 1) + 1`. -/
def rejLimit (w k : ℕ) : ℕ := (2 ^ w - 1 - k) / (k + 1) * (k + 1) + k

open Classical in
/-- The index of the word that rejection sampling for `[0, k]` at word size `w` accepts, reading
words of `w` bits from the random bits `ω` at the positions `pos, pos + w, pos + 2 * w, …`: the
least `j` such that the word at `pos + j * w` is at most `rejLimit w k`, or `none` if there is
none. The sample is that word modulo `k + 1`, and the next word starts at `pos + (j + 1) * w`. -/
noncomputable def rejIndex (w k : ℕ) (ω : ℕ → Bool) (pos : ℕ) : Option ℕ :=
  if h : ∃ j, WordRAM.readWord ω (pos + j * w) w ≤ rejLimit w k then some (Nat.find h) else none

end WordRAMCslib
