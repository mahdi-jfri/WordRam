module

public import WordRAM.Wide.WordSize

/-!
# An example of the main theorem

The guest program `dbl` has two lines: it doubles the first input word and returns the output
length `1`. It runs with words of `8` bits. With limbs of `4` bits, `Par.ofGuest` gives wide
values of `2` limbs. `wide_wordSize` turns its run on the input `[3]` into a run of the linked
host program at the word size `wordSize c` of the host input `[3, 0]`, the form of the model, and
`wide_wordSize_prob` gives the same in probability.
-/

@[expose] public section

namespace WordRAM.Wide.Example

open MeasureTheory

/-- `mem[0] := mem[0] + mem[0]; return 1`. -/
def dbl : Program :=
  ⟨[.seq (.store (.const 0) (.bin .add (.load (.const 0)) (.load (.const 0)))) (.ret (.const 1))]⟩

/-- The sizes chosen from the guest word size `8` and limbs of `4` bits. -/
def P : Par := Par.ofGuest dbl 8 4

/-- The constant of the word size: enough for the time bound `13 * (n + 2) ^ 0`. -/
def c : ℕ := P.wordConst 13 0

theorem P_L : P.L = 2 := by decide
theorem P_h : P.h = 4 := rfl

/-- The input and the output of the host: each guest word as two limbs of `4` bits. -/
theorem encode_in : encode P.L P.h [3] = [3, 0] := by decide
theorem encode_out : encode P.L P.h [6] = [6, 0] := by decide

/-- The guest run: on the input `[3]` the output is `[6]`, at cost `12`, for all random bits. -/
theorem dbl_runsTo (ω : ℕ → Bool) : RunsTo 8 dbl [3] ω [6] 12 := ⟨100, rfl⟩

/-- **The host run**, by `wide_wordSize`: at the word size `wordSize c [3, 0]`, the linked host
program doubles the wide value `3`, written as the two limbs `[3, 0]`, at a cost of at most
`P.cost 1 1 12`. -/
theorem host_runsTo (ω : ℕ → Bool) : ∃ cost,
    RunsTo (wordSize c [3, 0]) (P.prog dbl) [3, 0] ω [6, 0] cost ∧ cost ≤ P.cost 1 1 12 := by
  rw [← encode_in, ← encode_out]
  exact wide_wordSize dbl (by norm_num) (by norm_num) rfl le_rfl (by decide) (dbl_runsTo _)
    (by norm_num)

/-- **The host run, in probability**, by `wide_wordSize_prob`. The guest reaches the output `[6]`
within cost `12` for all random bits, so the host fails to reach `[6, 0]` within cost
`P.cost 1 1 12` with probability `0`. -/
theorem host_prob :
    coins {ω | ¬ ∃ y cost, RunsTo (wordSize c (encode P.L P.h [3])) (P.prog dbl)
      (encode P.L P.h [3]) ω (encode P.L P.h y) cost ∧ y = [6] ∧
      cost ≤ P.cost 1 y.length 12} ≤ 0 := by
  refine wide_wordSize_prob dbl (by norm_num) (by norm_num) rfl le_rfl (by decide)
    (fun y hy => by subst hy; norm_num) (le_of_eq ?_)
  rw [show {ω : ℕ → Bool | ¬ ∃ y k', RunsTo 8 dbl [3] ω y k' ∧ y = [6] ∧ k' ≤ 12} = ∅ from
    Set.eq_empty_of_forall_notMem fun ω hω => hω ⟨[6], 12, dbl_runsTo ω, rfl, le_rfl⟩]
  exact measure_empty

end WordRAM.Wide.Example
