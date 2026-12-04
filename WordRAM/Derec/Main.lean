module

public import WordRAM.Derec.Guard
public import WordRAM.Derec.WordSize
public import WordRAM.Contract
public import WordRAM.Coins
public import WordRAM.Entry
public import WordRAM.ProbRuns
import WordRAM.Derec.Simulate

/-!
# Recursion without a stack: the compiler

The model keeps the frames of the running procedures on a call stack and does not count it as
memory. This file states that every program `Q` can be run by a program `H` **without
recursion**, which keeps the frames of `Q` in memory, at a word size of one more bit, with the same
output and a constant factor more steps, as long as the frames fit in memory.

* **Any program** (`derec_runsToD`, `derec_probD`): a run of `Q` with at most `D` frames at once
  (`RunsToD`) is simulated whenever `F * D ≤ 2 ^ w`, for a constant `F` of `Q`. This is the
  generic form: the depth may be anything that fits, for example linear in the input at
  `linearWordSize`. The depth bound is a hypothesis, to be proved about the run.
* **Guarded recursion** (`derec_runsTo`, `derec_prob`, `derec_linear`): a program with
  `Program.IsGuarded` never has more than `Q.procs.length * (w + 1)` frames
  (`Program.IsGuarded.runsToD`), which fits for every large `w`, so no depth has to be proved.
  At the word size `linearWordSize` this is `derec_linear`: a program proved with recursion of
  logarithmic depth gives a program for a statement in linear space (`WordRAM/Space.lean`).

How `H` runs `Q` at word size `w + 1`, when `Q` runs at word size `w`:
* **Memory.** Cell `a` of `Q` is cell `2 a` of `H`, and the odd cells hold the frames of `Q` and
  the other data of `H`. `H` first moves its input `x` to the even cells, and at the end moves the
  output of `Q` back to the cells `0, 1, …`. This layout does not need the word size, which a
  program cannot find out, and the one more bit makes room for it: `2 a < 2 ^ (w + 1)`.
* **Stack.** A call of `Q` puts a new frame of `Q`'s registers in the odd cells and a return
  point on a stack there; a return takes them off. A frame has a size fixed by `Q`, so `D` frames
  fit in the `2 ^ w` odd cells when `F * D ≤ 2 ^ w`.
* **Random bits.** For each `rand` of `Q`, `H` reads a word of `w + 1` bits and keeps its top `w`
  bits. So `Q` sees the bits `subBits (w + 1) w 1 ω`, which are fair coins when `ω` is
  (`coins_map_subBits`).
* **Cost.** Each step of `Q` is a constant number of steps of `H`, and the moves of the input and
  output cost `O(len x + len y)`.

Only the existence of `H` is stated; `H` itself is built in the proof.
-/

@[expose] public section

namespace WordRAM

open MeasureTheory

/-- The random bits `ω` for which a run of `p` on `input` halts with an output and cost in `E` form
a measurable set. -/
theorem measurableSet_runsTo (w : ℕ) (p : Program) (input : List ℕ) (E : List ℕ → ℕ → Prop) :
    MeasurableSet {ω | ∃ out cost, RunsTo w p input ω out cost ∧ E out cost} := by
  have h : {ω | ∃ out cost, RunsTo w p input ω out cost ∧ E out cost} =
      {ω | ∃ o st cost, Runs w p ω (.call 0 0 [.const input.length])
          { mem := initMem input, regs := fun _ => 0, pos := 0 } o st cost ∧
        E ((List.range (st.regs 0)).map st.mem) cost} := by
    ext ω
    simp only [Set.mem_ofPred_eq, runsTo_iff_exists_runs]
    constructor
    · rintro ⟨out, cost, ⟨o, st, hrun, rfl⟩, hq⟩
      exact ⟨o, st, cost, hrun, hq⟩
    · rintro ⟨o, st, cost, hrun, hq⟩
      exact ⟨_, cost, ⟨o, st, hrun, rfl⟩, hq⟩
  rw [h]
  exact measurableSet_exists_runs w p _ _ fun _ st cost =>
    E ((List.range (st.regs 0)).map st.mem) cost

/-- `subBits` is measurable. -/
theorem measurable_subBits (w w' pos : ℕ) : Measurable (subBits w w' pos) :=
  Measurable.of_eval fun _ => by unfold subBits; exact measurable_pi_apply _

/-- The random bits `ω` for which a run of `p` on `input` within `D` frames halts with an output and
cost in `E` form a measurable set. -/
theorem measurableSet_runsToD (w : ℕ) (p : Program) (D : ℕ) (input : List ℕ)
    (E : List ℕ → ℕ → Prop) :
    MeasurableSet {ω | ∃ out cost, RunsToD w p D input ω out cost ∧ E out cost} := by
  let st₀ : State := { mem := initMem input, regs := fun _ => 0, pos := 0 }
  have hunion :
      {ω | ∃ out cost, RunsToD w p D input ω out cost ∧ E out cost} =
        ⋃ fuel : ℕ, {ω | ∃ o st cost,
          execD w p ω D fuel (.call 0 0 [.const input.length]) st₀ = some (o, st, cost) ∧
            E ((List.range (st.regs 0)).map st.mem) cost} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, RunsToD, runD]
    constructor
    · rintro ⟨out, cost, ⟨fuel, hfuel⟩, hE⟩
      cases hx : execD w p ω D fuel (.call 0 0 [.const input.length]) st₀ with
      | none => simp [st₀, hx] at hfuel
      | some res =>
        rcases res with ⟨o, st, c⟩
        simp only [st₀, hx, Option.some.injEq, Prod.mk.injEq] at hfuel
        rcases hfuel with ⟨rfl, rfl⟩
        exact ⟨fuel, o, st, c, hx, hE⟩
    · rintro ⟨fuel, o, st, cost, hx, hE⟩
      exact ⟨(List.range (st.regs 0)).map st.mem, cost, ⟨fuel, by simp [st₀, hx]⟩, hE⟩
  rw [hunion]
  refine MeasurableSet.iUnion fun fuel => ?_
  refine measurableSet_of_dependsOn_finite
    (Finset.finite_toSet (Finset.range (w * 2 ^ fuel))) ?_
  intro ω₁ ω₂ heq
  apply propext
  have hhalf : ∀ ωa ωb,
      (∀ i ∈ (↑(Finset.range (w * 2 ^ fuel)) : Set ℕ), ωa i = ωb i) →
      (∃ o st cost, execD w p ωa D fuel (.call 0 0 [.const input.length]) st₀ =
        some (o, st, cost) ∧ E ((List.range (st.regs 0)).map st.mem) cost) →
      (∃ o st cost, execD w p ωb D fuel (.call 0 0 [.const input.length]) st₀ =
        some (o, st, cost) ∧ E ((List.range (st.regs 0)).map st.mem) cost) := by
    rintro ωa ωb hab ⟨o, st, cost, hrun, hE⟩
    have hle : st.pos ≤ w * 2 ^ fuel := by simpa [st₀] using (execD_pos_le hrun).2
    refine ⟨o, st, cost, execD_congr_bits hrun ?_, hE⟩
    intro i _ hi₂
    have hi_lt : i < w * 2 ^ fuel := lt_of_lt_of_le hi₂ hle
    exact (hab i (Finset.mem_coe.mpr (Finset.mem_range.mpr hi_lt))).symm
  exact ⟨hhalf ω₁ ω₂ heq, hhalf ω₂ ω₁ fun i hi => (heq i hi).symm⟩

/-- **The compiler, for any program.** For every program `Q` there are a program `H` without
recursion and constants `A`, `B`, `C`, `F` and `W` with the following property. Whenever `Q`, at a
word size `w ≥ W` and with the random bits `subBits (w + 1) w 1 ω`, halts on an input `x` of words
with output `y` after `k` steps and with never more than `D` frames, where `F * D ≤ 2 ^ w`, then
`H` at word size `w + 1` with the random bits `ω` halts on `x` with the same output after at most
`A * k + B * (len x + len y) + C` steps. -/
theorem derec_runsToD (Q : Program) :
    ∃ H : Program, H.IsNonRecursive ∧ ∃ A B C F W : ℕ, ∀ w, W ≤ w →
      ∀ x : List ℕ, (∀ v ∈ x, v < 2 ^ w) → ∀ D : ℕ, F * D ≤ 2 ^ w →
        ∀ (ω : ℕ → Bool) (y : List ℕ) (k : ℕ),
          RunsToD w Q D x (subBits (w + 1) w 1 ω) y k →
            ∃ cost, RunsTo (w + 1) H x ω y cost ∧
              cost ≤ A * k + B * (x.length + y.length) + C :=
  Derec.compileHost_runsTo Q

/-- **The compiler for any program, in probability.** With `H` and the constants of
`derec_runsToD`: for every depth `D` with `F * D ≤ 2 ^ w` and every property `E` of an output and a
number of steps, the probability that `H` at word size `w + 1` halts on `x` with an output `y`
within `A * k + B * (len x + len y) + C` steps, for some `k` with `E y k`, is at least the
probability that `Q` at word size `w` halts on `x` within `D` frames with an output `y` after some
`k` steps with `E y k`. -/
theorem derec_probD (Q : Program) :
    ∃ H : Program, H.IsNonRecursive ∧ ∃ A B C F W : ℕ, ∀ w, W ≤ w →
      ∀ x : List ℕ, (∀ v ∈ x, v < 2 ^ w) → ∀ D : ℕ, F * D ≤ 2 ^ w → ∀ E : List ℕ → ℕ → Prop,
        coins {ω | ∃ y k, RunsToD w Q D x ω y k ∧ E y k} ≤
          coins {ω | ∃ y k cost, RunsTo (w + 1) H x ω y cost ∧ E y k ∧
            cost ≤ A * k + B * (x.length + y.length) + C} := by
  obtain ⟨H, hH, A, B, C, F, W, hrun⟩ := derec_runsToD Q
  refine ⟨H, hH, A, B, C, F, W + 1, fun w hw x hx D hD E => ?_⟩
  have hmap : coins.map (subBits (w + 1) w 1) = coins :=
    coins_map_subBits 1 (by omega) (by omega)
  calc coins {ω | ∃ y k, RunsToD w Q D x ω y k ∧ E y k}
      = coins.map (subBits (w + 1) w 1) {ω | ∃ y k, RunsToD w Q D x ω y k ∧ E y k} := by
        rw [hmap]
    _ = coins (subBits (w + 1) w 1 ⁻¹' {ω | ∃ y k, RunsToD w Q D x ω y k ∧ E y k}) :=
        Measure.map_apply (measurable_subBits _ _ _) (measurableSet_runsToD w Q D x E)
    _ ≤ _ := by
        refine measure_mono fun ω hω => ?_
        obtain ⟨y, k, hQrun, hE⟩ := hω
        obtain ⟨cost, hHrun, hcost⟩ := hrun w (by omega) x hx D hD ω y k hQrun
        exact ⟨y, k, cost, hHrun, hE, hcost⟩

/-- `a * (w + 1) ≤ 2 ^ w` for every large `w`. -/
theorem exists_mul_succ_le_two_pow (a : ℕ) : ∃ W, ∀ w, W ≤ w → a * (w + 1) ≤ 2 ^ w := by
  refine ⟨2 * a + 2, fun w hw => ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hw
  have ha : a + 1 ≤ 2 ^ a := Nat.lt_two_pow_self
  induction j with
  | zero =>
    have h4 : 2 ^ (2 * a + 2 + 0) = 4 * (2 ^ a) ^ 2 := by ring
    rw [h4]
    nlinarith
  | succ j ih =>
    have hle : a ≤ 2 ^ (2 * a + 2 + j) :=
      le_trans (by omega) (le_trans ha (Nat.pow_le_pow_right (by norm_num) (by omega)))
    have := ih (by omega)
    rw [show 2 * a + 2 + (j + 1) = (2 * a + 2 + j) + 1 by omega, pow_succ]
    nlinarith

/-- **The compiler for guarded recursion.** For every program `Q` with guarded recursion there are a program `H` without
recursion, constants `A`, `B`, `C` and a word size `W` with the following property. Whenever `Q`,
at a word size `w ≥ W` and with the random bits `subBits (w + 1) w 1 ω`, halts on an input `x` of
words with output `y` after `k` steps, `H` at word size `w + 1` with the random bits `ω` halts on
`x` with the same output after at most `A * k + B * (len x + len y) + C` steps. -/
theorem derec_runsTo (Q : Program) (hQ : Q.IsGuarded) :
    ∃ H : Program, H.IsNonRecursive ∧ ∃ A B C W : ℕ, ∀ w, W ≤ w →
      ∀ x : List ℕ, (∀ v ∈ x, v < 2 ^ w) → ∀ (ω : ℕ → Bool) (y : List ℕ) (k : ℕ),
        RunsTo w Q x (subBits (w + 1) w 1 ω) y k →
          ∃ cost, RunsTo (w + 1) H x ω y cost ∧
            cost ≤ A * k + B * (x.length + y.length) + C := by
  obtain ⟨H, hH, A, B, C, F, W, hrun⟩ := derec_runsToD Q
  obtain ⟨W', hW'⟩ := exists_mul_succ_le_two_pow (F * Q.procs.length)
  refine ⟨H, hH, A, B, C, max W W', fun w hw x hx ω y k hQrun => ?_⟩
  have hD : F * (Q.procs.length * (w + 1)) ≤ 2 ^ w := by
    rw [← Nat.mul_assoc]; exact hW' w (le_of_max_le_right hw)
  exact hrun w (le_of_max_le_left hw) x hx _ hD ω y k (hQ.runsToD hx hQrun)

/-- **The compiler, in probability.** With `H` and the constants of `derec_runsTo`: for every
property `E` of an output and a number of steps, the probability that `H` at word size `w + 1`
halts on `x` with an output `y` within `A * k + B * (len x + len y) + C` steps, for some `k` with
`E y k`, is at least the probability that `Q` at word size `w` halts on `x` with an output `y`
after some `k` steps with `E y k`. -/
theorem derec_prob (Q : Program) (hQ : Q.IsGuarded) :
    ∃ H : Program, H.IsNonRecursive ∧ ∃ A B C W : ℕ, ∀ w, W ≤ w →
      ∀ x : List ℕ, (∀ v ∈ x, v < 2 ^ w) → ∀ E : List ℕ → ℕ → Prop,
        coins {ω | ∃ y k, RunsTo w Q x ω y k ∧ E y k} ≤
          coins {ω | ∃ y k cost, RunsTo (w + 1) H x ω y cost ∧ E y k ∧
            cost ≤ A * k + B * (x.length + y.length) + C} := by
  obtain ⟨H, hH, A, B, C, W, hrun⟩ := derec_runsTo Q hQ
  refine ⟨H, hH, A, B, C, W + 1, fun w hw x hx E => ?_⟩
  have hmap : coins.map (subBits (w + 1) w 1) = coins :=
    coins_map_subBits 1 (by omega) (by omega)
  calc coins {ω | ∃ y k, RunsTo w Q x ω y k ∧ E y k}
      = coins.map (subBits (w + 1) w 1) {ω | ∃ y k, RunsTo w Q x ω y k ∧ E y k} := by
        rw [hmap]
    _ = coins (subBits (w + 1) w 1 ⁻¹' {ω | ∃ y k, RunsTo w Q x ω y k ∧ E y k}) :=
        Measure.map_apply (measurable_subBits _ _ _) (measurableSet_runsTo w Q x E)
    _ ≤ _ := by
        refine measure_mono fun ω hω => ?_
        obtain ⟨y, k, hQrun, hE⟩ := hω
        obtain ⟨cost, hHrun, hcost⟩ := hrun w (by omega) x hx ω y k hQrun
        exact ⟨y, k, cost, hHrun, hE, hcost⟩

/-- **The compiler, at the linear word size.** With `H` and the constants of `derec_prob`: for
every constant `c ≥ W`, input `x` and property `E`, the probability that `H` at word size
`linearWordSize (c + 1) x` halts on `x` with an output `y` within
`A * k + B * (len x + len y) + C` steps, for some `k` with `E y k`, is at least the probability
that `Q` at word size `linearWordSize c x` halts on `x` with an output `y` after some `k` steps
with `E y k`. -/
theorem derec_linear (Q : Program) (hQ : Q.IsGuarded) :
    ∃ H : Program, H.IsNonRecursive ∧ ∃ A B C W : ℕ, ∀ c, W ≤ c →
      ∀ (x : List ℕ) (E : List ℕ → ℕ → Prop),
        coins {ω | ∃ y k, RunsTo (linearWordSize c x) Q x ω y k ∧ E y k} ≤
          coins {ω | ∃ y k cost, RunsTo (linearWordSize (c + 1) x) H x ω y cost ∧ E y k ∧
            cost ≤ A * k + B * (x.length + y.length) + C} := by
  obtain ⟨H, hH, A, B, C, W, hprob⟩ := derec_prob Q hQ
  refine ⟨H, hH, A, B, C, W, fun c hc x E => ?_⟩
  rw [linearWordSize_succ]
  exact hprob _ (le_trans hc (lt_linearWordSize c x).le) x
    (fun _ hv => lt_two_pow_linearWordSize_of_mem c hv) E

end WordRAM
