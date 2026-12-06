module

public import WordRAM.Entry
public import WordRAM.Space
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import WordRAM.Wide.Pos

/-!
# Computing the input bit-length `Nat.log 2 (n + max + 2) + 1`

Defines the deterministic, non-recursive procedure `computeBitLen` that computes
`bitLen input := Nat.log 2 (input.length + input.foldr max 0 + 2) + 1` from `input` at memory
`0, …, n - 1` without modifying memory, in `O(n + Nat.log 2 w + 1)` steps.
-/

open WordRAM WordRAM.Sep

public section

namespace WordRAMCslib.OfCslib

/-- Base bit-length `Nat.log 2 (n + max + 2) + 1` used by `wordSize` and `linearWordSize`. -/
@[expose] def bitLen (xs : List ℕ) : ℕ :=
  Nat.log 2 (xs.length + xs.foldr max 0 + 2) + 1

private theorem max_take_succ {xs : List ℕ} {i : ℕ} (hi : i < xs.length) :
    (xs.take (i + 1)).foldr max 0 = max ((xs.take i).foldr max 0) xs[i] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi]
  simp only [Option.toList_some, List.foldr_append, List.foldr_cons, List.foldr_nil, Nat.max_zero]
  induction xs.take i with
  | nil => simp
  | cons _ _ ih => simp [ih, max_assoc]

private theorem shiftRight_eq_zero_iff {N s : ℕ} (hN : 0 < N) :
    N >>> s = 0 ↔ Nat.log 2 N < s := by
  rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff_lt (Nat.two_pow_pos s)]
  refine ⟨fun h => by_contra fun hlt => ?_, fun h => ?_⟩
  · have hle := le_trans
      (Nat.pow_le_pow_right (by omega) (by omega : s ≤ Nat.log 2 N))
      (Nat.pow_log_le_self 2 hN.ne')
    omega
  · exact lt_of_lt_of_le (Nat.lt_pow_succ_log_self one_lt_two N) (Nat.pow_le_pow_right (by omega) h)

/-- Compute `bitLen xs` from `xs` at `0, …, n - 1` without modifying memory: scan for the maximum,
gallop `s = 2 ^ k` past `Nat.log 2 (n + m + 2)`, then assemble it bit by bit from `s / 2` to `1`. -/
wram_def computeBitLen (n) {
  m := 0
  for i in 0 .. n { if m < mem[i] { m := mem[i] } }
  x := n + m + 2
  s := 1
  while x >>> s { s := s + s }
  a := 0
  while 1 < s {
    s := s >>> 1
    if x >>> (a + s) { a := a + s }
  }
  return a + 1
}

/-- `computeBitLen` uses no `rand` statements. -/
theorem computeBitLen_noRand : computeBitLen.NoRand := by
  simp [computeBitLen, forRange, forUp, Stmt.NoRand]

/-- `computeBitLen` makes no procedure calls. -/
theorem computeBitLen_not_calls (j : ℕ) : ¬computeBitLen.Calls j := by
  simp [computeBitLen, forRange, forUp, Stmt.Calls]

/-- Separation-logic specification of `computeBitLen`. -/
private def computeBitLenSpec (w : ℕ) : Spec (List ℕ) where
  pre := fun xs args => ⌜args = [xs.length] ∧ bitLen xs ≤ w⌝ * Assn.list 0 xs
  post := fun xs args v => ⌜args = [xs.length] ∧ v = bitLen xs⌝ * Assn.list 0 xs

/-- `computeBitLen` meets `computeBitLenSpec` in `O(xs.length + Nat.log 2 w + 1)` steps. -/
private theorem computeBitLen_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some computeBitLen) :
    Meets w p f
      ((computeBitLenSpec w).withCost fun xs _ => 90 * (xs.length + Nat.log 2 w + 1)) := by
  sep_enter xs with hbw
  set N := xs.length + xs.foldr max 0 + 2
  set L := Nat.log 2 N
  set K := Nat.log 2 L + 1
  have hbw' : L + 1 ≤ w := hbw
  have hL1 : 1 ≤ L := Nat.le_log_of_pow_le one_lt_two (by omega)
  have hNw : N < 2 ^ w :=
    lt_of_lt_of_le (Nat.lt_pow_succ_log_self one_lt_two N) (Nat.pow_le_pow_right (by omega) hbw')
  have h4w : 4 ≤ 2 ^ w :=
    le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) (by omega))
  have hKlog : K ≤ Nat.log 2 w + 1 :=
    Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
  have hpowK_pred : 2 ^ (K - 1) ≤ L := Nat.pow_log_le_self 2 (by omega)
  have hL_lt_powK : L < 2 ^ K := Nat.lt_pow_succ_log_self one_lt_two L
  have h2L_lt : 2 * L < 2 ^ w := by
    have := Nat.lt_two_pow_self (n := L)
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hbw'
    rw [pow_succ'] at this
    omega
  have hpowK_lt : 2 ^ K < 2 ^ w := by
    rw [show K = K - 1 + 1 by omega, pow_succ']
    omega
  have hNpos : 0 < N := by omega
  sep_run
  sep_for fun i =>
    ⟨[xs.length, (xs.take i).foldr max 0, i, 0, 0, 0], i ≤ xs.length,
      12 * (xs.length - i) + 38 * K + 40, [Assn.list 0 xs]⟩
  · sep_run
    · rw [max_take_succ (by omega), max_eq_right (le_of_lt hcond)]
    · rw [max_take_succ (by omega), max_eq_left (by omega)]
  · rw [List.take_length]
    have hlm : xs.length + xs.foldr max 0 < 2 ^ w := by omega
    sep_run
    sep_while (fun k : ℕ =>
        (⟨[xs.length, xs.foldr max 0, xs.length, N, 2 ^ k, 0], k ≤ K,
          8 * (K - k) + 27 * K + 24, [Assn.list 0 xs]⟩ : SInv))
      (fun k => K - k) from 0 with k
    · have hle_L : 2 ^ k ≤ L := by
        have : ¬N >>> 2 ^ k = 0 := hcond
        rw [shiftRight_eq_zero_iff hNpos] at this
        omega
      have hk_lt : k < K := by
        by_contra h
        have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : K ≤ k)
        omega
      have h2k_add : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ', two_mul]
      have h2k1_lt : 2 ^ (k + 1) < 2 ^ w :=
        lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by omega : k + 1 ≤ K)) hpowK_lt
      sep_run
      rw [h2k_add]
      sep_exists k + 1
    · have hgt_L : L < 2 ^ k := (shiftRight_eq_zero_iff hNpos).mp hcond
      have hk_eq : k = K := by
        by_contra h
        have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : k ≤ K - 1)
        omega
      subst hk_eq
      sep_run
      sep_while (fun q : ℕ × ℕ =>
          (⟨[xs.length, xs.foldr max 0, xs.length, N, 2 ^ q.1, q.2],
            q.1 ≤ K ∧ q.2 ≤ L ∧ L < q.2 + 2 ^ q.1, 27 * q.1 + 14, [Assn.list 0 xs]⟩ : SInv))
        (fun q => q.1) from (K, 0) with ⟨j, a⟩
      · have hj1 : 1 ≤ j := by
          by_contra h
          rw [show j = 0 by omega, pow_zero] at hcond_1
          omega
        have h2j : 2 ^ j = 2 ^ (j - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hj1]
        have hshr : 2 ^ j >>> 1 = 2 ^ (j - 1) := by
          rw [Nat.shiftRight_eq_div_pow, pow_one, h2j, Nat.mul_div_cancel _ (by omega)]
        have hstep_le : 2 ^ (j - 1) ≤ L :=
          le_trans (Nat.pow_le_pow_right (by omega) (by omega : j - 1 ≤ K - 1)) hpowK_pred
        have hsum_lt : a + (2 ^ j >>> 1) < 2 ^ w := by rw [hshr]; omega
        sep_run <;> (rw [hs, hshr] at hcond_2 ⊢)
        · have : a + 2 ^ (j - 1) ≤ L := by
            have : ¬N >>> (a + 2 ^ (j - 1)) = 0 := hcond_2
            rw [shiftRight_eq_zero_iff hNpos] at this
            omega
          sep_exists (j - 1, a + 2 ^ (j - 1))
        · have : L < a + 2 ^ (j - 1) := (shiftRight_eq_zero_iff hNpos).mp hcond_2
          sep_exists (j - 1, a)
      · have hj0 : j = 0 := by
          by_contra h
          have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 1 ≤ j)
          omega
        rw [hj0, pow_zero] at hinv_2_2
        have ha_eq : a = L := by omega
        subst ha_eq
        have hb_lt : L + 1 < 2 ^ w := lt_of_le_of_lt hbw' Nat.lt_two_pow_self
        sep_run

/-- Calling procedure `1 = computeBitLen` from procedure `0`'s entry state stores `bitLen input`
in register `dst`, leaving memory and `pos` unchanged, in at most
`90 * (input.length + Nat.log 2 w + 1) + 2` steps. -/
theorem runs_computeBitLen {w dst : ℕ} {p : Program} {input : List ℕ} {ω : ℕ → Bool}
    (hp : p.procs[1]? = some computeBitLen) (hbw : bitLen input ≤ w)
    (hlen : input.length < 2 ^ w) (hmem : ∀ a, initMem input a < 2 ^ w) :
    let st₀ := startState [input.length] (initMem input) 0
    ∃ c_w, Runs w p ω (.call dst 1 [.reg 0]) st₀ .normal
      { st₀ with regs := Function.update st₀.regs dst (bitLen input) } c_w ∧
      c_w ≤ 90 * (input.length + Nat.log 2 w + 1) + 2 := by
  intro st₀
  obtain ⟨h, hl, hin, hok⟩ :=
    Assn.exists_list_of_listAt (listAt_initMem input) (by simpa using le_of_lt hlen)
  have hpre : ((fun ρ => ⌜ρ = argRegs [input.length]⌝ *
      ((computeBitLenSpec w).withCost fun xs _ =>
        90 * (xs.length + Nat.log 2 w + 1)).pre input [input.length])
      st₀.regs) h ((90 * (input.length + Nat.log 2 w + 1) : ℕ) : ℤ) :=
    Assn.pure_mul_apply.mpr ⟨rfl, h, Heap.empty, 0, _, fun _ => Or.inr rfl,
      (Heap.union_empty h).symm, (zero_add _).symm,
      Assn.pure_mul_apply.mpr ⟨⟨rfl, hbw⟩, hl⟩, ⟨rfl, rfl⟩⟩
  obtain ⟨o, st_p, c_p, _, hrun, ⟨_, _, _, _, _, hd₁₂, rfl, -, hpost, -⟩,
      hin', -, hsame, -, hcost⟩ :=
    ((computeBitLen_meets (w := w) hp).tri hp input [input.length]).runs
      (fun _ _ h' c' hp' => Assn.noDebt_list 0 input h' c' (Assn.pure_mul_apply.mp hp').2)
      hpre hin hok (wordsOk_startState (by simp [hlen]) hmem) ω
  obtain ⟨⟨-, hval⟩, hl'⟩ := Assn.pure_mul_apply.mp hpost
  have hmem_eq : st_p.mem = initMem input := funext fun addr => by
    by_cases hdom : h addr = none
    · exact hsame addr hdom
    · have hidx : addr < input.length := by
        have := (Assn.list_dom hl hdom).2
        omega
      simpa using
        (Assn.listAt_of_list hl' ((Heap.in_union hd₁₂).mp hin').1 addr hidx).trans
          (listAt_initMem input addr hidx).symm
  have hpos_p : st_p.pos = 0 := WordRAM.Wide.keepsPosS_of (K := ∅) computeBitLen_noRand
    (by simp [computeBitLen, forRange, forUp, Stmt.CallsIn]) (fun _ h => h.elim) _ _ _ _ _ hrun
  refine ⟨1 + c_p + 1, runs_call_iff.mpr ⟨[input.length], computeBitLen, o, st_p, c_p,
    by simp [evalArgs, Expr.eval, st₀, startState], hp, hrun, rfl, ?_,
    by simp [argsSize, Expr.size]⟩, by omega⟩
  cases st_p
  simp only [State.mk.injEq] at *
  exact ⟨hmem_eq.symm, by simp [hval], hpos_p.symm⟩

end WordRAMCslib.OfCslib
