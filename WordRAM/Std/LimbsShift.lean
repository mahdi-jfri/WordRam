module

public import WordRAM.Std.LimbsBits

/-!
# Shifts of long numbers

The numbers and the lists `toLimbs b k V` are those of `WordRAM/Std/LimbsBits.lean`. The
procedures: the shifts by a number of bits given in a word (`limbsShl`, `limbsShr`), and the test
whether a number is below `2 ^ n` (`limbsLtPow`). Each takes `O(k)` steps. The module
`limbsBitsMod` of all the procedures of the two files is at the end of this one; its theorem
`limbsBitsMod_meets` is the result that the other files use.
-/

@[expose] public section

open WordRAM.Sep

namespace WordRAM.Std

/-! ### Shifts -/

theorem shl_lt {x s b w : ℕ} (hx : x < 2 ^ b) (hs : s ≤ b) (hbw : 2 * b ≤ w) :
    x <<< s < 2 ^ w := by
  rw [Nat.shiftLeft_eq]
  calc x * 2 ^ s < 2 ^ b * 2 ^ b :=
        Nat.mul_lt_mul_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) hs) (Nat.two_pow_pos _)
    _ = 2 ^ (2 * b) := by rw [← pow_add, two_mul]
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hbw

/-- Limb `i` of `V >>> n`, from the limbs `i + n / b` and `i + n / b + 1` of `V`. -/
theorem limb_shr (V n b i : ℕ) (hb : 0 < b) :
    (V >>> n) / 2 ^ (b * i) % 2 ^ b =
      ((V / 2 ^ (b * (i + n / b)) % 2 ^ b) >>> (n % b)) |||
        (((V / 2 ^ (b * (i + n / b + 1)) % 2 ^ b) <<< (b - n % b)) % 2 ^ b) := by
  have hn := Nat.div_add_mod n b
  have hr := Nat.mod_lt n hb
  have e1 : b * (i + n / b) = b * i + b * (n / b) := by ring
  have e2 : b * (i + n / b + 1) = b * i + b * (n / b) + b := by ring
  rw [e1, e2]
  refine Nat.eq_of_testBit_eq fun u => ?_
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_shiftRight,
    Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hu : u < b
  · by_cases hru : n % b + u < b
    · have hidx : n + (u + b * i) = n % b + u + (b * i + b * (n / b)) := by wr_omega
      simp [hu, hru, hidx, show ¬ b - n % b ≤ u by wr_omega]
    · have hidx : n + (u + b * i) = u - (b - n % b) + (b * i + b * (n / b) + b) := by wr_omega
      simp [hu, hru, hidx, show b - n % b ≤ u by wr_omega, show u - (b - n % b) < b by wr_omega]
  · simp [hu, show ¬ n % b + u < b by wr_omega]

/-- Limb `i` of `V <<< n`, from the limbs `i - n / b` and `i - n / b - 1` of `V` (zero when
`i < n / b`). -/
theorem limb_shl (V n b i : ℕ) (hb : 0 < b) :
    (V <<< n) / 2 ^ (b * i) % 2 ^ b =
      (((if n / b ≤ i then V / 2 ^ (b * (i - n / b)) % 2 ^ b else 0) <<< (n % b)) % 2 ^ b) |||
        ((if n / b < i then V / 2 ^ (b * (i - n / b - 1)) % 2 ^ b else 0) >>> (b - n % b)) := by
  have hn := Nat.div_add_mod n b
  have hr := Nat.mod_lt n hb
  refine Nat.eq_of_testBit_eq fun u => ?_
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_shiftRight,
    Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hu : u < b
  · rcases Nat.lt_trichotomy (n / b) i with hq | hq | hq
    · obtain ⟨j, rfl⟩ : ∃ j, i = n / b + j + 1 := ⟨i - n / b - 1, by wr_omega⟩
      have e1 : b * (n / b + j + 1) = b * (n / b) + b * j + b := by ring
      have e2 : n / b + j + 1 - n / b = j + 1 := by wr_omega
      have e3 : b * (j + 1) = b * j + b := by ring
      rw [e1, e2, e3, show j + 1 - 1 = j by wr_omega]
      simp only [show n / b ≤ n / b + j + 1 by wr_omega, show n / b < n / b + j + 1 by wr_omega,
        ite_true, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
      by_cases hru : n % b ≤ u
      · have hidx : u + (b * (n / b) + b * j + b) - n = u - n % b + (b * j + b) := by wr_omega
        simp [hu, hru, hidx, show n ≤ u + (b * (n / b) + b * j + b) by wr_omega,
          show u - n % b < b by wr_omega, show ¬ b - n % b + u < b by wr_omega]
      · have hidx : u + (b * (n / b) + b * j + b) - n = b - n % b + u + b * j := by wr_omega
        simp [hu, hru, hidx, show n ≤ u + (b * (n / b) + b * j + b) by wr_omega,
          show b - n % b + u < b by wr_omega]
    · subst hq
      simp only [le_refl, lt_irrefl, ite_true, ite_false, Nat.sub_self, Nat.mul_zero, pow_zero,
        Nat.div_one, Nat.zero_testBit, Bool.or_false, Nat.testBit_mod_two_pow]
      by_cases hru : n % b ≤ u
      · have hidx : u + b * (n / b) - n = u - n % b := by wr_omega
        simp [hu, hru, hidx, show n ≤ u + b * (n / b) by wr_omega, show u - n % b < b by wr_omega]
      · simp [hru, show ¬ n ≤ u + b * (n / b) by wr_omega]
    · have : b * (i + 1) ≤ b * (n / b) := Nat.mul_le_mul_left _ hq
      have e : b * (i + 1) = b * i + b := by ring
      simp [show ¬ n / b ≤ i by wr_omega, show ¬ n / b < i by wr_omega,
        show ¬ n ≤ u + b * i by wr_omega]
  · simp only [hu, decide_false, Bool.false_and, Bool.false_or]
    split_ifs <;> simp [Nat.testBit_mod_two_pow, show ¬ b - n % b + u < b by wr_omega]

wram_def limbsShr (pa, pc, k, n, b) {
  B := 1 <<< b
  q := n / b
  r := n % b
  for i in 0 .. k {
    lo := 0
    hi := 0
    if q < k - i {
      lo := mem[pa + i + q]
    }
    if q < k - i - 1 {
      hi := mem[pa + i + q + 1]
    }
    mem[pc + i] := (lo >>> r) ||| ((hi <<< (b - r)) % B)
  }
  return 0
}

/-- Shift the number at `pa`, of `k` limbs, right by `n` bits, into the `k` cells at `pc`. -/
def limbsShrSpec (w : ℕ) : Spec (ℕ × List ℕ × ℕ × List ℕ) where
  pre := fun (b, xs, n, zs) args => ⨆ (pa : ℕ) (pc : ℕ), ⌜args = [pa, pc, xs.length, n, b] ∧
    zs.length = xs.length ∧ Limbs b xs ∧ 1 ≤ b ∧ 2 * b ≤ w⌝ * Assn.list pa xs * Assn.list pc zs
  post := fun (b, xs, n, _) args v => ⨆ (pa : ℕ) (pc : ℕ), ⌜args = [pa, pc, xs.length, n, b] ∧
    v = 0 ∧ Limbs b (toLimbs b xs.length (Nat.ofDigits (2 ^ b) xs >>> n)) ∧
    Nat.ofDigits (2 ^ b) (toLimbs b xs.length (Nat.ofDigits (2 ^ b) xs >>> n)) =
      Nat.ofDigits (2 ^ b) xs >>> n⌝ *
    Assn.list pa xs * Assn.list pc (toLimbs b xs.length (Nat.ofDigits (2 ^ b) xs >>> n))

theorem limbsShr_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some limbsShr) :
    Meets w p f ((limbsShrSpec w).withCost fun x _ => 65 * x.2.1.length + 40) := by
  sep_enter ⟨b, xs, n, zs⟩
  have h2b := two_le_pow h_2
  have h2bw := pow_lt_pow_w h_2 h_3
  sep_step
  sep_step
  sep_step
  sep_for (fun i (t : ℕ × ℕ) => ⟨[pa, pc, xs.length, n, b, 2 ^ b, n / b, n % b, i, t.1, t.2],
    i ≤ xs.length, 55 * (xs.length - i) + 5,
    [Assn.list pa xs, Assn.list pc (toLimbs b i (Nat.ofDigits (2 ^ b) xs >>> n) ++ zs.drop i)]⟩)
    with ⟨t₁, t₂⟩
  · have hs := set_toLimbs (b := b) (V := Nat.ofDigits (2 ^ b) xs >>> n) (zs := zs) (i := i)
      (by wr_omega)
    rw [limb_shr _ _ _ _ (by wr_omega), ← getD_eq_limb h_1, ← getD_eq_limb h_1] at hs
    by_cases c₁ : n / b < xs.length - i
    · rw [List.getD_eq_getElem xs 0 (show i + n / b < xs.length by wr_omega)] at hs
      by_cases c₂ : n / b < xs.length - i - 1
      · rw [List.getD_eq_getElem xs 0 (show i + n / b + 1 < xs.length by wr_omega)] at hs
        have hw := shl_lt (h_1 _ (List.getElem_mem (show i + n / b + 1 < xs.length by wr_omega)))
          (Nat.sub_le b (n % b)) h_3
        sep_run
      · rw [List.getD_eq_default xs 0 (show xs.length ≤ i + n / b + 1 by wr_omega)] at hs
        sep_run
    · rw [List.getD_eq_default xs 0 (show xs.length ≤ i + n / b by wr_omega),
        List.getD_eq_default xs 0 (show xs.length ≤ i + n / b + 1 by wr_omega)] at hs
      sep_run
  · have hl := toLimbs_append_drop (b := b) (V := Nat.ofDigits (2 ^ b) xs >>> n) (zs := zs) h
    have hv := ofDigits_toLimbs b xs.length (Nat.ofDigits (2 ^ b) xs >>> n)
    rw [Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.shiftRight_le _ _) (ofDigits_lt_pow h_1))] at hv
    have hL := limbs_toLimbs b xs.length (Nat.ofDigits (2 ^ b) xs >>> n)
    sep_run

wram_def limbsShl (pa, pc, k, n, b) {
  B := 1 <<< b
  q := n / b
  r := n % b
  for i in 0 .. k {
    hi := 0
    lo := 0
    if q < i + 1 {
      hi := mem[pa + i - q]
    }
    if q < i {
      lo := mem[pa + i - q - 1]
    }
    mem[pc + i] := ((hi <<< r) % B) ||| (lo >>> (b - r))
  }
  return 0
}

/-- Shift the number at `pa`, of `k` limbs, left by `n` bits, into the `k` cells at `pc`: the
bits that go past `k` limbs are lost. -/
def limbsShlSpec (w : ℕ) : Spec (ℕ × List ℕ × ℕ × List ℕ) where
  pre := fun (b, xs, n, zs) args => ⨆ (pa : ℕ) (pc : ℕ), ⌜args = [pa, pc, xs.length, n, b] ∧
    zs.length = xs.length ∧ Limbs b xs ∧ 1 ≤ b ∧ 2 * b ≤ w⌝ * Assn.list pa xs * Assn.list pc zs
  post := fun (b, xs, n, _) args v => ⨆ (pa : ℕ) (pc : ℕ), ⌜args = [pa, pc, xs.length, n, b] ∧
    v = 0 ∧ Limbs b (toLimbs b xs.length (Nat.ofDigits (2 ^ b) xs <<< n)) ∧
    Nat.ofDigits (2 ^ b) (toLimbs b xs.length (Nat.ofDigits (2 ^ b) xs <<< n)) =
      (Nat.ofDigits (2 ^ b) xs <<< n) % 2 ^ (b * xs.length)⌝ *
    Assn.list pa xs * Assn.list pc (toLimbs b xs.length (Nat.ofDigits (2 ^ b) xs <<< n))

theorem limbsShl_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some limbsShl) :
    Meets w p f ((limbsShlSpec w).withCost fun x _ => 65 * x.2.1.length + 40) := by
  sep_enter ⟨b, xs, n, zs⟩
  have h2b := two_le_pow h_2
  have h2bw := pow_lt_pow_w h_2 h_3
  have hr : n % b ≤ b := Nat.le_of_lt (Nat.mod_lt n (by wr_omega))
  sep_step
  sep_step
  sep_step
  sep_for (fun i (t : ℕ × ℕ) => ⟨[pa, pc, xs.length, n, b, 2 ^ b, n / b, n % b, i, t.1, t.2],
    i ≤ xs.length, 55 * (xs.length - i) + 5,
    [Assn.list pa xs, Assn.list pc (toLimbs b i (Nat.ofDigits (2 ^ b) xs <<< n) ++ zs.drop i)]⟩)
    with ⟨t₁, t₂⟩
  · have hs := set_toLimbs (b := b) (V := Nat.ofDigits (2 ^ b) xs <<< n) (zs := zs) (i := i)
      (by wr_omega)
    rw [limb_shl _ _ _ _ (by wr_omega)] at hs
    by_cases c₁ : n / b ≤ i
    · simp only [c₁, ↓reduceIte] at hs
      rw [← getD_eq_limb h_1,
        List.getD_eq_getElem xs 0 (show i - n / b < xs.length by sep_omega)] at hs
      have hw := shl_lt (h_1 _ (List.getElem_mem (show i - n / b < xs.length by sep_omega))) hr h_3
      by_cases c₂ : n / b < i
      · simp only [c₂, ↓reduceIte] at hs
        rw [← getD_eq_limb h_1,
          List.getD_eq_getElem xs 0 (show i - n / b - 1 < xs.length by sep_omega)] at hs
        sep_run
      · simp only [c₂, ↓reduceIte] at hs
        sep_run
    · simp only [c₁, show ¬ n / b < i by wr_omega, ↓reduceIte] at hs
      sep_run
  · have hl := toLimbs_append_drop (b := b) (V := Nat.ofDigits (2 ^ b) xs <<< n) (zs := zs) h
    have hv := ofDigits_toLimbs b xs.length (Nat.ofDigits (2 ^ b) xs <<< n)
    have hL := limbs_toLimbs b xs.length (Nat.ofDigits (2 ^ b) xs <<< n)
    sep_run

/-! ### Test against a power of two -/

/-- **One more limb below `2 ^ n`.** With `A < 2 ^ m`, the number `A + 2 ^ m * x` is below `2 ^ n`
exactly when `A` is and the bits of `x` from place `n - m` on are zero. -/
theorem lt_pow_step {A x m n : ℕ} (hA : A < 2 ^ m) :
    A + 2 ^ m * x < 2 ^ n ↔ A < 2 ^ n ∧ x >>> (n - m) = 0 := by
  rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)]
  rcases le_or_gt m n with hmn | hmn
  · have hp : 2 ^ n = 2 ^ m * 2 ^ (n - m) := by rw [← pow_add, Nat.add_sub_cancel' hmn]
    have hm : 2 ^ m ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hmn
    constructor
    · intro h
      exact ⟨by wr_omega, Nat.lt_of_mul_lt_mul_left (a := 2 ^ m) (by wr_omega)⟩
    · rintro ⟨-, h⟩
      have := Nat.mul_le_mul_left (2 ^ m) (show x + 1 ≤ 2 ^ (n - m) by wr_omega)
      rw [Nat.mul_add, Nat.mul_one] at this
      wr_omega
  · have hm : 2 ^ n < 2 ^ m := Nat.pow_lt_pow_right (by norm_num) hmn
    rw [show n - m = 0 by wr_omega, pow_zero]
    constructor
    · intro h
      refine ⟨by wr_omega, ?_⟩
      by_contra hx
      have := Nat.le_mul_of_pos_right (2 ^ m) (show 0 < x by wr_omega)
      wr_omega
    · rintro ⟨h, hx⟩
      rw [show x = 0 by wr_omega, Nat.mul_zero, Nat.add_zero]
      exact h

wram_def limbsLtPow (pa, k, n, b) {
  r := 1
  for i in 0 .. k {
    if mem[pa + i] >>> n {
      r := 0
    }
    n := n - b
  }
  return r
}

/-- Is the number at `pa`, of `k` limbs, below `2 ^ n`? The answer is `1` or `0`. -/
def limbsLtPowSpec (w : ℕ) : Spec (ℕ × List ℕ × ℕ) where
  pre := fun (b, xs, n) args => ⨆ (pa : ℕ), ⌜args = [pa, xs.length, n, b] ∧ Limbs b xs ∧
    1 < 2 ^ w⌝ * Assn.list pa xs
  post := fun (b, xs, n) args v => ⨆ (pa : ℕ), ⌜args = [pa, xs.length, n, b] ∧
    v = if Nat.ofDigits (2 ^ b) xs < 2 ^ n then 1 else 0⌝ * Assn.list pa xs

theorem ofDigits_take_succ_lt {b : ℕ} {xs : List ℕ} (h : Limbs b xs) {i : ℕ} (hi : i < xs.length)
    (n : ℕ) :
    Nat.ofDigits (2 ^ b) (xs.take (i + 1)) < 2 ^ n ↔
      Nat.ofDigits (2 ^ b) (xs.take i) < 2 ^ n ∧ xs[i] >>> (n - b * i) = 0 := by
  have hA := ofDigits_lt_pow (b := b) (xs := xs.take i) fun x hx => h x (List.mem_of_mem_take hx)
  rw [List.length_take, Nat.min_eq_left (by wr_omega)] at hA
  rw [ofDigits_take_succ _ hi, List.getD_eq_getElem _ _ hi, ← pow_mul]
  exact lt_pow_step hA

theorem limbsLtPow_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some limbsLtPow) :
    Meets w p f ((limbsLtPowSpec w).withCost fun x _ => 40 * x.2.1.length + 20) := by
  sep_enter ⟨b, xs, n⟩
  sep_step
  sep_for fun i => ⟨[pa, xs.length, n - b * i, b,
      if Nat.ofDigits (2 ^ b) (xs.take i) < 2 ^ n then 1 else 0, i], i ≤ xs.length,
    30 * (xs.length - i) + 5, [Assn.list pa xs]⟩
  · have hz := ofDigits_take_succ_lt h hhi n
    have hn : n - b * i - b = n - b * (i + 1) := by rw [Nat.mul_succ]; wr_omega
    sep_run
  · rw [List.take_of_length_le le_rfl]
    sep_run

/-! ### Costs in `O` form -/

section CostO

variable {w : ℕ} {p : Program} {f : ℕ}

theorem limbsShr_meetsO (hp : p.procs[f]? = some limbsShr) :
    MeetsO w p f (limbsShrSpec w) fun x _ => x.2.1.length + 1 :=
  MeetsO.of_meets (limbsShr_meets hp) ⟨65, fun _ => by dsimp only; wr_omega⟩

theorem limbsShl_meetsO (hp : p.procs[f]? = some limbsShl) :
    MeetsO w p f (limbsShlSpec w) fun x _ => x.2.1.length + 1 :=
  MeetsO.of_meets (limbsShl_meets hp) ⟨65, fun _ => by dsimp only; wr_omega⟩

theorem limbsLtPow_meetsO (hp : p.procs[f]? = some limbsLtPow) :
    MeetsO w p f (limbsLtPowSpec w) fun x _ => x.2.1.length + 1 :=
  MeetsO.of_meets (limbsLtPow_meets hp) ⟨40, fun _ => by dsimp only; wr_omega⟩

end CostO

/-! ### The module -/

/-- The small operations on long numbers, by name. None of them calls another. -/
def limbsBitsMod : Module String := ⟨[("limbsIsZero", fun _ => limbsIsZero),
  ("limbsEq", fun _ => limbsEq), ("limbsOfWord", fun _ => limbsOfWord),
  ("limbsTrunc", fun _ => limbsTrunc), ("limbsAnd", fun _ => limbsAnd),
  ("limbsOr", fun _ => limbsOr), ("limbsXor", fun _ => limbsXor), ("limbsShr", fun _ => limbsShr),
  ("limbsShl", fun _ => limbsShl), ("limbsLtPow", fun _ => limbsLtPow)]⟩

/-- In every program that places `limbsBitsMod`, each of its procedures takes `O(k)` steps. -/
theorem limbsBitsMod_meets {w : ℕ} {p : Program} {idx : String → ℕ} (hw : 1 < 2 ^ w)
    (hp : limbsBitsMod.Placed p idx) :
    MeetsO w p (idx "limbsIsZero") (limbsIsZeroSpec w) (fun x _ => x.2.length + 1) ∧
    MeetsO w p (idx "limbsEq") (limbsEqSpec w) (fun x _ => x.2.1.length + 1) ∧
    MeetsO w p (idx "limbsOfWord") (limbsOfWordSpec w) (fun x _ => x.2.2.length + 1) ∧
    MeetsO w p (idx "limbsTrunc") (limbsTruncSpec w) (fun x _ => x.2.2.length + 1) ∧
    MeetsO w p (idx "limbsAnd") limbsAndSpec (fun x _ => x.2.1.length + 1) ∧
    MeetsO w p (idx "limbsOr") limbsOrSpec (fun x _ => x.2.1.length + 1) ∧
    MeetsO w p (idx "limbsXor") limbsXorSpec (fun x _ => x.2.1.length + 1) ∧
    MeetsO w p (idx "limbsShr") (limbsShrSpec w) (fun x _ => x.2.1.length + 1) ∧
    MeetsO w p (idx "limbsShl") (limbsShlSpec w) (fun x _ => x.2.1.length + 1) ∧
    MeetsO w p (idx "limbsLtPow") (limbsLtPowSpec w) (fun x _ => x.2.1.length + 1) :=
  ⟨limbsIsZero_meetsO (hp.get (n := "limbsIsZero") (b := fun _ => limbsIsZero)
      (by simp [limbsBitsMod])),
    limbsEq_meetsO (hp.get (n := "limbsEq") (b := fun _ => limbsEq) (by simp [limbsBitsMod])),
    limbsOfWord_meetsO (hp.get (n := "limbsOfWord") (b := fun _ => limbsOfWord)
      (by simp [limbsBitsMod])),
    limbsTrunc_meetsO (hp.get (n := "limbsTrunc") (b := fun _ => limbsTrunc)
      (by simp [limbsBitsMod])),
    limbsAnd_meetsO hw (hp.get (n := "limbsAnd") (b := fun _ => limbsAnd) (by simp [limbsBitsMod])),
    limbsOr_meetsO hw (hp.get (n := "limbsOr") (b := fun _ => limbsOr) (by simp [limbsBitsMod])),
    limbsXor_meetsO hw (hp.get (n := "limbsXor") (b := fun _ => limbsXor) (by simp [limbsBitsMod])),
    limbsShr_meetsO (hp.get (n := "limbsShr") (b := fun _ => limbsShr) (by simp [limbsBitsMod])),
    limbsShl_meetsO (hp.get (n := "limbsShl") (b := fun _ => limbsShl) (by simp [limbsBitsMod])),
    limbsLtPow_meetsO (hp.get (n := "limbsLtPow") (b := fun _ => limbsLtPow)
      (by simp [limbsBitsMod]))⟩

end WordRAM.Std
