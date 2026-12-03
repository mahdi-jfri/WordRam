module

public import WordRAM.Std.Limbs
public import WordRAM.Std.Array

/-!
# Small operations on long numbers

The numbers are those of `WordRAM/Std/Limbs.lean`: lists of limbs, lowest first, in base
`2 ^ b`. Most results here are not a limb-by-limb function of the inputs (a shift moves bits
from one limb to the next), so a result is named by its value: `toLimbs b k V` is the list of the
`k` lowest limbs of `V`. `ofDigits_toLimbs` gives its value (`V % 2 ^ (b * k)`) and
`toLimbs_ofDigits` says that every list of `k` limbs is `toLimbs` of its value.

The procedures: the test for zero (`limbsIsZero`), equality (`limbsEq`), a word as a number
(`limbsOfWord`), a number cut or padded to `k` limbs (`limbsTrunc`), the bitwise `and`, `or` and
`xor` (`limbsAnd`, `limbsOr`, `limbsXor`). The shifts and the test against a power of two are in
`WordRAM/Std/LimbsShift.lean`, with the module `limbsBitsMod` of the procedures of both files. A
copy is the procedure `copy` of `WordRAM/Std/Array.lean`. Each takes `O(k)` steps.

Every specification names the base `b` in its value, also when the procedure does not read
it. A caller's step then finds `b` from its hypothesis `Limbs b xs` when the pre has that fact,
and else (`limbsIsZero`) the caller gives it with `sep_step from (b, _)`.
-/

@[expose] public section

open WordRAM.Sep

namespace WordRAM.Std

/-! ### The list of a value -/

/-- The `k` lowest limbs of `V`, in base `2 ^ b`, lowest first. -/
def toLimbs (b k V : ℕ) : List ℕ := (List.range k).map fun i => V / 2 ^ (b * i) % 2 ^ b

@[sep_len] theorem length_toLimbs (b k V : ℕ) : (toLimbs b k V).length = k := by simp [toLimbs]

theorem getElem_toLimbs {b k V i : ℕ} (h : i < (toLimbs b k V).length) :
    (toLimbs b k V)[i] = V / 2 ^ (b * i) % 2 ^ b := by simp [toLimbs]

theorem toLimbs_succ (b k V : ℕ) :
    toLimbs b (k + 1) V = toLimbs b k V ++ [V / 2 ^ (b * k) % 2 ^ b] := by
  simp [toLimbs, List.range_succ]

theorem limbs_toLimbs (b k V : ℕ) : Limbs b (toLimbs b k V) := by
  intro x hx
  simp only [toLimbs, List.mem_map] at hx
  obtain ⟨_, _, rfl⟩ := hx
  exact Nat.mod_lt _ (Nat.two_pow_pos b)

/-- **The value of `toLimbs`.** -/
theorem ofDigits_toLimbs (b k V : ℕ) :
    Nat.ofDigits (2 ^ b) (toLimbs b k V) = V % 2 ^ (b * k) := by
  induction k with
  | zero => simp [toLimbs, Nat.mod_one]
  | succ k ih =>
    rw [toLimbs_succ, Nat.ofDigits_append, ih, Nat.ofDigits_singleton, length_toLimbs, ← pow_mul,
      Nat.mul_succ, pow_add, Nat.mod_mul]

/-- Limb `i` of a number is its digit `i`, also past the end of the list. -/
theorem getD_eq_limb {b : ℕ} {xs : List ℕ} (h : Limbs b xs) (i : ℕ) :
    xs.getD i 0 = Nat.ofDigits (2 ^ b) xs / 2 ^ (b * i) % 2 ^ b := by
  induction xs generalizing i with
  | nil => simp
  | cons x l ih =>
    have hx : x < 2 ^ b := h x (by simp)
    have hl : Limbs b l := fun y hy => h y (by simp [hy])
    rw [Nat.ofDigits_cons]
    cases i with
    | zero => simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
    | succ i =>
      rw [List.getD_cons_succ, ih hl i, Nat.mul_succ, pow_add, mul_comm (2 ^ (b * i)),
        ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos b),
        Nat.div_eq_of_lt hx, zero_add]

theorem getElem_eq_limb {b : ℕ} {xs : List ℕ} (h : Limbs b xs) {i : ℕ} (hi : i < xs.length) :
    xs[i] = Nat.ofDigits (2 ^ b) xs / 2 ^ (b * i) % 2 ^ b := by
  rw [← getD_eq_limb h, List.getD_eq_getElem _ _ hi]

/-- **Every list of limbs is `toLimbs` of its value.** -/
theorem toLimbs_ofDigits {b : ℕ} {xs : List ℕ} (h : Limbs b xs) :
    toLimbs b xs.length (Nat.ofDigits (2 ^ b) xs) = xs := by
  refine List.ext_getElem (length_toLimbs _ _ _) fun i h₁ h₂ => ?_
  rw [getElem_toLimbs, getElem_eq_limb h h₂]

theorem ofDigits_lt_pow {b : ℕ} {xs : List ℕ} (h : Limbs b xs) :
    Nat.ofDigits (2 ^ b) xs < 2 ^ (b * xs.length) := by
  conv_lhs => rw [← toLimbs_ofDigits h, ofDigits_toLimbs]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

/-- The loop invariant of a procedure that writes the limbs of `V` one by one. -/
theorem set_toLimbs {b i V : ℕ} {zs : List ℕ} (hi : i < zs.length) :
    (toLimbs b i V ++ zs.drop i).set i (V / 2 ^ (b * i) % 2 ^ b) =
      toLimbs b (i + 1) V ++ zs.drop (i + 1) := by
  rw [set_append_drop (length_toLimbs b i V) hi, toLimbs_succ]

theorem toLimbs_append_drop {b k V : ℕ} {zs : List ℕ} (h : zs.length = k) :
    toLimbs b k V ++ zs.drop k = toLimbs b k V := by
  rw [List.drop_of_length_le (by wr_omega), List.append_nil]

/-! ### Test for zero -/

wram_def limbsIsZero (pa, k) {
  r := 1
  for i in 0 .. k {
    if mem[pa + i] {
      r := 0
    }
  }
  return r
}

/-- Is the number at `pa`, of `k` limbs, zero? The answer is `1` or `0`. -/
def limbsIsZeroSpec (w : ℕ) : Spec (ℕ × List ℕ) where
  pre := fun (_, xs) args => ⨆ (pa : ℕ), ⌜args = [pa, xs.length] ∧ 1 < 2 ^ w⌝ * Assn.list pa xs
  post := fun (b, xs) args v => ⨆ (pa : ℕ), ⌜args = [pa, xs.length] ∧
    v = if Nat.ofDigits (2 ^ b) xs = 0 then 1 else 0⌝ * Assn.list pa xs

theorem ofDigits_take_succ_eq_zero (b : ℕ) {xs : List ℕ} {i : ℕ} (hi : i < xs.length) :
    Nat.ofDigits (2 ^ b) (xs.take (i + 1)) = 0 ↔
      Nat.ofDigits (2 ^ b) (xs.take i) = 0 ∧ xs[i] = 0 := by
  rw [ofDigits_take_succ _ hi, List.getD_eq_getElem _ _ hi]
  simp [Nat.add_eq_zero_iff]

theorem limbsIsZero_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some limbsIsZero) :
    Meets w p f ((limbsIsZeroSpec w).withCost fun x _ => 30 * x.2.length + 20) := by
  sep_enter ⟨b, xs⟩
  sep_step
  sep_for fun i => ⟨[pa, xs.length,
      if Nat.ofDigits (2 ^ b) (xs.take i) = 0 then 1 else 0, i], i ≤ xs.length,
    20 * (xs.length - i) + 5, [Assn.list pa xs]⟩
  · have hz := ofDigits_take_succ_eq_zero b hhi
    sep_run
  · sep_run

/-! ### Equality -/

wram_def limbsEq (pa, pb, k) {
  r := 1
  for i in 0 .. k {
    if mem[pa + i] ^^^ mem[pb + i] {
      r := 0
    }
  }
  return r
}

/-- Are the numbers at `pa` and `pb`, of `k` limbs each, equal? The answer is `1` or `0`. -/
def limbsEqSpec (w : ℕ) : Spec (ℕ × List ℕ × List ℕ) where
  pre := fun (b, xs, ys) args => ⨆ (pa : ℕ) (pb : ℕ), ⌜args = [pa, pb, xs.length] ∧
    ys.length = xs.length ∧ Limbs b xs ∧ Limbs b ys ∧ 1 < 2 ^ w⌝ *
    Assn.list pa xs * Assn.list pb ys
  post := fun (b, xs, ys) args v => ⨆ (pa : ℕ) (pb : ℕ), ⌜args = [pa, pb, xs.length] ∧
    v = if Nat.ofDigits (2 ^ b) xs = Nat.ofDigits (2 ^ b) ys then 1 else 0⌝ *
    Assn.list pa xs * Assn.list pb ys

theorem xor_eq_zero_iff {x y : ℕ} : x ^^^ y = 0 ↔ x = y := by
  refine ⟨fun h => ?_, fun h => h ▸ Nat.xor_self x⟩
  rw [← Nat.xor_zero x, ← Nat.xor_self y, ← Nat.xor_assoc, h, Nat.zero_xor]

theorem take_succ_eq_iff {xs ys : List ℕ} {i : ℕ} (hi : i < xs.length)
    (hl : ys.length = xs.length) :
    xs.take (i + 1) = ys.take (i + 1) ↔ xs.take i = ys.take i ∧ xs[i] = ys[i]'(by wr_omega) := by
  rw [List.take_succ_eq_append_getElem hi, List.take_succ_eq_append_getElem (by wr_omega)]
  constructor
  · intro h
    obtain ⟨h₁, h₂⟩ := List.append_inj h (by simp; wr_omega)
    exact ⟨h₁, by simpa using h₂⟩
  · rintro ⟨h₁, h₂⟩
    rw [h₁, h₂]

/-- Two numbers of the same length are equal exactly when their lists are. -/
theorem ofDigits_eq_iff {b : ℕ} {xs ys : List ℕ} (hx : Limbs b xs) (hy : Limbs b ys)
    (hl : ys.length = xs.length) :
    Nat.ofDigits (2 ^ b) xs = Nat.ofDigits (2 ^ b) ys ↔ xs = ys := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  rw [← toLimbs_ofDigits hx, ← toLimbs_ofDigits hy, h, hl]

theorem limbsEq_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some limbsEq) :
    Meets w p f ((limbsEqSpec w).withCost fun x _ => 30 * x.2.1.length + 20) := by
  sep_enter ⟨b, xs, ys⟩
  sep_step
  sep_for fun i => ⟨[pa, pb, xs.length, if xs.take i = ys.take i then 1 else 0, i],
    i ≤ xs.length, 20 * (xs.length - i) + 5, [Assn.list pa xs, Assn.list pb ys]⟩
  · have hz := take_succ_eq_iff hhi h
    sep_run
    · have hne : xs[i] ≠ ys[i] := fun e => hcond (xor_eq_zero_iff.2 e)
      simp [hz, hne]
    · simp [hz, xor_eq_zero_iff.1 hcond]
  · have he := ofDigits_eq_iff h_1 h_2 h
    rw [List.take_of_length_le le_rfl, List.take_of_length_le (by wr_omega)]
    sep_run

/-! ### A word as a number -/

wram_def limbsOfWord (pc, k, x, b) {
  B := 1 <<< b
  for i in 0 .. k {
    mem[pc + i] := x % B
    x := x / B
  }
  return 0
}

/-- Write the `k` lowest limbs of the word `x` in the `k` cells at `pc`. With `x < 2 ^ b` this
sets the number to the constant `x`. -/
def limbsOfWordSpec (w : ℕ) : Spec (ℕ × ℕ × List ℕ) where
  pre := fun (b, x, zs) args => ⨆ (pc : ℕ), ⌜args = [pc, zs.length, x, b] ∧ b < w⌝ *
    Assn.list pc zs
  post := fun (b, x, zs) args v => ⨆ (pc : ℕ), ⌜args = [pc, zs.length, x, b] ∧ v = 0 ∧
    Limbs b (toLimbs b zs.length x) ∧
    Nat.ofDigits (2 ^ b) (toLimbs b zs.length x) = x % 2 ^ (b * zs.length)⌝ *
    Assn.list pc (toLimbs b zs.length x)

theorem div_pow_succ (x b i : ℕ) : x / 2 ^ (b * i) / 2 ^ b = x / 2 ^ (b * (i + 1)) := by
  rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.mul_succ]

theorem limbsOfWord_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some limbsOfWord) :
    Meets w p f ((limbsOfWordSpec w).withCost fun x _ => 30 * x.2.2.length + 20) := by
  sep_enter ⟨b, x, zs⟩
  have hbw : 2 ^ b < 2 ^ w := Nat.pow_lt_pow_right (by norm_num) h
  have hw : 1 < 2 ^ w := Nat.one_lt_two_pow (by wr_omega)
  sep_step
  sep_for fun i => ⟨[pc, zs.length, x / 2 ^ (b * i), b, 2 ^ b, i], i ≤ zs.length,
    20 * (zs.length - i) + 5, [Assn.list pc (toLimbs b i x ++ zs.drop i)]⟩
  · have hd := div_pow_succ x b i
    have hs := set_toLimbs (b := b) (V := x) hhi
    sep_run
  · have hl := toLimbs_append_drop (b := b) (V := x) (zs := zs) rfl
    have hv := ofDigits_toLimbs b zs.length x
    have hL := limbs_toLimbs b zs.length x
    sep_run

/-! ### Truncation -/

wram_def limbsTrunc (pa, m, pc, k) {
  for i in 0 .. k {
    if i < m {
      mem[pc + i] := mem[pa + i]
    } else {
      mem[pc + i] := 0
    }
  }
  return 0
}

/-- Write the number at `pa`, of `m` limbs, in the `k` cells at `pc`: its lowest `k` limbs, with
zeros above `m`. The value is the number modulo `2 ^ (b * k)`. -/
def limbsTruncSpec (w : ℕ) : Spec (ℕ × List ℕ × List ℕ) where
  pre := fun (b, xs, zs) args => ⨆ (pa : ℕ) (pc : ℕ), ⌜args = [pa, xs.length, pc, zs.length] ∧
    Limbs b xs ∧ 1 < 2 ^ w⌝ * Assn.list pa xs * Assn.list pc zs
  post := fun (b, xs, zs) args v => ⨆ (pa : ℕ) (pc : ℕ),
    ⌜args = [pa, xs.length, pc, zs.length] ∧ v = 0 ∧
      Limbs b (toLimbs b zs.length (Nat.ofDigits (2 ^ b) xs)) ∧
      Nat.ofDigits (2 ^ b) (toLimbs b zs.length (Nat.ofDigits (2 ^ b) xs)) =
        Nat.ofDigits (2 ^ b) xs % 2 ^ (b * zs.length)⌝ *
    Assn.list pa xs * Assn.list pc (toLimbs b zs.length (Nat.ofDigits (2 ^ b) xs))

theorem limbsTrunc_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some limbsTrunc) :
    Meets w p f ((limbsTruncSpec w).withCost fun x _ => 30 * x.2.2.length + 20) := by
  sep_enter ⟨b, xs, zs⟩
  sep_for fun i => ⟨[pa, xs.length, pc, zs.length, i], i ≤ zs.length,
    20 * (zs.length - i) + 5,
    [Assn.list pa xs, Assn.list pc (toLimbs b i (Nat.ofDigits (2 ^ b) xs) ++ zs.drop i)]⟩
  · have hs := set_toLimbs (b := b) (V := Nat.ofDigits (2 ^ b) xs) hhi
    have hg := getD_eq_limb h i
    sep_step
    · have hx := getElem_eq_limb h hcond
      sep_run
    · rw [List.getD_eq_default _ _ (by wr_omega)] at hg
      rw [hg]
      sep_run
  · have hl := toLimbs_append_drop (b := b) (V := Nat.ofDigits (2 ^ b) xs) (zs := zs) rfl
    have hv := ofDigits_toLimbs b zs.length (Nat.ofDigits (2 ^ b) xs)
    have hL := limbs_toLimbs b zs.length (Nat.ofDigits (2 ^ b) xs)
    sep_run

/-! ### Bitwise operations -/

/-- Limb `i` of `V &&& W` is the `and` of the limbs `i`. The same for `|||` and `^^^`. -/
theorem limb_land (V W m b : ℕ) :
    (V &&& W) / 2 ^ m % 2 ^ b = (V / 2 ^ m % 2 ^ b) &&& (W / 2 ^ m % 2 ^ b) :=
  Nat.eq_of_testBit_eq fun i => by
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_and]
    cases decide (i < b) <;> simp

theorem limb_lor (V W m b : ℕ) :
    (V ||| W) / 2 ^ m % 2 ^ b = (V / 2 ^ m % 2 ^ b) ||| (W / 2 ^ m % 2 ^ b) :=
  Nat.eq_of_testBit_eq fun i => by
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_or]
    cases decide (i < b) <;> simp

theorem limb_lxor (V W m b : ℕ) :
    (V ^^^ W) / 2 ^ m % 2 ^ b = (V / 2 ^ m % 2 ^ b) ^^^ (W / 2 ^ m % 2 ^ b) :=
  Nat.eq_of_testBit_eq fun i => by
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_xor]
    cases decide (i < b) <;> simp

/-- **The limb-by-limb `and` is the `and` of the numbers.** -/
theorem zipWith_land {b : ℕ} {xs ys : List ℕ} (hx : Limbs b xs) (hy : Limbs b ys)
    (hl : ys.length = xs.length) :
    List.zipWith (· &&& ·) xs ys =
      toLimbs b xs.length (Nat.ofDigits (2 ^ b) xs &&& Nat.ofDigits (2 ^ b) ys) := by
  refine List.ext_getElem (by simp [hl, length_toLimbs]) fun i h₁ h₂ => ?_
  rw [List.getElem_zipWith, getElem_toLimbs, limb_land, ← getElem_eq_limb hx,
    ← getElem_eq_limb hy]

theorem zipWith_lor {b : ℕ} {xs ys : List ℕ} (hx : Limbs b xs) (hy : Limbs b ys)
    (hl : ys.length = xs.length) :
    List.zipWith (· ||| ·) xs ys =
      toLimbs b xs.length (Nat.ofDigits (2 ^ b) xs ||| Nat.ofDigits (2 ^ b) ys) := by
  refine List.ext_getElem (by simp [hl, length_toLimbs]) fun i h₁ h₂ => ?_
  rw [List.getElem_zipWith, getElem_toLimbs, limb_lor, ← getElem_eq_limb hx,
    ← getElem_eq_limb hy]

theorem zipWith_lxor {b : ℕ} {xs ys : List ℕ} (hx : Limbs b xs) (hy : Limbs b ys)
    (hl : ys.length = xs.length) :
    List.zipWith (· ^^^ ·) xs ys =
      toLimbs b xs.length (Nat.ofDigits (2 ^ b) xs ^^^ Nat.ofDigits (2 ^ b) ys) := by
  refine List.ext_getElem (by simp [hl, length_toLimbs]) fun i h₁ h₂ => ?_
  rw [List.getElem_zipWith, getElem_toLimbs, limb_lxor, ← getElem_eq_limb hx,
    ← getElem_eq_limb hy]

/-! ### The bitwise procedures -/

wram_def limbsAnd (pa, pb, pc, k) {
  for i in 0 .. k {
    mem[pc + i] := mem[pa + i] &&& mem[pb + i]
  }
  return 0
}

/-- The bitwise `and` of the numbers at `pa` and `pb`, of `k` limbs each, into the `k` cells at
`pc`. -/
def limbsAndSpec : Spec (ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (b, xs, ys, zs) args => ⨆ (pa : ℕ) (pb : ℕ) (pc : ℕ),
    ⌜args = [pa, pb, pc, xs.length] ∧ ys.length = xs.length ∧ zs.length = xs.length ∧
      Limbs b xs ∧ Limbs b ys⌝ * Assn.list pa xs * Assn.list pb ys * Assn.list pc zs
  post := fun (b, xs, ys, _) args v => ⨆ (pa : ℕ) (pb : ℕ) (pc : ℕ),
    ⌜args = [pa, pb, pc, xs.length] ∧ v = 0 ∧
      Limbs b (toLimbs b xs.length (Nat.ofDigits (2 ^ b) xs &&& Nat.ofDigits (2 ^ b) ys)) ∧
      Nat.ofDigits (2 ^ b) (toLimbs b xs.length (Nat.ofDigits (2 ^ b) xs &&& Nat.ofDigits (2 ^ b) ys)) =
        Nat.ofDigits (2 ^ b) xs &&& Nat.ofDigits (2 ^ b) ys⌝ *
    Assn.list pa xs * Assn.list pb ys *
      Assn.list pc (toLimbs b xs.length (Nat.ofDigits (2 ^ b) xs &&& Nat.ofDigits (2 ^ b) ys))

theorem limbsAnd_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some limbsAnd) :
    Meets w p f (limbsAndSpec.withCost fun x _ => 25 * x.2.1.length + 15) := by
  sep_enter ⟨b, xs, ys, zs⟩
  sep_for fun i => ⟨[pa, pb, pc, xs.length, i], i ≤ xs.length, 15 * (xs.length - i) + 5,
    [Assn.list pa xs, Assn.list pb ys,
      Assn.list pc (toLimbs b i (Nat.ofDigits (2 ^ b) xs &&& Nat.ofDigits (2 ^ b) ys) ++ zs.drop i)]⟩
  · have hs := set_toLimbs (b := b) (V := Nat.ofDigits (2 ^ b) xs &&& Nat.ofDigits (2 ^ b) ys)
      (zs := zs) (i := i) (by wr_omega)
    rw [limb_land, ← getElem_eq_limb h_2 hhi, ← getElem_eq_limb h_3 (by wr_omega)] at hs
    sep_run
  · have hl := toLimbs_append_drop (b := b)
      (V := Nat.ofDigits (2 ^ b) xs &&& Nat.ofDigits (2 ^ b) ys) (zs := zs) h_1
    have hv := ofDigits_toLimbs b xs.length (Nat.ofDigits (2 ^ b) xs &&& Nat.ofDigits (2 ^ b) ys)
    rw [Nat.mod_eq_of_lt (Nat.and_lt_two_pow _ (h ▸ ofDigits_lt_pow h_3))] at hv
    have hL := limbs_toLimbs b xs.length (Nat.ofDigits (2 ^ b) xs &&& Nat.ofDigits (2 ^ b) ys)
    sep_run

wram_def limbsOr (pa, pb, pc, k) {
  for i in 0 .. k {
    mem[pc + i] := mem[pa + i] ||| mem[pb + i]
  }
  return 0
}

/-- The bitwise `or` of the numbers at `pa` and `pb`, of `k` limbs each, into the `k` cells at
`pc`. -/
def limbsOrSpec : Spec (ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (b, xs, ys, zs) args => ⨆ (pa : ℕ) (pb : ℕ) (pc : ℕ),
    ⌜args = [pa, pb, pc, xs.length] ∧ ys.length = xs.length ∧ zs.length = xs.length ∧
      Limbs b xs ∧ Limbs b ys⌝ * Assn.list pa xs * Assn.list pb ys * Assn.list pc zs
  post := fun (b, xs, ys, _) args v => ⨆ (pa : ℕ) (pb : ℕ) (pc : ℕ),
    ⌜args = [pa, pb, pc, xs.length] ∧ v = 0 ∧
      Limbs b (toLimbs b xs.length (Nat.ofDigits (2 ^ b) xs ||| Nat.ofDigits (2 ^ b) ys)) ∧
      Nat.ofDigits (2 ^ b) (toLimbs b xs.length (Nat.ofDigits (2 ^ b) xs ||| Nat.ofDigits (2 ^ b) ys)) =
        Nat.ofDigits (2 ^ b) xs ||| Nat.ofDigits (2 ^ b) ys⌝ *
    Assn.list pa xs * Assn.list pb ys *
      Assn.list pc (toLimbs b xs.length (Nat.ofDigits (2 ^ b) xs ||| Nat.ofDigits (2 ^ b) ys))

theorem limbsOr_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some limbsOr) :
    Meets w p f (limbsOrSpec.withCost fun x _ => 25 * x.2.1.length + 15) := by
  sep_enter ⟨b, xs, ys, zs⟩
  sep_for fun i => ⟨[pa, pb, pc, xs.length, i], i ≤ xs.length, 15 * (xs.length - i) + 5,
    [Assn.list pa xs, Assn.list pb ys,
      Assn.list pc (toLimbs b i (Nat.ofDigits (2 ^ b) xs ||| Nat.ofDigits (2 ^ b) ys) ++ zs.drop i)]⟩
  · have hs := set_toLimbs (b := b) (V := Nat.ofDigits (2 ^ b) xs ||| Nat.ofDigits (2 ^ b) ys)
      (zs := zs) (i := i) (by wr_omega)
    rw [limb_lor, ← getElem_eq_limb h_2 hhi, ← getElem_eq_limb h_3 (by wr_omega)] at hs
    sep_run
  · have hl := toLimbs_append_drop (b := b)
      (V := Nat.ofDigits (2 ^ b) xs ||| Nat.ofDigits (2 ^ b) ys) (zs := zs) h_1
    have hv := ofDigits_toLimbs b xs.length (Nat.ofDigits (2 ^ b) xs ||| Nat.ofDigits (2 ^ b) ys)
    rw [Nat.mod_eq_of_lt (Nat.or_lt_two_pow (ofDigits_lt_pow h_2) (h ▸ ofDigits_lt_pow h_3))] at hv
    have hL := limbs_toLimbs b xs.length (Nat.ofDigits (2 ^ b) xs ||| Nat.ofDigits (2 ^ b) ys)
    sep_run

wram_def limbsXor (pa, pb, pc, k) {
  for i in 0 .. k {
    mem[pc + i] := mem[pa + i] ^^^ mem[pb + i]
  }
  return 0
}

/-- The bitwise `xor` of the numbers at `pa` and `pb`, of `k` limbs each, into the `k` cells at
`pc`. -/
def limbsXorSpec : Spec (ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (b, xs, ys, zs) args => ⨆ (pa : ℕ) (pb : ℕ) (pc : ℕ),
    ⌜args = [pa, pb, pc, xs.length] ∧ ys.length = xs.length ∧ zs.length = xs.length ∧
      Limbs b xs ∧ Limbs b ys⌝ * Assn.list pa xs * Assn.list pb ys * Assn.list pc zs
  post := fun (b, xs, ys, _) args v => ⨆ (pa : ℕ) (pb : ℕ) (pc : ℕ),
    ⌜args = [pa, pb, pc, xs.length] ∧ v = 0 ∧
      Limbs b (toLimbs b xs.length (Nat.ofDigits (2 ^ b) xs ^^^ Nat.ofDigits (2 ^ b) ys)) ∧
      Nat.ofDigits (2 ^ b) (toLimbs b xs.length (Nat.ofDigits (2 ^ b) xs ^^^ Nat.ofDigits (2 ^ b) ys)) =
        Nat.ofDigits (2 ^ b) xs ^^^ Nat.ofDigits (2 ^ b) ys⌝ *
    Assn.list pa xs * Assn.list pb ys *
      Assn.list pc (toLimbs b xs.length (Nat.ofDigits (2 ^ b) xs ^^^ Nat.ofDigits (2 ^ b) ys))

theorem limbsXor_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some limbsXor) :
    Meets w p f (limbsXorSpec.withCost fun x _ => 25 * x.2.1.length + 15) := by
  sep_enter ⟨b, xs, ys, zs⟩
  sep_for fun i => ⟨[pa, pb, pc, xs.length, i], i ≤ xs.length, 15 * (xs.length - i) + 5,
    [Assn.list pa xs, Assn.list pb ys,
      Assn.list pc (toLimbs b i (Nat.ofDigits (2 ^ b) xs ^^^ Nat.ofDigits (2 ^ b) ys) ++ zs.drop i)]⟩
  · have hs := set_toLimbs (b := b) (V := Nat.ofDigits (2 ^ b) xs ^^^ Nat.ofDigits (2 ^ b) ys)
      (zs := zs) (i := i) (by wr_omega)
    rw [limb_lxor, ← getElem_eq_limb h_2 hhi, ← getElem_eq_limb h_3 (by wr_omega)] at hs
    sep_run
  · have hl := toLimbs_append_drop (b := b)
      (V := Nat.ofDigits (2 ^ b) xs ^^^ Nat.ofDigits (2 ^ b) ys) (zs := zs) h_1
    have hv := ofDigits_toLimbs b xs.length (Nat.ofDigits (2 ^ b) xs ^^^ Nat.ofDigits (2 ^ b) ys)
    rw [Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (ofDigits_lt_pow h_2) (h ▸ ofDigits_lt_pow h_3))] at hv
    have hL := limbs_toLimbs b xs.length (Nat.ofDigits (2 ^ b) xs ^^^ Nat.ofDigits (2 ^ b) ys)
    sep_run

/-! ### Costs in `O` form -/

section CostO

variable {w : ℕ} {p : Program} {f : ℕ}

theorem limbsIsZero_meetsO (hp : p.procs[f]? = some limbsIsZero) :
    MeetsO w p f (limbsIsZeroSpec w) fun x _ => x.2.length + 1 :=
  MeetsO.of_meets (limbsIsZero_meets hp) ⟨30, fun _ => by dsimp only; wr_omega⟩

theorem limbsEq_meetsO (hp : p.procs[f]? = some limbsEq) :
    MeetsO w p f (limbsEqSpec w) fun x _ => x.2.1.length + 1 :=
  MeetsO.of_meets (limbsEq_meets hp) ⟨30, fun _ => by dsimp only; wr_omega⟩

theorem limbsOfWord_meetsO (hp : p.procs[f]? = some limbsOfWord) :
    MeetsO w p f (limbsOfWordSpec w) fun x _ => x.2.2.length + 1 :=
  MeetsO.of_meets (limbsOfWord_meets hp) ⟨30, fun _ => by dsimp only; wr_omega⟩

theorem limbsTrunc_meetsO (hp : p.procs[f]? = some limbsTrunc) :
    MeetsO w p f (limbsTruncSpec w) fun x _ => x.2.2.length + 1 :=
  MeetsO.of_meets (limbsTrunc_meets hp) ⟨30, fun _ => by dsimp only; wr_omega⟩

theorem limbsAnd_meetsO (hw : 1 < 2 ^ w) (hp : p.procs[f]? = some limbsAnd) :
    MeetsO w p f limbsAndSpec fun x _ => x.2.1.length + 1 :=
  MeetsO.of_meets (limbsAnd_meets hw hp) ⟨25, fun _ => by dsimp only; wr_omega⟩

theorem limbsOr_meetsO (hw : 1 < 2 ^ w) (hp : p.procs[f]? = some limbsOr) :
    MeetsO w p f limbsOrSpec fun x _ => x.2.1.length + 1 :=
  MeetsO.of_meets (limbsOr_meets hw hp) ⟨25, fun _ => by dsimp only; wr_omega⟩

theorem limbsXor_meetsO (hw : 1 < 2 ^ w) (hp : p.procs[f]? = some limbsXor) :
    MeetsO w p f limbsXorSpec fun x _ => x.2.1.length + 1 :=
  MeetsO.of_meets (limbsXor_meets hw hp) ⟨25, fun _ => by dsimp only; wr_omega⟩

end CostO

end WordRAM.Std
