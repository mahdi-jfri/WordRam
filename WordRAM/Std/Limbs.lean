module

public import WordRAM.Sep.Tactic
public import WordRAM.Sep.CostSpec
public import WordRAM.Sep.Layouts
public import WordRAM.Syntax
public import WordRAM.Module
public import WordRAM.Cost.Dominated
public import Mathlib.Data.Nat.Digits.Defs

/-!
# Long numbers

A long number is a list of limbs, lowest first, in base `2 ^ b`. Its value is
`Nat.ofDigits (2 ^ b) l`. We ask `2 * b ≤ w`, so that the product of two limbs, plus two limbs,
is a word.

Addition, subtraction and multiplication by one limb go from the lowest limb up, with a carry.
They have the same shape: at limb `i`, a step function of `i` and of the carry gives the new limb
and the new carry. `carryRun f i` is the list of the first `i` new limbs and the carry after them.
The memory lemma (`set_append_drop`) is shared; each operation has its own lemma on the value.
Comparison goes from the top limb down. The schoolbook product is in
`WordRAM/Std/LimbsMul.lean`.
-/

@[expose] public section

open WordRAM.Sep

namespace WordRAM.Std

/-! ### Runs with a carry -/

/-- The first `i` new limbs, and the carry after them, when the step at limb `j` with carry `c`
gives `f j c` (the new limb, then the new carry). The carry starts at `0`. -/
def carryRun (f : ℕ → ℕ → ℕ × ℕ) : ℕ → List ℕ × ℕ
  | 0 => ([], 0)
  | i + 1 => ((carryRun f i).1 ++ [(f i (carryRun f i).2).1], (f i (carryRun f i).2).2)

theorem length_carryRun (f : ℕ → ℕ → ℕ × ℕ) (i : ℕ) : (carryRun f i).1.length = i := by
  induction i with
  | zero => rfl
  | succ i ih => simp [carryRun, ih]

/-- Writing limb `i` of the output: the first `i` new limbs, then the old cells from `i` on. -/
theorem set_append_drop {L zs : List ℕ} {i : ℕ} (hL : L.length = i) (hi : i < zs.length) (v : ℕ) :
    (L ++ zs.drop i).set i v = (L ++ [v]) ++ zs.drop (i + 1) := by
  rw [List.set_append_right _ _ (by wr_omega), hL, Nat.sub_self]
  simp only [List.drop_eq_getElem_cons hi, List.set_cons_zero, List.append_assoc, List.cons_append,
    List.nil_append]

theorem length_append_drop {L zs : List ℕ} {i : ℕ} (hL : L.length = i) (hi : i ≤ zs.length) :
    (L ++ zs.drop i).length = zs.length := by
  simp [hL]; wr_omega

theorem ofDigits_take_succ (B : ℕ) {xs : List ℕ} {i : ℕ} (hi : i < xs.length) :
    Nat.ofDigits B (xs.take (i + 1)) = Nat.ofDigits B (xs.take i) + B ^ i * xs.getD i 0 := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, Nat.ofDigits_append,
    Nat.ofDigits_singleton, List.length_take, Nat.min_eq_left (by wr_omega),
    List.getD_eq_getElem _ _ hi]

theorem ofDigits_take_succ' (B : ℕ) (l : List ℕ) (j : ℕ) :
    Nat.ofDigits B (l.take (j + 1)) = Nat.ofDigits B (l.take j) + B ^ j * l.getD j 0 := by
  by_cases h : j < l.length
  · exact ofDigits_take_succ B h
  · rw [List.take_of_length_le (by wr_omega), List.take_of_length_le (by wr_omega),
      List.getD_eq_default _ _ (by wr_omega), Nat.mul_zero, Nat.add_zero]

theorem getD_drop (A : List ℕ) (i j : ℕ) : (A.drop i).getD j 0 = A.getD (i + j) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- The limbs of `l` are less than `2 ^ b`. -/
def Limbs (b : ℕ) (l : List ℕ) : Prop := ∀ x ∈ l, x < 2 ^ b

theorem Limbs.getD_lt {b : ℕ} {l : List ℕ} (h : Limbs b l) (i : ℕ) : l.getD i 0 < 2 ^ b := by
  rw [List.getD_eq_getElem?_getD]
  cases hx : l[i]? with
  | none => simp [Nat.two_pow_pos b]
  | some x => exact h x (List.mem_of_getElem? hx)

theorem Limbs.append {b : ℕ} {l : List ℕ} {x : ℕ} (h : Limbs b l) (hx : x < 2 ^ b) :
    Limbs b (l ++ [x]) := by
  intro y hy
  rcases List.mem_append.1 hy with hy | hy
  · exact h y hy
  · simp only [List.mem_singleton] at hy; wr_omega

/-- With `1 ≤ b` and `2 * b ≤ w`, a product of two limbs plus two limbs is a word. -/
theorem limb_bound {b w : ℕ} (hbw : 2 * b ≤ w) {x y c d : ℕ} (hx : x < 2 ^ b)
    (hy : y < 2 ^ b) (hc : c < 2 ^ b) (hd : d < 2 ^ b) : x * y + c + d < 2 ^ w := by
  have hB : 2 ^ b * 2 ^ b ≤ 2 ^ w := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by wr_omega)
  have h1 : x * y ≤ (2 ^ b - 1) * (2 ^ b - 1) := Nat.mul_le_mul (by wr_omega) (by wr_omega)
  have h2 : (2 ^ b - 1) * (2 ^ b - 1) + 2 * (2 ^ b - 1) < 2 ^ b * 2 ^ b := by
    have : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    obtain ⟨B, hB'⟩ : ∃ B, 2 ^ b = B + 1 := ⟨2 ^ b - 1, by wr_omega⟩
    rw [hB']; simp only [Nat.add_sub_cancel]; wr_nlinarith
  wr_omega

theorem two_le_pow {b : ℕ} (hb : 1 ≤ b) : 2 ≤ 2 ^ b := by
  calc 2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb

theorem pow_lt_pow_w {b w : ℕ} (hb : 1 ≤ b) (hbw : 2 * b ≤ w) : 2 ^ b + 2 ^ b ≤ 2 ^ w := by
  have h2 := two_le_pow hb
  have := limb_bound (x := 1) (y := 1) (c := 2 ^ b - 1) (d := 2 ^ b - 1) hbw
    (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega)
  wr_omega

/-! ### Addition -/

/-- The step of the addition: add the two limbs and the carry. -/
def addStep (b : ℕ) (xs ys : List ℕ) (i c : ℕ) : ℕ × ℕ :=
  ((xs.getD i 0 + ys.getD i 0 + c) % 2 ^ b, (xs.getD i 0 + ys.getD i 0 + c) / 2 ^ b)

/-- **The value of a partial sum.** After `i` limbs, the new limbs and the carry give the sum of
the first `i` limbs of each number; the carry is at most one, and the new limbs are limbs. -/
theorem addRun_spec {b : ℕ} (hb : 1 ≤ b) {xs ys : List ℕ} (hx : Limbs b xs) (hy : Limbs b ys)
    (hl : ys.length = xs.length) :
    ∀ i ≤ xs.length,
      Nat.ofDigits (2 ^ b) (carryRun (addStep b xs ys) i).1 +
          (carryRun (addStep b xs ys) i).2 * (2 ^ b) ^ i =
        Nat.ofDigits (2 ^ b) (xs.take i) + Nat.ofDigits (2 ^ b) (ys.take i) ∧
      (carryRun (addStep b xs ys) i).2 ≤ 1 ∧ Limbs b (carryRun (addStep b xs ys) i).1 := by
  intro i
  induction i with
  | zero => intro _; simp [carryRun, Limbs]
  | succ i ih =>
    intro hi
    obtain ⟨hv, hc, hL⟩ := ih (by wr_omega)
    have hB := two_le_pow hb
    have hlen := length_carryRun (addStep b xs ys) i
    have hxi := hx.getD_lt i
    have hyi := hy.getD_lt i
    simp only [carryRun, addStep]
    wr_set B := 2 ^ b
    wr_set L := (carryRun (addStep b xs ys) i).1
    wr_set c := (carryRun (addStep b xs ys) i).2
    wr_set s := xs.getD i 0 + ys.getD i 0 + c with hs_def
    have hs := Nat.mod_add_div s B
    have hs2 : s < B * 2 := by wr_omega
    refine ⟨?_, ?_, hL.append (Nat.mod_lt _ (by wr_omega))⟩
    · rw [Nat.ofDigits_append, Nat.ofDigits_singleton, hlen, ofDigits_take_succ B (by wr_omega),
        ofDigits_take_succ B (by wr_omega)]
      calc Nat.ofDigits B L + B ^ i * (s % B) + s / B * B ^ (i + 1)
          = Nat.ofDigits B L + B ^ i * (s % B + B * (s / B)) := by ring
        _ = (Nat.ofDigits B L + c * B ^ i) + B ^ i * xs.getD i 0 + B ^ i * ys.getD i 0 := by
          rw [hs, hs_def]; ring
        _ = _ := by rw [hv]; ring
    · have := (Nat.div_lt_iff_lt_mul (by wr_omega : 0 < B)).2 (by wr_omega : s < 2 * B)
      wr_omega

/-- The limbs of the sum, without the last carry. -/
def addLimbs (b : ℕ) (xs ys : List ℕ) : List ℕ := (carryRun (addStep b xs ys) xs.length).1

/-- The last carry of the sum. -/
def addCarry (b : ℕ) (xs ys : List ℕ) : ℕ := (carryRun (addStep b xs ys) xs.length).2

wram_def limbsAdd (pa, pb, pc, k, b) {
  B := 1 <<< b
  c := 0
  for i in 0 .. k {
    s := mem[pa + i] + mem[pb + i] + c
    mem[pc + i] := s % B
    c := s / B
  }
  return c
}

/-- Add the numbers at `pa` and `pb`, of `k` limbs each, into the `k` cells at `pc`. The value
is the carry out. -/
def limbsAddSpec (w : ℕ) : Spec (ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (b, xs, ys, zs) args => ⨆ (pa : ℕ) (pb : ℕ) (pc : ℕ),
    ⌜args = [pa, pb, pc, xs.length, b] ∧ ys.length = xs.length ∧ zs.length = xs.length ∧
      Limbs b xs ∧ Limbs b ys ∧ 1 ≤ b ∧ 2 * b ≤ w⌝ *
    Assn.list pa xs * Assn.list pb ys * Assn.list pc zs
  post := fun (b, xs, ys, _) args v => ⨆ (pa : ℕ) (pb : ℕ) (pc : ℕ),
    ⌜args = [pa, pb, pc, xs.length, b] ∧ v = addCarry b xs ys ∧ v ≤ 1 ∧ Limbs b (addLimbs b xs ys) ∧
      Nat.ofDigits (2 ^ b) (addLimbs b xs ys) + v * (2 ^ b) ^ xs.length =
        Nat.ofDigits (2 ^ b) xs + Nat.ofDigits (2 ^ b) ys⌝ *
    Assn.list pa xs * Assn.list pb ys * Assn.list pc (addLimbs b xs ys)

theorem append_drop_length {L zs : List ℕ} (h : zs.length ≤ L.length) : L ++ zs.drop L.length = L := by
  rw [List.drop_of_length_le h, List.append_nil]

theorem limbsAdd_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some limbsAdd) :
    Meets w p f ((limbsAddSpec w).withCost fun x _ => 50 * x.2.1.length + 30) := by
  sep_enter ⟨b, xs, ys, zs⟩
  have h2b := two_le_pow h_4
  have h2bw := pow_lt_pow_w h_4 h_5
  have hrun := addRun_spec h_4 h_2 h_3 h
  sep_step
  sep_step
  sep_for (fun i (t : ℕ) => ⟨[pa, pb, pc, xs.length, b, 2 ^ b, (carryRun (addStep b xs ys) i).2,
    i, t], i ≤ xs.length, 40 * (xs.length - i) + 5,
    [Assn.list pa xs, Assn.list pb ys,
      Assn.list pc ((carryRun (addStep b xs ys) i).1 ++ zs.drop i)]⟩) with t
  · obtain ⟨_, hc, hL⟩ := hrun i (by wr_omega)
    have hxi : xs[i]'(by wr_omega) = xs.getD i 0 := (List.getD_eq_getElem _ _ _).symm
    have hyi : ys[i]'(by wr_omega) = ys.getD i 0 := (List.getD_eq_getElem _ _ _).symm
    have hxl := h_2.getD_lt i
    have hyl := h_3.getD_lt i
    have hlen := length_append_drop (zs := zs) (length_carryRun (addStep b xs ys) i) (by wr_omega)
    sep_run
    · rw [hs, hxi, hyi, set_append_drop (length_carryRun _ i) (by wr_omega)]; rfl
    · rw [hs, hxi, hyi]; rfl
  · obtain ⟨hv, hc, hL⟩ := hrun xs.length le_rfl
    rw [List.take_length, List.take_of_length_le (by wr_omega)] at hv
    change Nat.ofDigits (2 ^ b) (addLimbs b xs ys) + _ = _ at hv
    have hrun' : (carryRun (addStep b xs ys) xs.length).1 ++ zs.drop xs.length = addLimbs b xs ys := by
      rw [List.drop_of_length_le (by wr_omega), List.append_nil]; rfl
    rw [hrun']
    sep_run

/-! ### Subtraction -/

/-- The step of the subtraction: subtract the limb of `ys` and the borrow from the limb of `xs`,
borrowing `2 ^ b` when needed. -/
def subStep (b : ℕ) (xs ys : List ℕ) (i c : ℕ) : ℕ × ℕ :=
  ((xs.getD i 0 + 2 ^ b - ys.getD i 0 - c) % 2 ^ b,
    1 - (xs.getD i 0 + 2 ^ b - ys.getD i 0 - c) / 2 ^ b)

/-- **The value of a partial difference.** After `i` limbs, the new limbs plus the first `i`
limbs of `ys` give the first `i` limbs of `xs`, plus the borrow at place `i`. -/
theorem subRun_spec {b : ℕ} (hb : 1 ≤ b) {xs ys : List ℕ} (hx : Limbs b xs) (hy : Limbs b ys)
    (hl : ys.length = xs.length) :
    ∀ i ≤ xs.length,
      Nat.ofDigits (2 ^ b) (carryRun (subStep b xs ys) i).1 + Nat.ofDigits (2 ^ b) (ys.take i) =
        Nat.ofDigits (2 ^ b) (xs.take i) + (carryRun (subStep b xs ys) i).2 * (2 ^ b) ^ i ∧
      (carryRun (subStep b xs ys) i).2 ≤ 1 ∧ Limbs b (carryRun (subStep b xs ys) i).1 := by
  intro i
  induction i with
  | zero => intro _; simp [carryRun, Limbs]
  | succ i ih =>
    intro hi
    obtain ⟨hv, hc, hL⟩ := ih (by wr_omega)
    have hB := two_le_pow hb
    have hlen := length_carryRun (subStep b xs ys) i
    have hxi := hx.getD_lt i
    have hyi := hy.getD_lt i
    simp only [carryRun, subStep]
    wr_set B := 2 ^ b
    wr_set L := (carryRun (subStep b xs ys) i).1
    wr_set c := (carryRun (subStep b xs ys) i).2
    wr_set s := xs.getD i 0 + B - ys.getD i 0 - c with hs_def
    have hs := Nat.mod_add_div s B
    have hq : s / B ≤ 1 := by
      have := (Nat.div_lt_iff_lt_mul (by wr_omega : 0 < B)).2 (by wr_omega : s < 2 * B)
      wr_omega
    have key : c + s % B + ys.getD i 0 = xs.getD i 0 + B * (1 - s / B) := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hq with h0 | h1
      · rw [h0] at hs ⊢; wr_omega
      · rw [h1] at hs ⊢; wr_omega
    refine ⟨?_, Nat.sub_le _ _, hL.append (Nat.mod_lt _ (by wr_omega))⟩
    rw [Nat.ofDigits_append, Nat.ofDigits_singleton, hlen, ofDigits_take_succ B (by wr_omega),
      ofDigits_take_succ B (by wr_omega)]
    calc Nat.ofDigits B L + B ^ i * (s % B) + (Nat.ofDigits B (ys.take i) + B ^ i * ys.getD i 0)
        = (Nat.ofDigits B L + Nat.ofDigits B (ys.take i)) + B ^ i * (s % B + ys.getD i 0) := by
          ring
      _ = Nat.ofDigits B (xs.take i) + B ^ i * (c + s % B + ys.getD i 0) := by rw [hv]; ring
      _ = _ := by rw [key]; ring

/-- The limbs of the difference. -/
def subLimbs (b : ℕ) (xs ys : List ℕ) : List ℕ := (carryRun (subStep b xs ys) xs.length).1

/-- The last borrow of the difference: `1` when `ys` is larger. -/
def subBorrow (b : ℕ) (xs ys : List ℕ) : ℕ := (carryRun (subStep b xs ys) xs.length).2

wram_def limbsSub (pa, pb, pc, k, b) {
  B := 1 <<< b
  c := 0
  for i in 0 .. k {
    mem[pc + i] := (mem[pa + i] + B - mem[pb + i] - c) % B
    c := 1 - (mem[pa + i] + B - mem[pb + i] - c) / B
  }
  return c
}

/-- Subtract the number at `pb` from the number at `pa`, of `k` limbs each, into the `k` cells
at `pc`. The value is the borrow out. -/
def limbsSubSpec (w : ℕ) : Spec (ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (b, xs, ys, zs) args => ⨆ (pa : ℕ) (pb : ℕ) (pc : ℕ),
    ⌜args = [pa, pb, pc, xs.length, b] ∧ ys.length = xs.length ∧ zs.length = xs.length ∧
      Limbs b xs ∧ Limbs b ys ∧ 1 ≤ b ∧ 2 * b ≤ w⌝ *
    Assn.list pa xs * Assn.list pb ys * Assn.list pc zs
  post := fun (b, xs, ys, _) args v => ⨆ (pa : ℕ) (pb : ℕ) (pc : ℕ),
    ⌜args = [pa, pb, pc, xs.length, b] ∧ v = subBorrow b xs ys ∧ v ≤ 1 ∧
      Limbs b (subLimbs b xs ys) ∧
      Nat.ofDigits (2 ^ b) (subLimbs b xs ys) + Nat.ofDigits (2 ^ b) ys =
        Nat.ofDigits (2 ^ b) xs + v * (2 ^ b) ^ xs.length⌝ *
    Assn.list pa xs * Assn.list pb ys * Assn.list pc (subLimbs b xs ys)

theorem limbsSub_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some limbsSub) :
    Meets w p f ((limbsSubSpec w).withCost fun x _ => 60 * x.2.1.length + 30) := by
  sep_enter ⟨b, xs, ys, zs⟩
  have h2b := two_le_pow h_4
  have h2bw := pow_lt_pow_w h_4 h_5
  have hrun := subRun_spec h_4 h_2 h_3 h
  sep_step
  sep_step
  sep_for fun i => ⟨[pa, pb, pc, xs.length, b, 2 ^ b, (carryRun (subStep b xs ys) i).2, i],
    i ≤ xs.length, 50 * (xs.length - i) + 5,
    [Assn.list pa xs, Assn.list pb ys,
      Assn.list pc ((carryRun (subStep b xs ys) i).1 ++ zs.drop i)]⟩
  · obtain ⟨_, hc, hL⟩ := hrun i (by wr_omega)
    have hxi : xs[i]'(by wr_omega) = xs.getD i 0 := (List.getD_eq_getElem _ _ _).symm
    have hyi : ys[i]'(by wr_omega) = ys.getD i 0 := (List.getD_eq_getElem _ _ _).symm
    have hxl := h_2.getD_lt i
    have hyl := h_3.getD_lt i
    have hlen := length_append_drop (zs := zs) (length_carryRun (subStep b xs ys) i) (by wr_omega)
    sep_run
    · rw [hxi, hyi, set_append_drop (length_carryRun _ i) (by wr_omega)]; rfl
    · rw [hxi, hyi]; rfl
  · obtain ⟨hv, hc, hL⟩ := hrun xs.length le_rfl
    rw [List.take_length, List.take_of_length_le (by wr_omega)] at hv
    change Nat.ofDigits (2 ^ b) (subLimbs b xs ys) + _ = _ at hv
    have hrun' : (carryRun (subStep b xs ys) xs.length).1 ++ zs.drop xs.length = subLimbs b xs ys := by
      rw [List.drop_of_length_le (by wr_omega), List.append_nil]; rfl
    rw [hrun']
    sep_run

/-! ### Multiplication by one limb -/

/-- The step of the multiplication by the limb `y`. -/
def mulStep (b : ℕ) (xs : List ℕ) (y i c : ℕ) : ℕ × ℕ :=
  ((xs.getD i 0 * y + c) % 2 ^ b, (xs.getD i 0 * y + c) / 2 ^ b)

/-- **The value of a partial product.** After `i` limbs, the new limbs and the carry give `y`
times the first `i` limbs of `xs`, and the carry is a limb. -/
theorem mulRun_spec {b : ℕ} (hb : 1 ≤ b) {xs : List ℕ} (hx : Limbs b xs) {y : ℕ} (hy : y < 2 ^ b) :
    ∀ i ≤ xs.length,
      Nat.ofDigits (2 ^ b) (carryRun (mulStep b xs y) i).1 +
          (carryRun (mulStep b xs y) i).2 * (2 ^ b) ^ i =
        Nat.ofDigits (2 ^ b) (xs.take i) * y ∧
      (carryRun (mulStep b xs y) i).2 < 2 ^ b ∧ Limbs b (carryRun (mulStep b xs y) i).1 := by
  intro i
  induction i with
  | zero => intro _; simp [carryRun, Limbs, Nat.two_pow_pos b]
  | succ i ih =>
    intro hi
    obtain ⟨hv, hc, hL⟩ := ih (by wr_omega)
    have hB := two_le_pow hb
    have hlen := length_carryRun (mulStep b xs y) i
    have hxi := hx.getD_lt i
    simp only [carryRun, mulStep]
    wr_set B := 2 ^ b
    wr_set L := (carryRun (mulStep b xs y) i).1
    wr_set c := (carryRun (mulStep b xs y) i).2
    wr_set s := xs.getD i 0 * y + c with hs_def
    have hs := Nat.mod_add_div s B
    have hsB : s < B * B := by
      have h1 : xs.getD i 0 * y ≤ (B - 1) * (B - 1) := Nat.mul_le_mul (by wr_omega) (by wr_omega)
      obtain ⟨C, hC⟩ : ∃ C, B = C + 1 := ⟨B - 1, by wr_omega⟩
      rw [hC] at h1 hc ⊢; simp only [Nat.add_sub_cancel] at h1; wr_nlinarith
    refine ⟨?_, (Nat.div_lt_iff_lt_mul (by wr_omega)).2 hsB, hL.append (Nat.mod_lt _ (by wr_omega))⟩
    rw [Nat.ofDigits_append, Nat.ofDigits_singleton, hlen, ofDigits_take_succ B (by wr_omega)]
    calc Nat.ofDigits B L + B ^ i * (s % B) + s / B * B ^ (i + 1)
        = Nat.ofDigits B L + B ^ i * (s % B + B * (s / B)) := by ring
      _ = (Nat.ofDigits B L + c * B ^ i) + B ^ i * (xs.getD i 0 * y) := by rw [hs, hs_def]; ring
      _ = _ := by rw [hv]; ring

/-- The limbs of the product by one limb. -/
def mulLimbs (b : ℕ) (xs : List ℕ) (y : ℕ) : List ℕ := (carryRun (mulStep b xs y) xs.length).1

/-- The last carry of the product by one limb. -/
def mulCarry (b : ℕ) (xs : List ℕ) (y : ℕ) : ℕ := (carryRun (mulStep b xs y) xs.length).2

wram_def limbsMulLimb (pa, pc, k, y, b) {
  B := 1 <<< b
  c := 0
  for i in 0 .. k {
    mem[pc + i] := (mem[pa + i] * y + c) % B
    c := (mem[pa + i] * y + c) / B
  }
  return c
}

/-- Multiply the number at `pa`, of `k` limbs, by the limb `y`, into the `k` cells at `pc`. The
value is the carry out, the top limb of the product. -/
def limbsMulLimbSpec (w : ℕ) : Spec (ℕ × List ℕ × ℕ × List ℕ) where
  pre := fun (b, xs, y, zs) args => ⨆ (pa : ℕ) (pc : ℕ),
    ⌜args = [pa, pc, xs.length, y, b] ∧ zs.length = xs.length ∧ Limbs b xs ∧ y < 2 ^ b ∧ 1 ≤ b ∧
      2 * b ≤ w⌝ * Assn.list pa xs * Assn.list pc zs
  post := fun (b, xs, y, _) args v => ⨆ (pa : ℕ) (pc : ℕ),
    ⌜args = [pa, pc, xs.length, y, b] ∧ v = mulCarry b xs y ∧ v < 2 ^ b ∧
      Limbs b (mulLimbs b xs y) ∧
      Nat.ofDigits (2 ^ b) (mulLimbs b xs y) + v * (2 ^ b) ^ xs.length =
        Nat.ofDigits (2 ^ b) xs * y⌝ *
    Assn.list pa xs * Assn.list pc (mulLimbs b xs y)

theorem limbsMulLimb_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some limbsMulLimb) :
    Meets w p f ((limbsMulLimbSpec w).withCost fun x _ => 50 * x.2.1.length + 30) := by
  sep_enter ⟨b, xs, y, zs⟩
  have h2b := two_le_pow h_3
  have h2bw := pow_lt_pow_w h_3 h_4
  have hrun := mulRun_spec h_3 h_1 h_2
  sep_step
  sep_step
  sep_for fun i => ⟨[pa, pc, xs.length, y, b, 2 ^ b, (carryRun (mulStep b xs y) i).2, i],
    i ≤ xs.length, 40 * (xs.length - i) + 5,
    [Assn.list pa xs, Assn.list pc ((carryRun (mulStep b xs y) i).1 ++ zs.drop i)]⟩
  · obtain ⟨_, hc, hL⟩ := hrun i (by wr_omega)
    have hxi : xs[i]'(by wr_omega) = xs.getD i 0 := (List.getD_eq_getElem _ _ _).symm
    have hxl := h_1.getD_lt i
    have hword : xs[i]'(by wr_omega) * y + (carryRun (mulStep b xs y) i).2 < 2 ^ w := by
      have := limb_bound h_4 hxl h_2 hc (Nat.two_pow_pos b); rw [hxi]; wr_omega
    have hprod : xs[i]'(by wr_omega) * y < 2 ^ w := by wr_omega
    have hlen := length_append_drop (zs := zs) (length_carryRun (mulStep b xs y) i) (by wr_omega)
    sep_run
    · rw [hxi, set_append_drop (length_carryRun _ i) (by wr_omega)]; rfl
    · rw [hxi]; rfl
  · obtain ⟨hv, hc, hL⟩ := hrun xs.length le_rfl
    rw [List.take_length] at hv
    change Nat.ofDigits (2 ^ b) (mulLimbs b xs y) + _ = _ at hv
    have hrun' : (carryRun (mulStep b xs y) xs.length).1 ++ zs.drop xs.length = mulLimbs b xs y := by
      rw [List.drop_of_length_le (by wr_omega), List.append_nil]; rfl
    rw [hrun']
    sep_run

/-! ### Comparison -/

/-- The answer of a comparison: `0` for less, `1` for equal, `2` for greater. -/
def cmpCode (x y : ℕ) : ℕ := if x < y then 0 else if x = y then 1 else 2

theorem ofDigits_split (B : ℕ) {xs : List ℕ} {j : ℕ} (hj : j < xs.length) :
    Nat.ofDigits B xs = Nat.ofDigits B (xs.take j) +
      B ^ j * (xs.getD j 0 + B * Nat.ofDigits B (xs.drop (j + 1))) := by
  conv_lhs => rw [← List.take_append_drop j xs]
  rw [Nat.ofDigits_append, List.length_take, Nat.min_eq_left (by wr_omega),
    List.drop_eq_getElem_cons hj, Nat.ofDigits_cons, List.getD_eq_getElem _ _ hj]

/-- **Comparison from the top.** If the limbs above `j` are equal and limb `j` of `xs` is
smaller, then `xs` is smaller. -/
theorem ofDigits_lt_of_top {b : ℕ} (hb : 1 ≤ b) {xs ys : List ℕ} (hx : Limbs b xs)
    (hl : ys.length = xs.length) {j : ℕ} (hj : j < xs.length)
    (htop : xs.drop (j + 1) = ys.drop (j + 1)) (hlt : xs.getD j 0 < ys.getD j 0) :
    Nat.ofDigits (2 ^ b) xs < Nat.ofDigits (2 ^ b) ys := by
  have hB := two_le_pow hb
  rw [ofDigits_split _ hj, ofDigits_split _ (show j < ys.length by wr_omega), htop]
  have hA : Nat.ofDigits (2 ^ b) (xs.take j) < (2 ^ b) ^ j := by
    have := Nat.ofDigits_lt_base_pow_length (b := 2 ^ b) (l := xs.take j) (by wr_omega)
      (fun x hx' => hx x (List.mem_of_mem_take hx'))
    rwa [List.length_take, Nat.min_eq_left (by wr_omega)] at this
  wr_set T := Nat.ofDigits (2 ^ b) (ys.drop (j + 1))
  have h1 : (2 ^ b) ^ j * (xs.getD j 0 + 2 ^ b * T) + (2 ^ b) ^ j ≤
      (2 ^ b) ^ j * (ys.getD j 0 + 2 ^ b * T) := by
    have : xs.getD j 0 + 2 ^ b * T + 1 ≤ ys.getD j 0 + 2 ^ b * T := by wr_omega
    calc (2 ^ b) ^ j * (xs.getD j 0 + 2 ^ b * T) + (2 ^ b) ^ j
        = (2 ^ b) ^ j * (xs.getD j 0 + 2 ^ b * T + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ this
  wr_omega

theorem drop_eq_of_getD {xs ys : List ℕ} (hl : ys.length = xs.length) {j : ℕ} (hj : j < xs.length)
    (htop : xs.drop (j + 1) = ys.drop (j + 1)) (heq : xs.getD j 0 = ys.getD j 0) :
    xs.drop j = ys.drop j := by
  rw [List.drop_eq_getElem_cons hj, List.drop_eq_getElem_cons (show j < ys.length by wr_omega), htop]
  rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ (show j < ys.length by wr_omega)] at heq
  rw [heq]

wram_def limbsCmp (pa, pb, k) {
  i := k
  r := 1
  while i {
    i := i - 1
    if mem[pa + i] < mem[pb + i] {
      r := 0
      i := 0
    } else {
      if mem[pb + i] < mem[pa + i] {
        r := 2
        i := 0
      }
    }
  }
  return r
}

/-- Compare the numbers at `pa` and `pb`, of `k` limbs each. -/
def limbsCmpSpec : Spec (ℕ × List ℕ × List ℕ) where
  pre := fun (b, xs, ys) args => ⨆ (pa : ℕ) (pb : ℕ),
    ⌜args = [pa, pb, xs.length] ∧ ys.length = xs.length ∧ Limbs b xs ∧ Limbs b ys ∧ 1 ≤ b⌝ *
    Assn.list pa xs * Assn.list pb ys
  post := fun (b, xs, ys) args v => ⨆ (pa : ℕ) (pb : ℕ),
    ⌜args = [pa, pb, xs.length] ∧
      v = cmpCode (Nat.ofDigits (2 ^ b) xs) (Nat.ofDigits (2 ^ b) ys)⌝ *
    Assn.list pa xs * Assn.list pb ys

theorem limbsCmp_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 2 < 2 ^ w)
    (hp : p.procs[f]? = some limbsCmp) :
    Meets w p f (limbsCmpSpec.withCost fun x _ => 40 * x.2.1.length + 20) := by
  sep_enter ⟨b, xs, ys⟩
  sep_run
  sep_while (fun (x : ℕ × ℕ) => (⟨[pa, pb, xs.length, x.1, x.2], x.1 ≤ xs.length ∧
      ((x.2 = 1 ∧ xs.drop x.1 = ys.drop x.1) ∨ (x.1 = 0 ∧
        x.2 = cmpCode (Nat.ofDigits (2 ^ b) xs) (Nat.ofDigits (2 ^ b) ys))),
      35 * x.1 + 10, [Assn.list pa xs, Assn.list pb ys]⟩ : SInv))
    (fun x => x.1) from (xs.length, 1) with ⟨i, r⟩
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by wr_omega⟩
    obtain ⟨rfl, hdrop⟩ := hinv_1.resolve_right (by wr_omega)
    have hj : j < xs.length := by wr_omega
    sep_step
    have hxj : xs[j]'hj = xs.getD j 0 := (List.getD_eq_getElem _ _ _).symm
    have hyj : ys[j]'(by wr_omega) = ys.getD j 0 := (List.getD_eq_getElem _ _ _).symm
    sep_step
    · have hlt : Nat.ofDigits (2 ^ b) xs < Nat.ofDigits (2 ^ b) ys :=
        ofDigits_lt_of_top h_3 h_1 h hj hdrop (by rw [← hxj, ← hyj]; exact hcond_1)
      sep_run
      right; exact ⟨rfl, by simp [cmpCode, hlt]⟩
    · sep_step
      · have hlt : Nat.ofDigits (2 ^ b) ys < Nat.ofDigits (2 ^ b) xs :=
          ofDigits_lt_of_top h_3 h_2 h.symm (by wr_omega) hdrop.symm
            (by rw [← hxj, ← hyj]; exact hcond_2)
        have hcode : 2 = cmpCode (Nat.ofDigits (2 ^ b) xs) (Nat.ofDigits (2 ^ b) ys) := by
          simp only [cmpCode, show ¬ Nat.ofDigits (2 ^ b) xs < Nat.ofDigits (2 ^ b) ys by wr_omega,
            show Nat.ofDigits (2 ^ b) xs ≠ Nat.ofDigits (2 ^ b) ys by wr_omega, ↓reduceIte]
        sep_run
      · have heq : xs.getD j 0 = ys.getD j 0 := by rw [← hxj, ← hyj]; wr_omega
        sep_run
        left; exact ⟨rfl, drop_eq_of_getD h hj hdrop heq⟩
  · rcases hinv_1 with ⟨rfl, hdrop⟩ | ⟨-, rfl⟩
    · simp only [List.drop_zero] at hdrop
      subst hdrop
      sep_run
      simp [cmpCode]
    · sep_run
  · left; exact ⟨rfl, by rw [List.drop_of_length_le le_rfl, List.drop_of_length_le (by wr_omega)]⟩

/-! ### Costs in `O` form -/

section CostO

variable {w : ℕ} {p : Program} {f : ℕ}

theorem limbsAdd_meetsO (hp : p.procs[f]? = some limbsAdd) :
    MeetsO w p f (limbsAddSpec w) fun x _ => x.2.1.length + 1 :=
  MeetsO.of_meets (limbsAdd_meets hp) ⟨50, fun _ => by dsimp only; wr_omega⟩

theorem limbsSub_meetsO (hp : p.procs[f]? = some limbsSub) :
    MeetsO w p f (limbsSubSpec w) fun x _ => x.2.1.length + 1 :=
  MeetsO.of_meets (limbsSub_meets hp) ⟨60, fun _ => by dsimp only; wr_omega⟩

theorem limbsMulLimb_meetsO (hp : p.procs[f]? = some limbsMulLimb) :
    MeetsO w p f (limbsMulLimbSpec w) fun x _ => x.2.1.length + 1 :=
  MeetsO.of_meets (limbsMulLimb_meets hp) ⟨50, fun _ => by dsimp only; wr_omega⟩

theorem limbsCmp_meetsO (hw : 2 < 2 ^ w) (hp : p.procs[f]? = some limbsCmp) :
    MeetsO w p f limbsCmpSpec fun x _ => x.2.1.length + 1 :=
  MeetsO.of_meets (limbsCmp_meets hw hp) ⟨40, fun _ => by dsimp only; wr_omega⟩

end CostO

/-! ### The module -/

/-- The procedures on long numbers, by name. None of them calls another. -/
def limbsMod : Module String := ⟨[("limbsAdd", fun _ => limbsAdd), ("limbsSub", fun _ => limbsSub),
  ("limbsMulLimb", fun _ => limbsMulLimb), ("limbsCmp", fun _ => limbsCmp)]⟩

/-- In every program that places `limbsMod`, addition, subtraction, multiplication by one limb
and comparison take `O(k)` steps. -/
theorem limbsMod_meets {w : ℕ} {p : Program} {idx : String → ℕ} (hw : 2 < 2 ^ w)
    (hp : limbsMod.Placed p idx) :
    MeetsO w p (idx "limbsAdd") (limbsAddSpec w) (fun x _ => x.2.1.length + 1) ∧
    MeetsO w p (idx "limbsSub") (limbsSubSpec w) (fun x _ => x.2.1.length + 1) ∧
    MeetsO w p (idx "limbsMulLimb") (limbsMulLimbSpec w) (fun x _ => x.2.1.length + 1) ∧
    MeetsO w p (idx "limbsCmp") limbsCmpSpec (fun x _ => x.2.1.length + 1) :=
  ⟨limbsAdd_meetsO (hp.get (n := "limbsAdd") (b := fun _ => limbsAdd) (by simp [limbsMod])),
    limbsSub_meetsO (hp.get (n := "limbsSub") (b := fun _ => limbsSub) (by simp [limbsMod])),
    limbsMulLimb_meetsO (hp.get (n := "limbsMulLimb") (b := fun _ => limbsMulLimb)
      (by simp [limbsMod])),
    limbsCmp_meetsO hw (hp.get (n := "limbsCmp") (b := fun _ => limbsCmp) (by simp [limbsMod]))⟩

end WordRAM.Std
