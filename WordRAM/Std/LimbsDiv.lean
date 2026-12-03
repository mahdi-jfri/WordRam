module

public import WordRAM.Std.LimbsBits
public import WordRAM.Std.LimbsMul

/-!
# Division with remainder of long numbers

Bit-by-bit long division. The numbers are those of `WordRAM/Std/Limbs.lean`, and results are
named by their values with `toLimbs` (`WordRAM/Std/LimbsBits.lean`). The quotient `Q` and the
remainder `R` start at zero. For each bit of `X`, from the top down, `R` becomes `2 * R` plus the
bit, and when this is at least `Y`, `Y` is subtracted from `R` and the bit of `Q` is set. With
`H` the bits of `X` done so far, `R` is `H % Y` and `Q` is `H / Y` (shifted to its place) after
each turn. When `Y = 0` no turn subtracts, which gives the convention of `ℕ`: `X / 0 = 0` and
`X % 0 = X`.

`2 * R` plus a bit may not fit in `k` limbs. So `limbsShl1` returns the bit that falls out, and
the test for the subtraction looks at that bit and at the borrow of `limbsSub`
(`divStep`).
-/

@[expose] public section

open WordRAM.Sep

namespace WordRAM.Std

/-! ### Doubling in place -/

wram_def limbsShl1 (pa, k, c, b) {
  B := 1 <<< b
  for i in 0 .. k {
    s := mem[pa + i] * 2 + c
    mem[pa + i] := s % B
    c := s / B
  }
  return c
}

/-- The number at `pa`, of `k` limbs, becomes `2 * X + c` (for a bit `c`), cut to `k` limbs. The
value is the bit that falls out. -/
def limbsShl1Spec (w : ℕ) : Spec (ℕ × List ℕ × ℕ) where
  pre := fun (b, xs, c) args => ⨆ (pa : ℕ), ⌜args = [pa, xs.length, c, b] ∧ c ≤ 1 ∧
    Limbs b xs ∧ 1 ≤ b ∧ 2 * b ≤ w⌝ * Assn.list pa xs
  post := fun (b, xs, c) args v => ⨆ (pa : ℕ), ⌜args = [pa, xs.length, c, b] ∧
    v = (2 * Nat.ofDigits (2 ^ b) xs + c) / 2 ^ (b * xs.length) ∧ v ≤ 1 ∧
    Limbs b (toLimbs b xs.length (2 * Nat.ofDigits (2 ^ b) xs + c)) ∧
    Nat.ofDigits (2 ^ b) (toLimbs b xs.length (2 * Nat.ofDigits (2 ^ b) xs + c)) =
      (2 * Nat.ofDigits (2 ^ b) xs + c) % 2 ^ (b * xs.length)⌝ *
    Assn.list pa (toLimbs b xs.length (2 * Nat.ofDigits (2 ^ b) xs + c))

theorem ofDigits_take_lt {b : ℕ} {xs : List ℕ} (h : Limbs b xs) {i : ℕ} (hi : i ≤ xs.length) :
    Nat.ofDigits (2 ^ b) (xs.take i) < 2 ^ (b * i) := by
  have := ofDigits_lt_pow (b := b) (xs := xs.take i) fun x hx => h x (List.mem_of_mem_take hx)
  rwa [List.length_take, Nat.min_eq_left hi] at this

/-- The carry of the doubling after `i` limbs is a bit. -/
theorem shl1_carry_le {b : ℕ} {xs : List ℕ} (h : Limbs b xs) {c : ℕ} (hc : c ≤ 1) {i : ℕ}
    (hi : i ≤ xs.length) : (2 * Nat.ofDigits (2 ^ b) (xs.take i) + c) / 2 ^ (b * i) ≤ 1 := by
  have hA := ofDigits_take_lt h hi
  have := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (b * i))).2
    (show 2 * Nat.ofDigits (2 ^ b) (xs.take i) + c < 2 * 2 ^ (b * i) by wr_omega)
  wr_omega

/-- **One step of the doubling.** The new limb, the new carry, and a bound. -/
theorem shl1_step {b : ℕ} {xs : List ℕ} (h : Limbs b xs) {c : ℕ} (hc : c ≤ 1) {i : ℕ}
    (hi : i < xs.length) :
    (xs[i] * 2 + (2 * Nat.ofDigits (2 ^ b) (xs.take i) + c) / 2 ^ (b * i)) % 2 ^ b =
        (2 * Nat.ofDigits (2 ^ b) xs + c) / 2 ^ (b * i) % 2 ^ b ∧
      (xs[i] * 2 + (2 * Nat.ofDigits (2 ^ b) (xs.take i) + c) / 2 ^ (b * i)) / 2 ^ b =
        (2 * Nat.ofDigits (2 ^ b) (xs.take (i + 1)) + c) / 2 ^ (b * (i + 1)) ∧
      xs[i] * 2 + (2 * Nat.ofDigits (2 ^ b) (xs.take i) + c) / 2 ^ (b * i) < 2 * 2 ^ b := by
  have hcr := shl1_carry_le h hc hi.le
  have hx : xs[i] < 2 ^ b := h _ (List.getElem_mem hi)
  have hsucc : Nat.ofDigits (2 ^ b) (xs.take (i + 1)) =
      Nat.ofDigits (2 ^ b) (xs.take i) + 2 ^ (b * i) * xs[i] := by
    rw [ofDigits_take_succ _ hi, List.getD_eq_getElem _ _ hi, ← pow_mul]
  have hsplit : Nat.ofDigits (2 ^ b) xs = Nat.ofDigits (2 ^ b) (xs.take (i + 1)) +
      2 ^ (b * i) * (2 ^ b * Nat.ofDigits (2 ^ b) (xs.drop (i + 1))) := by
    conv_lhs => rw [← List.take_append_drop (i + 1) xs]
    rw [Nat.ofDigits_append, List.length_take, Nat.min_eq_left (by wr_omega), ← pow_mul, Nat.mul_succ,
      pow_add, Nat.mul_assoc]
  have hW : (2 * Nat.ofDigits (2 ^ b) (xs.take (i + 1)) + c) / 2 ^ (b * i) =
      xs[i] * 2 + (2 * Nat.ofDigits (2 ^ b) (xs.take i) + c) / 2 ^ (b * i) := by
    rw [hsucc, show 2 * (Nat.ofDigits (2 ^ b) (xs.take i) + 2 ^ (b * i) * xs[i]) + c =
      2 * Nat.ofDigits (2 ^ b) (xs.take i) + c + 2 ^ (b * i) * (2 * xs[i]) by ring,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos _)]
    ring
  refine ⟨?_, ?_, by wr_omega⟩
  · rw [hsplit, ← hW, show 2 * (Nat.ofDigits (2 ^ b) (xs.take (i + 1)) +
        2 ^ (b * i) * (2 ^ b * Nat.ofDigits (2 ^ b) (xs.drop (i + 1)))) + c =
      2 * Nat.ofDigits (2 ^ b) (xs.take (i + 1)) + c +
        2 ^ (b * i) * (2 ^ b * (2 * Nat.ofDigits (2 ^ b) (xs.drop (i + 1)))) by ring,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.add_mul_mod_self_left]
  · rw [← hW, div_pow_succ]

theorem getElem_toLimbs_append_drop {b i V : ℕ} {xs : List ℕ} (hi : i < xs.length)
    (h' : i < (toLimbs b i V ++ xs.drop i).length) : (toLimbs b i V ++ xs.drop i)[i] = xs[i] := by
  rw [List.getElem_append_right (by simp [length_toLimbs])]
  simp [length_toLimbs]

theorem limbsShl1_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some limbsShl1) :
    Meets w p f ((limbsShl1Spec w).withCost fun x _ => 50 * x.2.1.length + 30) := by
  sep_enter ⟨b, xs, c⟩
  have h2b := two_le_pow h_2
  have h2bw := pow_lt_pow_w h_2 h_3
  sep_step
  sep_for (fun i (t : ℕ) => ⟨[pa, xs.length,
      (2 * Nat.ofDigits (2 ^ b) (xs.take i) + c) / 2 ^ (b * i), b, 2 ^ b, i, t], i ≤ xs.length,
    40 * (xs.length - i) + 5,
    [Assn.list pa (toLimbs b i (2 * Nat.ofDigits (2 ^ b) xs + c) ++ xs.drop i)]⟩) with t
  · obtain ⟨hmod, hdiv, hlt⟩ := shl1_step h_1 h hhi
    have hs := set_toLimbs (b := b) (V := 2 * Nat.ofDigits (2 ^ b) xs + c) (zs := xs) hhi
    have hx := getElem_toLimbs_append_drop (b := b) (V := 2 * Nat.ofDigits (2 ^ b) xs + c) hhi
      (by simp [length_toLimbs]; wr_omega)
    sep_run
    rw [hx]
    have := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hlt
    wr_omega
  · have hl := toLimbs_append_drop (b := b) (V := 2 * Nat.ofDigits (2 ^ b) xs + c) (zs := xs) rfl
    have hv := ofDigits_toLimbs b xs.length (2 * Nat.ofDigits (2 ^ b) xs + c)
    have hL := limbs_toLimbs b xs.length (2 * Nat.ofDigits (2 ^ b) xs + c)
    have hcr := shl1_carry_le h_1 h le_rfl
    rw [List.take_of_length_le le_rfl] at hcr ⊢
    sep_run

/-! ### Facts for the long division -/

/-- Bit `t` of a number, read from its limb `t / b`. -/
theorem bit_of_limb {b : ℕ} (hb : 0 < b) {xs : List ℕ} (h : Limbs b xs) {t : ℕ}
    (ht : t / b < xs.length) :
    (xs[t / b] >>> (t % b)) % 2 = Nat.ofDigits (2 ^ b) xs / 2 ^ t % 2 := by
  have hs := Nat.mod_lt t hb
  rw [getElem_eq_limb h ht, Nat.shiftRight_eq_div_pow]
  generalize Nat.ofDigits (2 ^ b) xs = X
  rw [show 2 ^ b = 2 ^ (t % b) * 2 ^ (b - t % b) by rw [← pow_add, Nat.add_sub_cancel' hs.le],
    Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by wr_omega : b - t % b ≠ 0)), Nat.div_div_eq_div_mul,
    ← pow_add, Nat.div_add_mod]

/-- The bits from `t` on are twice the bits from `t + 1` on, plus bit `t`. -/
theorem div_pow_eq_bit (X t : ℕ) : X / 2 ^ t = 2 * (X / 2 ^ (t + 1)) + X / 2 ^ t % 2 := by
  rw [pow_succ, ← Nat.div_div_eq_div_mul]
  exact (Nat.div_add_mod _ 2).symm

/-- **One turn of the long division.** `R` is `H % Y`, and the turn takes the next bit `d`, so
that the bits done become `H' = 2 * H + d`. With `M = 2 ^ (b * k)`, the doubling gives
`V % M` and the bit `c = V / M` of `V = 2 * R + d`, and the subtraction gives `T` and the borrow
`u`. If `Y ≠ 0` and `u ≤ c`, then `T` is the new remainder and the new bit of the quotient is
`1`. -/
theorem divStep_sub {H Y d M T u : ℕ} (hY : Y ≠ 0) (hd : d ≤ 1) (hYM : Y < M)
    (hT : T + Y = (2 * (H % Y) + d) % M + u * M) (hu : u ≤ 1)
    (hc : u < (2 * (H % Y) + d) / M + 1) :
    T = (2 * H + d) % Y ∧ (2 * H + d) / Y = 2 * (H / Y) + 1 := by
  have hR := Nat.mod_lt H (Nat.pos_of_ne_zero hY)
  have hq := Nat.div_add_mod H Y
  have hV := Nat.div_add_mod (2 * (H % Y) + d) M
  have hVM := Nat.mod_lt (2 * (H % Y) + d) (show 0 < M by wr_omega)
  generalize H % Y = R at *
  generalize H / Y = q at *
  generalize (2 * R + d) / M = c at *
  generalize (2 * R + d) % M = r at *
  have hc1 : c ≤ 1 := by
    by_contra hc2
    have : M * 2 ≤ M * c := Nat.mul_le_mul_left _ (by wr_omega)
    wr_omega
  have hT' : T + Y = 2 * R + d := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hc1 with rfl | rfl <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hu with rfl | rfl <;> wr_omega
  have e : Y * (2 * q + 1) = 2 * (Y * q) + Y := by ring
  have := (Nat.div_mod_unique (Nat.pos_of_ne_zero hY)).2
    (show T + Y * (2 * q + 1) = 2 * H + d ∧ T < Y by wr_omega)
  exact ⟨this.2.symm, this.1⟩

/-- **The other turns.** If `Y = 0`, or if `Y ≠ 0` and the borrow is larger than the bit that
fell out, then `V % M` is the new remainder and the new bit of the quotient is `0`. -/
theorem divStep_keep {H Y d M T u : ℕ} (hYM : Y < M) (hH : 2 * H + d < M)
    (hT : T + Y = (2 * (H % Y) + d) % M + u * M) (hTM : T < M)
    (hc : Y = 0 ∨ ¬ u < (2 * (H % Y) + d) / M + 1) :
    (2 * (H % Y) + d) % M = (2 * H + d) % Y ∧ (2 * H + d) / Y = 2 * (H / Y) := by
  rcases hc with rfl | hc
  · simp only [Nat.mod_zero, Nat.div_zero, Nat.mul_zero]
    exact ⟨Nat.mod_eq_of_lt hH, trivial⟩
  · have hq := Nat.div_add_mod H Y
    have hV := Nat.div_add_mod (2 * (H % Y) + d) M
    have hVM := Nat.mod_lt (2 * (H % Y) + d) (show 0 < M by wr_omega)
    have hR : 0 < Y → H % Y < Y := Nat.mod_lt H
    generalize H % Y = R at *
    generalize H / Y = q at *
    generalize (2 * R + d) / M = c at *
    generalize (2 * R + d) % M = r at *
    have hu : u ≤ 1 := by
      by_contra hu
      have : 2 * M ≤ u * M := Nat.mul_le_mul_right _ (by wr_omega)
      wr_omega
    have hY : Y ≠ 0 := by
      rintro rfl
      have : M ≤ u * M := Nat.le_mul_of_pos_left M (by wr_omega)
      wr_omega
    have hR := hR (Nat.pos_of_ne_zero hY)
    have hlt : r = 2 * R + d ∧ 2 * R + d < Y := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hu with rfl | rfl
      · wr_omega
      · obtain rfl : c = 0 := by wr_omega
        wr_omega
    have e : Y * (2 * q) = 2 * (Y * q) := by ring
    have := (Nat.div_mod_unique (Nat.pos_of_ne_zero hY)).2
      (show r + Y * (2 * q) = 2 * H + d ∧ r < Y by wr_omega)
    exact ⟨this.2.symm, this.1⟩

/-- Adding `e` to the digit `j` of a list adds `B ^ j * e` to its value. -/
theorem ofDigits_set_add (B : ℕ) {l : List ℕ} {j : ℕ} (hj : j < l.length) (e : ℕ) :
    Nat.ofDigits B (l.set j (l[j] + e)) = Nat.ofDigits B l + B ^ j * e := by
  induction l generalizing j with
  | nil => simp at hj
  | cons x l ih =>
    cases j with
    | zero => simp [Nat.ofDigits_cons]; ring
    | succ j =>
      simp only [List.set_cons_succ, List.getElem_cons_succ, Nat.ofDigits_cons]
      rw [ih (by simpa using hj)]
      ring

/-- A multiple of `2 ^ (s + 1)`, cut to `b` bits, has room for the bit `s`. -/
theorem mul_pow_mod_add_lt {m s b : ℕ} (hs : s < b) : m * 2 ^ (s + 1) % 2 ^ b + 2 ^ s < 2 ^ b := by
  have hb : 2 ^ b = 2 ^ (b - (s + 1)) * 2 ^ (s + 1) := by rw [← pow_add, Nat.sub_add_cancel hs]
  rw [hb, Nat.mul_mod_mul_right]
  have h1 := Nat.mod_lt m (Nat.two_pow_pos (b - (s + 1)))
  have h2 := Nat.mul_le_mul_right (2 ^ (s + 1)) (show m % 2 ^ (b - (s + 1)) + 1 ≤ 2 ^ (b - (s + 1)) by wr_omega)
  rw [Nat.add_mul, Nat.one_mul] at h2
  have h3 : 2 ^ s < 2 ^ (s + 1) := Nat.pow_lt_pow_right (by norm_num) (by wr_omega)
  wr_omega

/-- **Setting bit `t` of the quotient.** The list `qs` holds a multiple of `2 ^ (t + 1)`; adding
`2 ^ (t % b)` to its limb `t / b` keeps it a limb, and adds `2 ^ t` to the value. -/
theorem quot_set_bit {b : ℕ} (hb : 0 < b) {qs : List ℕ} (h : Limbs b qs) {t m : ℕ}
    (ht : t / b < qs.length) (hq : Nat.ofDigits (2 ^ b) qs = m * 2 ^ (t + 1)) :
    qs[t / b] + 2 ^ (t % b) < 2 ^ b ∧ Limbs b (qs.set (t / b) (qs[t / b] + 2 ^ (t % b))) ∧
      Nat.ofDigits (2 ^ b) (qs.set (t / b) (qs[t / b] + 2 ^ (t % b))) = m * 2 ^ (t + 1) + 2 ^ t := by
  have hs := Nat.mod_lt t hb
  have htb := Nat.div_add_mod t b
  have hlt : qs[t / b] + 2 ^ (t % b) < 2 ^ b := by
    rw [getElem_eq_limb h ht, hq,
      show m * 2 ^ (t + 1) = m * 2 ^ (t % b + 1) * 2 ^ (b * (t / b)) by
        rw [Nat.mul_assoc, ← pow_add]; congr 2; wr_omega,
      Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
    exact mul_pow_mod_add_lt hs
  refine ⟨hlt, fun x hx => ?_, ?_⟩
  · rcases List.mem_or_eq_of_mem_set hx with hx | rfl
    · exact h x hx
    · exact hlt
  · rw [ofDigits_set_add _ ht, hq, ← pow_mul, ← pow_add, htb]

/-! ### Long division -/

wram_def limbsDivMod (isz shl sub cp : ℕ) (px, py, pq, pr, pt, k, b) {
  z := isz(py, k)
  t := b * k
  while t {
    t := t - 1
    d := (mem[px + t / b] >>> (t % b)) % 2
    c := shl(pr, k, d, b)
    u := sub(pr, py, pt, k, b)
    if z == 0 {
      if u < c + 1 {
        u := cp(pt, pr, k)
        mem[pq + t / b] := mem[pq + t / b] + (1 <<< (t % b))
      }
    }
  }
  return 0
}

/-- Divide the number at `px` by the number at `py`, of `k` limbs each: the quotient goes in the
`k` zero cells at `pq`, the remainder in the `k` zero cells at `pr`, and the `k` cells at `pt`
are scratch. A zero divisor gives the quotient `0` and the remainder `X`, as in `ℕ`. -/
def limbsDivModSpec (w : ℕ) : Spec (ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (b, xs, ys, ts) args => ⨆ (px : ℕ) (py : ℕ) (pq : ℕ) (pr : ℕ) (pt : ℕ),
    ⌜args = [px, py, pq, pr, pt, xs.length, b] ∧ ys.length = xs.length ∧ ts.length = xs.length ∧
      Limbs b xs ∧ Limbs b ys ∧ 1 ≤ b ∧ 2 * b ≤ w ∧ b * xs.length < 2 ^ w⌝ *
    Assn.list px xs * Assn.list py ys * Assn.list pq (List.replicate xs.length 0) *
      Assn.list pr (List.replicate xs.length 0) * Assn.list pt ts
  post := fun (b, xs, ys, _) args v => ⨆ (px : ℕ) (py : ℕ) (pq : ℕ) (pr : ℕ) (pt : ℕ)
      (ts : List ℕ),
    ⌜args = [px, py, pq, pr, pt, xs.length, b] ∧ v = 0 ∧ ts.length = xs.length ∧
      Limbs b (toLimbs b xs.length (Nat.ofDigits (2 ^ b) xs / Nat.ofDigits (2 ^ b) ys)) ∧
      Nat.ofDigits (2 ^ b) (toLimbs b xs.length (Nat.ofDigits (2 ^ b) xs / Nat.ofDigits (2 ^ b) ys)) =
        Nat.ofDigits (2 ^ b) xs / Nat.ofDigits (2 ^ b) ys ∧
      Limbs b (toLimbs b xs.length (Nat.ofDigits (2 ^ b) xs % Nat.ofDigits (2 ^ b) ys)) ∧
      Nat.ofDigits (2 ^ b) (toLimbs b xs.length (Nat.ofDigits (2 ^ b) xs % Nat.ofDigits (2 ^ b) ys)) =
        Nat.ofDigits (2 ^ b) xs % Nat.ofDigits (2 ^ b) ys⌝ *
    Assn.list px xs * Assn.list py ys *
      Assn.list pq (toLimbs b xs.length (Nat.ofDigits (2 ^ b) xs / Nat.ofDigits (2 ^ b) ys)) *
      Assn.list pr (toLimbs b xs.length (Nat.ofDigits (2 ^ b) xs % Nat.ofDigits (2 ^ b) ys)) *
      Assn.list pt ts

/-- The cost of `limbsDivMod`, with the costs `K * (k + 1)` of its four callees. -/
def limbsDivModCost (Kz Kh Ks Kc k b : ℕ) : ℕ :=
  Kz * (k + 1) + b * k * ((Kh + Ks + Kc) * (k + 1) + 80) + 40

theorem limbsDivMod_meets {w : ℕ} {p : Program} {f isz shl sub cp Kz Kh Ks Kc : ℕ}
    (hp : p.procs[f]? = some (limbsDivMod isz shl sub cp))
    (hz : Meets w p isz ((limbsIsZeroSpec w).withCost fun x _ => Kz * (x.2.length + 1)))
    (hh : Meets w p shl ((limbsShl1Spec w).withCost fun x _ => Kh * (x.2.1.length + 1)))
    (hs : Meets w p sub ((limbsSubSpec w).withCost fun x _ => Ks * (x.2.1.length + 1)))
    (hc : Meets w p cp ((copySpec w).withCost fun x _ => Kc * (x.1.length + 1))) :
    Meets w p f ((limbsDivModSpec w).withCost fun x _ =>
      limbsDivModCost Kz Kh Ks Kc x.2.1.length x.1) := by
  sep_enter ⟨b, xs, ys, ts⟩
  have h2b := two_le_pow h_4
  have h2bw := pow_lt_pow_w h_4 h_5
  have hw : 1 < 2 ^ w := by wr_omega
  have hXM := ofDigits_lt_pow h_2
  have hYM := ofDigits_lt_pow h_3
  rw [h] at hYM
  have hrep : Limbs b (List.replicate xs.length 0) := fun x hx => by
    rw [(List.mem_replicate.1 hx).2]; exact Nat.two_pow_pos b
  have hrv : Nat.ofDigits (2 ^ b) (List.replicate xs.length 0) = 0 :=
    ofDigits_eq_zero fun x hx => (List.mem_replicate.1 hx).2
  have hX0 : Nat.ofDigits (2 ^ b) xs / 2 ^ (b * xs.length) = 0 := Nat.div_eq_of_lt hXM
  sep_step from (b, _)
  sep_step
  subst hz_1 ht
  sep_while (fun (x : ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ) => (⟨[px, py, pq, pr, pt,
      xs.length, b, if Nat.ofDigits (2 ^ b) ys = 0 then 1 else 0, x.1, x.2.2.2.2.1,
      x.2.2.2.2.2.1, x.2.2.2.2.2.2],
    x.1 ≤ b * xs.length ∧ x.2.1.length = xs.length ∧ Limbs b x.2.1 ∧
      Nat.ofDigits (2 ^ b) x.2.1 = Nat.ofDigits (2 ^ b) xs / 2 ^ x.1 % Nat.ofDigits (2 ^ b) ys ∧
      x.2.2.1.length = xs.length ∧ Limbs b x.2.2.1 ∧
      Nat.ofDigits (2 ^ b) x.2.2.1 =
        Nat.ofDigits (2 ^ b) xs / 2 ^ x.1 / Nat.ofDigits (2 ^ b) ys * 2 ^ x.1 ∧
      x.2.2.2.1.length = xs.length,
    x.1 * ((Kh + Ks + Kc) * (xs.length + 1) + 80) + 20,
    [Assn.list px xs, Assn.list py ys, Assn.list pq x.2.2.1, Assn.list pr x.2.1,
      Assn.list pt x.2.2.2.1]⟩ : SInv))
    (fun x => x.1) from (b * xs.length, List.replicate xs.length 0, List.replicate xs.length 0,
      ts, 0, 0, 0) with ⟨t, rs, qs, ts', d, c, u⟩
  · obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by wr_omega⟩
    have htb : t / b < xs.length := (Nat.div_lt_iff_lt_mul (by wr_omega)).2 (by rw [Nat.mul_comm]; wr_omega)
    have hbit := bit_of_limb (by wr_omega) h_2 htb
    have hd1 : (xs[t / b] >>> (t % b)) % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by norm_num))
    sep_step
    sep_step
    sep_step
    sep_step
    have hLlen : (toLimbs b rs.length (2 * Nat.ofDigits (2 ^ b) rs + d_1)).length = xs.length := by
      rw [length_toLimbs, hinv_1]
    generalize toLimbs b rs.length (2 * Nat.ofDigits (2 ^ b) rs + d_1) = L at *
    have hlenT : (subLimbs b L ys).length = xs.length := by
      simp [subLimbs, length_carryRun, hLlen]
    generalize subLimbs b L ys = T at *
    rw [← hu_1] at h_13 h_16
    rw [h_12, hLlen, ← pow_mul, ← hinv_1, hinv_3, hinv_1] at h_16
    have hc2 : c_1 + 1 < 2 ^ w := by have := hc_1 ▸ h_10; wr_omega
    rw [hinv_3, hinv_1] at hc_1
    have hTM := ofDigits_lt_pow h_14
    rw [hlenT] at hTM
    have hH' := div_pow_eq_bit (Nat.ofDigits (2 ^ b) xs) t
    rw [← hbit, ← hd_1] at hH'
    have hHM : 2 * (Nat.ofDigits (2 ^ b) xs / 2 ^ (t + 1)) + d_1 < 2 ^ (b * xs.length) := by
      rw [← hH']; exact lt_of_le_of_lt (Nat.div_le_self _ _) hXM
    have hd2 : d_1 ≤ 1 := by rw [hd_1]; exact hd1
    simp only [hinv_1, hLlen]
    sep_step
    · have hY0 : Nat.ofDigits (2 ^ b) ys ≠ 0 := by simpa using hcond_1
      sep_step
      · obtain ⟨e₁, e₂⟩ := divStep_sub hY0 hd2 hYM h_16 h_13 (by rw [← hc_1]; exact hcond_2)
        obtain ⟨hqb, hql, hqv⟩ := quot_set_bit (by wr_omega) hinv_5 (by wr_omega) hinv_6
        have hqw : qs[t / b] + 2 ^ (t % b) < 2 ^ w := by wr_omega
        have hsw : 2 ^ (t % b) < 2 ^ w := by wr_omega
        have hsw' : 1 <<< (t % b) < 2 ^ w := by rw [Nat.one_shiftLeft]; wr_omega
        have hTv : Nat.ofDigits (2 ^ b) T = Nat.ofDigits (2 ^ b) xs / 2 ^ t % Nat.ofDigits (2 ^ b) ys := by
          rw [hH']; exact e₁
        have hqv' : Nat.ofDigits (2 ^ b) (qs.set (t / b) (qs[t / b] + 2 ^ (t % b))) =
            Nat.ofDigits (2 ^ b) xs / 2 ^ t / Nat.ofDigits (2 ^ b) ys * 2 ^ t := by
          rw [hqv, hH', e₂]; ring
        rw [← Nat.one_shiftLeft (t % b)] at hql hqv'
        sep_step
        simp only [hlenT]
        sep_run
      · obtain ⟨k₁, k₂⟩ := divStep_keep hYM hHM h_16 hTM (Or.inr (by rw [← hc_1]; wr_omega))
        have hLv : Nat.ofDigits (2 ^ b) L = Nat.ofDigits (2 ^ b) xs / 2 ^ t % Nat.ofDigits (2 ^ b) ys := by
          rw [h_12, hinv_3, hinv_1, hH']; exact k₁
        have hqv : Nat.ofDigits (2 ^ b) qs =
            Nat.ofDigits (2 ^ b) xs / 2 ^ t / Nat.ofDigits (2 ^ b) ys * 2 ^ t := by
          rw [hinv_6, hH', k₂]; ring
        sep_run
    · have hY : Nat.ofDigits (2 ^ b) ys = 0 := by
        by_contra hne; simp [hne] at hcond_1
      obtain ⟨k₁, k₂⟩ := divStep_keep hYM hHM h_16 hTM (Or.inl hY)
      have hLv : Nat.ofDigits (2 ^ b) L = Nat.ofDigits (2 ^ b) xs / 2 ^ t % Nat.ofDigits (2 ^ b) ys := by
        rw [h_12, hinv_3, hinv_1, hH']; exact k₁
      have hqv : Nat.ofDigits (2 ^ b) qs =
          Nat.ofDigits (2 ^ b) xs / 2 ^ t / Nat.ofDigits (2 ^ b) ys * 2 ^ t := by
        rw [hinv_6, hH', k₂]; ring
      sep_run
  · simp only [pow_zero, Nat.div_one, Nat.mul_one] at hinv_3 hinv_6
    have hq : qs = toLimbs b xs.length (Nat.ofDigits (2 ^ b) xs / Nat.ofDigits (2 ^ b) ys) := by
      rw [← toLimbs_ofDigits hinv_5, hinv_6, hinv_4]
    have hr : rs = toLimbs b xs.length (Nat.ofDigits (2 ^ b) xs % Nat.ofDigits (2 ^ b) ys) := by
      rw [← toLimbs_ofDigits hinv_2, hinv_3, hinv_1]
    subst hq hr
    have hqL := limbs_toLimbs b xs.length (Nat.ofDigits (2 ^ b) xs / Nat.ofDigits (2 ^ b) ys)
    have hrL := limbs_toLimbs b xs.length (Nat.ofDigits (2 ^ b) xs % Nat.ofDigits (2 ^ b) ys)
    sep_run
  · simp only [limbsDivModCost, h]; push_cast; ring_nf; wr_omega
  · rw [hrv, hX0]; simp
  · rw [hrv, hX0]; simp

/-! ### Costs up to a constant, and the module -/

theorem limbsShl1_meetsO {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some limbsShl1) :
    MeetsO w p f (limbsShl1Spec w) fun x _ => x.2.1.length + 1 :=
  MeetsO.of_meets (limbsShl1_meets hp) ⟨50, fun _ => by dsimp only; wr_omega⟩

/-- Long division takes `O(b * k * (k + 1) + k + 1)` steps: `b * k` turns, each with calls that
take `O(k + 1)` steps. -/
theorem limbsDivMod_meetsO {w : ℕ} {p : Program} {f isz shl sub cp : ℕ}
    (hp : p.procs[f]? = some (limbsDivMod isz shl sub cp))
    (hz : MeetsO w p isz (limbsIsZeroSpec w) fun x _ => x.2.length + 1)
    (hh : MeetsO w p shl (limbsShl1Spec w) fun x _ => x.2.1.length + 1)
    (hs : MeetsO w p sub (limbsSubSpec w) fun x _ => x.2.1.length + 1)
    (hc : MeetsO w p cp (copySpec w) fun x _ => x.1.length + 1) :
    MeetsO w p f (limbsDivModSpec w)
      fun x _ => x.1 * x.2.1.length * (x.2.1.length + 1) + x.2.1.length + 1 := by
  obtain ⟨Kz, hKz⟩ := hz
  obtain ⟨Kh, hKh⟩ := hh
  obtain ⟨Ks, hKs⟩ := hs
  obtain ⟨Kc, hKc⟩ := hc
  refine MeetsO.of_meets (limbsDivMod_meets hp hKz hKh hKs hKc)
    ⟨Kz + Kh + Ks + Kc + 120, fun xa => ?_⟩
  unfold limbsDivModCost
  dsimp only
  generalize xa.1.2.1.length = k
  generalize xa.1.1 = b
  have hA : b * k ≤ b * k * (k + 1) := Nat.le_mul_of_pos_right _ (by wr_omega)
  rw [show b * k * ((Kh + Ks + Kc) * (k + 1) + 80) = (Kh + Ks + Kc) * (b * k * (k + 1)) + 80 * (b * k)
    by ring]
  generalize b * k * (k + 1) = A at *
  generalize b * k = B at *
  wr_nlinarith

/-- The procedures of this file, by name. `limbsDivMod` calls `limbsIsZero` of
`limbsBitsMod`, `limbsShl1`, `limbsSub` of `limbsMod`, and `copy` of `arrayMod`. -/
def limbsDivModMod : Module String := ⟨[("limbsShl1", fun _ => limbsShl1),
  ("limbsDivMod", fun idx => limbsDivMod (idx "limbsIsZero") (idx "limbsShl1") (idx "limbsSub")
    (idx "copy"))]⟩

/-- In every program that places `limbsDivModMod`, and has `limbsIsZero`, `limbsSub` and `copy`
at the indices of their names, the shift by one bit takes `O(k)` steps and long division takes
`O(b * k * (k + 1) + k + 1)` steps. -/
theorem limbsDivModMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hp : limbsDivModMod.Placed p idx)
    (hz : MeetsO w p (idx "limbsIsZero") (limbsIsZeroSpec w) fun x _ => x.2.length + 1)
    (hs : MeetsO w p (idx "limbsSub") (limbsSubSpec w) fun x _ => x.2.1.length + 1)
    (hc : MeetsO w p (idx "copy") (copySpec w) fun x _ => x.1.length + 1) :
    MeetsO w p (idx "limbsShl1") (limbsShl1Spec w) (fun x _ => x.2.1.length + 1) ∧
    MeetsO w p (idx "limbsDivMod") (limbsDivModSpec w)
      (fun x _ => x.1 * x.2.1.length * (x.2.1.length + 1) + x.2.1.length + 1) := by
  have hh := limbsShl1_meetsO (w := w) (hp.get (n := "limbsShl1") (b := fun _ => limbsShl1)
    (by simp [limbsDivModMod]))
  exact ⟨hh, limbsDivMod_meetsO (hp.get (n := "limbsDivMod")
    (b := fun idx => limbsDivMod (idx "limbsIsZero") (idx "limbsShl1") (idx "limbsSub")
      (idx "copy")) (by simp [limbsDivModMod])) hz hh hs hc⟩

end WordRAM.Std
