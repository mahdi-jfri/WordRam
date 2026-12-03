module

public import WordRAM.Std.Limbs

/-!
# Schoolbook multiplication of long numbers

The product of `xs` (`ka` limbs) and `ys` (`kb` limbs) goes in `ka + kb` zero cells. Row `i`
adds `ys[i]` times `xs` into the cells from place `i` on, with a carry, and puts the last carry at
place `i + ka`, which is still zero. `mulAcc b xs ys i` is the list of cells after `i` rows, and
`mulAcc_spec` gives its value. The limbs and the notation are those of `WordRAM/Std/Limbs.lean`.
-/

@[expose] public section

open WordRAM.Sep

namespace WordRAM.Std

/-! ### Schoolbook multiplication -/

/-- The step of row `i` of the product: add the cell `A[i + j]`, limb `j` of `xs` times `y`,
and the carry. -/
def rowStep (b : ℕ) (xs A : List ℕ) (i y j c : ℕ) : ℕ × ℕ :=
  ((A.getD (i + j) 0 + xs.getD j 0 * y + c) % 2 ^ b, (A.getD (i + j) 0 + xs.getD j 0 * y + c) / 2 ^ b)

/-- The cells of the product after `i` rows: row `i` adds `ys[i]` times `xs` at place `i`, and
puts its last carry at place `i + ka`. -/
def mulAcc (b : ℕ) (xs ys : List ℕ) : ℕ → List ℕ
  | 0 => List.replicate (xs.length + ys.length) 0
  | i + 1 =>
    let A := mulAcc b xs ys i
    let R := carryRun (rowStep b xs A i (ys.getD i 0)) xs.length
    A.take i ++ R.1 ++ [R.2] ++ A.drop (i + xs.length + 1)

/-- **The value of a partial row.** After `j` steps of row `i`, the new limbs and the carry give
the cells `i, …, i + j - 1` plus `y` times the first `j` limbs of `xs`. -/
theorem rowRun_spec {b : ℕ} (hb : 1 ≤ b) {xs A : List ℕ} (hx : Limbs b xs) (hA : Limbs b A) {i y : ℕ}
    (hy : y < 2 ^ b) :
    ∀ j ≤ xs.length,
      Nat.ofDigits (2 ^ b) (carryRun (rowStep b xs A i y) j).1 +
          (carryRun (rowStep b xs A i y) j).2 * (2 ^ b) ^ j =
        Nat.ofDigits (2 ^ b) ((A.drop i).take j) + Nat.ofDigits (2 ^ b) (xs.take j) * y ∧
      (carryRun (rowStep b xs A i y) j).2 < 2 ^ b ∧ Limbs b (carryRun (rowStep b xs A i y) j).1 := by
  intro j
  induction j with
  | zero => intro _; simp [carryRun, Limbs, Nat.two_pow_pos b]
  | succ j ih =>
    intro hj
    obtain ⟨hv, hc, hL⟩ := ih (by wr_omega)
    have hB := two_le_pow hb
    have hlen := length_carryRun (rowStep b xs A i y) j
    have hxj := hx.getD_lt j
    have haj := hA.getD_lt (i + j)
    simp only [carryRun, rowStep]
    wr_set B := 2 ^ b
    wr_set L := (carryRun (rowStep b xs A i y) j).1
    wr_set c := (carryRun (rowStep b xs A i y) j).2
    wr_set a := A.getD (i + j) 0
    wr_set s := a + xs.getD j 0 * y + c with hs_def
    have hs := Nat.mod_add_div s B
    have hsB : s < B * B := by
      have h1 : xs.getD j 0 * y ≤ (B - 1) * (B - 1) := Nat.mul_le_mul (by wr_omega) (by wr_omega)
      obtain ⟨C, hC⟩ : ∃ C, B = C + 1 := ⟨B - 1, by wr_omega⟩
      rw [hC] at h1 hc haj ⊢; simp only [Nat.add_sub_cancel] at h1; wr_nlinarith
    refine ⟨?_, (Nat.div_lt_iff_lt_mul (by wr_omega)).2 hsB, hL.append (Nat.mod_lt _ (by wr_omega))⟩
    have hAj : Nat.ofDigits B ((A.drop i).take (j + 1)) =
        Nat.ofDigits B ((A.drop i).take j) + B ^ j * a := by
      rw [ofDigits_take_succ', getD_drop]
    rw [Nat.ofDigits_append, Nat.ofDigits_singleton, hlen, hAj, ofDigits_take_succ B (by wr_omega)]
    calc Nat.ofDigits B L + B ^ j * (s % B) + s / B * B ^ (j + 1)
        = Nat.ofDigits B L + B ^ j * (s % B + B * (s / B)) := by ring
      _ = (Nat.ofDigits B L + c * B ^ j) + B ^ j * a + B ^ j * (xs.getD j 0 * y) := by
          rw [hs, hs_def]; ring
      _ = _ := by rw [hv]; ring

theorem ofDigits_eq_zero {B : ℕ} {l : List ℕ} (h : ∀ x ∈ l, x = 0) : Nat.ofDigits B l = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [Nat.ofDigits_cons, h x (by simp), ih fun y hy => h y (by simp [hy])]; simp

theorem drop_zeros {A : List ℕ} {m : ℕ} (h : ∀ t, m ≤ t → A.getD t 0 = 0) :
    ∀ x ∈ A.drop m, x = 0 := by
  intro x hx
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hx
  have := h (m + k) (by wr_omega)
  rw [List.getElem_drop, ← List.getD_eq_getElem _ 0]; exact this

theorem Limbs.of_sublist {b : ℕ} {l l' : List ℕ} (h : Limbs b l) (hs : l'.Sublist l) : Limbs b l' :=
  fun x hx => h x (hs.subset hx)

/-- **The rows of the product.** After `i` rows, the cells are limbs, the cells from `i + ka` on
are zero, and their value is `xs` times the first `i` limbs of `ys`. -/
theorem mulAcc_spec {b : ℕ} (hb : 1 ≤ b) {xs ys : List ℕ} (hx : Limbs b xs) (hy : Limbs b ys) :
    ∀ i ≤ ys.length, (mulAcc b xs ys i).length = xs.length + ys.length ∧
      Limbs b (mulAcc b xs ys i) ∧
      (∀ t, i + xs.length ≤ t → (mulAcc b xs ys i).getD t 0 = 0) ∧
      Nat.ofDigits (2 ^ b) (mulAcc b xs ys i) =
        Nat.ofDigits (2 ^ b) xs * Nat.ofDigits (2 ^ b) (ys.take i) := by
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨by simp [mulAcc], fun x hx => ?_, fun t _ => ?_, ?_⟩
    · simp only [mulAcc, List.mem_replicate] at hx; rw [hx.2]; exact Nat.two_pow_pos b
    · simp only [mulAcc, List.getD_eq_getElem?_getD, List.getElem?_replicate]
      split_ifs <;> rfl
    · simp only [mulAcc, List.take_zero, Nat.ofDigits_nil, Nat.mul_zero]
      exact ofDigits_eq_zero fun x hx => (List.mem_replicate.1 hx).2
  | succ i ih =>
    intro hi
    obtain ⟨hlen, hlim, hzero, hval⟩ := ih (by wr_omega)
    have hyi := hy.getD_lt i
    obtain ⟨hrv, hrc, hrl⟩ := rowRun_spec hb hx hlim (i := i) hyi xs.length le_rfl
    have hrlen := length_carryRun (rowStep b xs (mulAcc b xs ys i) i (ys.getD i 0)) xs.length
    simp only [mulAcc]
    wr_set A := mulAcc b xs ys i
    wr_set L := (carryRun (rowStep b xs A i (ys.getD i 0)) xs.length).1
    wr_set c := (carryRun (rowStep b xs A i (ys.getD i 0)) xs.length).2
    have hpre : (A.take i ++ L ++ [c]).length = i + xs.length + 1 := by
      simp [hrlen]; wr_omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [List.length_append, hpre, List.length_drop]; wr_omega
    · intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with ((hx | hx) | hx) | hx
      · exact hlim x (List.mem_of_mem_take hx)
      · exact hrl x hx
      · rw [hx]; exact hrc
      · exact hlim x (List.mem_of_mem_drop hx)
    · intro t ht
      rw [List.getD_append_right _ _ _ _ (by wr_omega), hpre, getD_drop]
      exact hzero _ (by wr_omega)
    · have hz1 := ofDigits_eq_zero (B := 2 ^ b) (drop_zeros (m := i + xs.length + 1) fun t ht =>
        hzero t (by wr_omega))
      have hz2 := ofDigits_eq_zero (B := 2 ^ b) (drop_zeros (m := i + xs.length) fun t ht =>
        hzero t (by wr_omega))
      have hA : Nat.ofDigits (2 ^ b) A = Nat.ofDigits (2 ^ b) (A.take i) +
          (2 ^ b) ^ i * Nat.ofDigits (2 ^ b) ((A.drop i).take xs.length) := by
        conv_lhs => rw [← List.take_append_drop i A,
          ← List.take_append_drop xs.length (A.drop i)]
        rw [Nat.ofDigits_append, Nat.ofDigits_append, List.drop_drop, hz2, List.length_take,
          List.length_take, List.length_drop, Nat.min_eq_left (by wr_omega),
          Nat.min_eq_left (by wr_omega)]
        ring
      rw [Nat.ofDigits_append, Nat.ofDigits_append, Nat.ofDigits_append, Nat.ofDigits_singleton, hz1,
        Nat.mul_zero, Nat.add_zero, ofDigits_take_succ' _ ys i]
      simp only [List.length_append, List.length_take, hrlen]
      rw [Nat.min_eq_left (by wr_omega)]
      calc Nat.ofDigits (2 ^ b) (A.take i) + (2 ^ b) ^ i * Nat.ofDigits (2 ^ b) L +
            (2 ^ b) ^ (i + xs.length) * c
          = Nat.ofDigits (2 ^ b) (A.take i) +
            (2 ^ b) ^ i * (Nat.ofDigits (2 ^ b) L + c * (2 ^ b) ^ xs.length) := by ring
        _ = Nat.ofDigits (2 ^ b) A + (2 ^ b) ^ i * (Nat.ofDigits (2 ^ b) xs * ys.getD i 0) := by
          rw [hrv, hA, List.take_of_length_le (le_of_eq rfl)]; ring
        _ = _ := by rw [hval]; ring

theorem getElem_append_drop {P A : List ℕ} {m : ℕ} (hP : P.length = m) (h : m < A.length)
    (h' : m < (P ++ A.drop m).length) : (P ++ A.drop m)[m] = A.getD m 0 := by
  rw [List.getElem_append_right (by wr_omega)]
  simp only [hP, Nat.sub_self, List.getElem_drop, Nat.add_zero]
  rw [List.getD_eq_getElem _ _ h]

/-- The product of `xs` and `ys`, in `ka + kb` limbs. -/
def mulLimbsAll (b : ℕ) (xs ys : List ℕ) : List ℕ := mulAcc b xs ys ys.length

wram_def limbsMul (pa, pb, pc, ka, kb, b) {
  B := 1 <<< b
  for i in 0 .. kb {
    c := 0
    for j in 0 .. ka {
      s := mem[pc + i + j] + mem[pa + j] * mem[pb + i] + c
      mem[pc + i + j] := s % B
      c := s / B
    }
    mem[pc + i + ka] := c
  }
  return 0
}

/-- Multiply the numbers at `pa` (`ka` limbs) and `pb` (`kb` limbs) into the `ka + kb` zero
cells at `pc`. -/
def limbsMulSpec (w : ℕ) : Spec (ℕ × List ℕ × List ℕ) where
  pre := fun (b, xs, ys) args => ⨆ (pa : ℕ) (pb : ℕ) (pc : ℕ),
    ⌜args = [pa, pb, pc, xs.length, ys.length, b] ∧ Limbs b xs ∧ Limbs b ys ∧ 1 ≤ b ∧ 2 * b ≤ w⌝ *
    Assn.list pa xs * Assn.list pb ys * Assn.list pc (List.replicate (xs.length + ys.length) 0)
  post := fun (b, xs, ys) args v => ⨆ (pa : ℕ) (pb : ℕ) (pc : ℕ),
    ⌜args = [pa, pb, pc, xs.length, ys.length, b] ∧ v = 0 ∧ Limbs b (mulLimbsAll b xs ys) ∧
      Nat.ofDigits (2 ^ b) (mulLimbsAll b xs ys) =
        Nat.ofDigits (2 ^ b) xs * Nat.ofDigits (2 ^ b) ys⌝ *
    Assn.list pa xs * Assn.list pb ys * Assn.list pc (mulLimbsAll b xs ys)

/-- The cost of `limbsMul`. -/
def limbsMulCost (ka kb : ℕ) : ℕ := (50 * ka + 60) * kb + 30

theorem limbsMul_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some limbsMul) :
    Meets w p f ((limbsMulSpec w).withCost fun x _ => limbsMulCost x.2.1.length x.2.2.length) := by
  sep_enter ⟨b, xs, ys⟩
  have h2b := two_le_pow h_2
  have h2bw := pow_lt_pow_w h_2 h_3
  have hacc := mulAcc_spec h_2 h h_1
  sep_step
  sep_for (fun i (t : ℕ × ℕ × ℕ) => ⟨[pa, pb, pc, xs.length, ys.length, b, 2 ^ b, i, t.1,
      t.2.1, t.2.2], i ≤ ys.length,
    (ys.length - i) * (50 * xs.length + 50) + 5,
    [Assn.list pa xs, Assn.list pb ys, Assn.list pc (mulAcc b xs ys i)]⟩) with ⟨c₀, j₀, s₀⟩
  · obtain ⟨hlen, hlim, hzero, -⟩ := hacc i (by wr_omega)
    have hyi := h_1.getD_lt i
    have hyi' : ys[i]'(by wr_omega) = ys.getD i 0 := (List.getD_eq_getElem _ _ _).symm
    have hrun := rowRun_spec h_2 h hlim (i := i) hyi
    sep_apply (congrArg (Assn.list pc) (show mulAcc b xs ys i =
      ((mulAcc b xs ys i).take i ++ (carryRun (rowStep b xs (mulAcc b xs ys i) i (ys.getD i 0)) 0).1) ++
        (mulAcc b xs ys i).drop (i + 0) by simp [carryRun]))
    sep_step
    sep_for (fun j (t : ℕ) => ⟨[pa, pb, pc, xs.length, ys.length, b, 2 ^ b, i,
        (carryRun (rowStep b xs (mulAcc b xs ys i) i (ys.getD i 0)) j).2, j, t], j ≤ xs.length,
      40 * (xs.length - j) + ((ys.length - (i + 1)) * (50 * xs.length + 50) + 25),
      [Assn.list pa xs, Assn.list pb ys,
        Assn.list pc (((mulAcc b xs ys i).take i ++
          (carryRun (rowStep b xs (mulAcc b xs ys i) i (ys.getD i 0)) j).1) ++
          (mulAcc b xs ys i).drop (i + j))]⟩) with t₀
    · obtain ⟨-, hc, hL⟩ := hrun j (by wr_omega)
      have hPl : ((mulAcc b xs ys i).take i ++
          (carryRun (rowStep b xs (mulAcc b xs ys i) i (ys.getD i 0)) j).1).length = i + j := by
        simp [length_carryRun]; wr_omega
      have hll := length_append_drop (zs := mulAcc b xs ys i) hPl (by wr_omega)
      have ha := getElem_append_drop (A := mulAcc b xs ys i) hPl (by wr_omega) (by wr_omega)
      have hxj : xs[j]'(by wr_omega) = xs.getD j 0 := (List.getD_eq_getElem _ _ _).symm
      have hxl := h.getD_lt j
      have hal := hlim.getD_lt (i + j)
      have hword := limb_bound h_3 hxl hyi hc hal
      have hprod : xs[j]'(by wr_omega) * ys[i]'(by wr_omega) < 2 ^ w := by rw [hxj, hyi']; wr_omega
      clear hacc hrun hzero
      have hs1 : ((mulAcc b xs ys i).take i ++
          (carryRun (rowStep b xs (mulAcc b xs ys i) i (ys.getD i 0)) j).1 ++
          (mulAcc b xs ys i).drop (i + j))[i + j]'(by wr_omega) + xs[j]'(by wr_omega) * ys[i]'(by wr_omega)
          < 2 ^ w := by rw [ha, hxj, hyi']; wr_omega
      have hs2 : ((mulAcc b xs ys i).take i ++
          (carryRun (rowStep b xs (mulAcc b xs ys i) i (ys.getD i 0)) j).1 ++
          (mulAcc b xs ys i).drop (i + j))[i + j]'(by wr_omega) + xs[j]'(by wr_omega) * ys[i]'(by wr_omega) +
          (carryRun (rowStep b xs (mulAcc b xs ys i) i (ys.getD i 0)) j).2 < 2 ^ w := by
        rw [ha, hxj, hyi']; wr_omega
      sep_run
      all_goals first
        | wr_omega
        | (rw [hs, ha, hxj, hyi']; rfl)
        | (rw [set_append_drop hPl (by wr_omega), hs, ha, hxj, hyi']
           simp only [carryRun, rowStep, List.append_assoc]; try rfl)
    · obtain ⟨-, hc, hL⟩ := hrun xs.length le_rfl
      have hPl : ((mulAcc b xs ys i).take i ++
          (carryRun (rowStep b xs (mulAcc b xs ys i) i (ys.getD i 0)) xs.length).1).length =
          i + xs.length := by
        simp [length_carryRun]; wr_omega
      have hll := length_append_drop (zs := mulAcc b xs ys i) hPl (by wr_omega)
      have hnext : ((mulAcc b xs ys i).take i ++
          (carryRun (rowStep b xs (mulAcc b xs ys i) i (ys.getD i 0)) xs.length).1 ++
          (mulAcc b xs ys i).drop (i + xs.length)).set (i + xs.length)
          (carryRun (rowStep b xs (mulAcc b xs ys i) i (ys.getD i 0)) xs.length).2 =
          mulAcc b xs ys (i + 1) := by
        rw [set_append_drop hPl (by wr_omega)]; rfl
      clear hacc hrun hzero
      sep_run
  · obtain ⟨-, hlim, -, hval⟩ := hacc ys.length le_rfl
    rw [List.take_length] at hval
    rw [show mulAcc b xs ys ys.length = mulLimbsAll b xs ys from rfl] at hlim hval ⊢
    sep_run
  · simp only [limbsMulCost, Nat.sub_zero]; push_cast; ring_nf; wr_omega

/-! ### Cost in `O` form -/

section CostO

variable {w : ℕ} {p : Program} {f : ℕ}

/-- The schoolbook product takes `O((ka + 1) * kb + 1)` steps. -/
theorem limbsMul_meetsO (hp : p.procs[f]? = some limbsMul) :
    MeetsO w p f (limbsMulSpec w) fun x _ => (x.2.1.length + 1) * x.2.2.length + 1 :=
  MeetsO.of_meets (limbsMul_meets hp) ⟨60, fun _ => by simp only [limbsMulCost]; wr_nlinarith⟩

end CostO

/-! ### The module -/

/-- The schoolbook product, by name. -/
def limbsMulMod : Module String := ⟨[("limbsMul", fun _ => limbsMul)]⟩

/-- In every program that places `limbsMulMod`, the product takes `O((ka + 1) * kb + 1)`
steps. -/
theorem limbsMulMod_meets {w : ℕ} {p : Program} {idx : String → ℕ} (hp : limbsMulMod.Placed p idx) :
    MeetsO w p (idx "limbsMul") (limbsMulSpec w)
      (fun x _ => (x.2.1.length + 1) * x.2.2.length + 1) :=
  limbsMul_meetsO (hp.get (n := "limbsMul") (b := fun _ => limbsMul) (by simp [limbsMulMod]))

end WordRAM.Std
