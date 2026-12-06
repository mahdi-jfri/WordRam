module

public import WordRAMCslib.Defs
public import WordRAM.Coins

/-!
# Rejection sampling on fair random bits

Exact acceptance (`rejIndex_eq_zero_of_dvd`, `rejIndex_two_pow_sub_one`), coordinate locality, and
geometric-series bounds (`tsum_coins_rejIndex_and_mod_and_pow`: uniformity and exponential
try-count bound) for `WordRAMCslib.rejLimit` and `WordRAMCslib.rejIndex` under `WordRAM.coins`.
-/

public section

namespace WordRAMCslib

open MeasureTheory

/-- Every accepted word fits in `w` bits when `k < 2 ^ w`. -/
theorem rejLimit_lt {w k : ℕ} (hk : k < 2 ^ w) : rejLimit w k < 2 ^ w := by
  have := Nat.div_mul_le_self (2 ^ w - 1 - k) (k + 1)
  simp only [rejLimit]
  omega

/-- `rejIndex w k ω pos = some j` iff word `j` is accepted and all earlier words are rejected. -/
theorem rejIndex_eq_some_iff {w k : ℕ} {ω : ℕ → Bool} {pos j : ℕ} :
    rejIndex w k ω pos = some j ↔
      WordRAM.readWord ω (pos + j * w) w ≤ rejLimit w k ∧
      ∀ i < j, rejLimit w k < WordRAM.readWord ω (pos + i * w) w := by
  classical
  unfold rejIndex
  split_ifs with h
  · simp [Nat.find_eq_iff, not_le]
  · exact ⟨by simp, fun ⟨hle, _⟩ => absurd ⟨j, hle⟩ h⟩

/-- `rejIndex w k ω pos = none` iff every word from `pos` onward is rejected. -/
theorem rejIndex_eq_none_iff {w k : ℕ} {ω : ℕ → Bool} {pos : ℕ} :
    rejIndex w k ω pos = none ↔ ∀ j, rejLimit w k < WordRAM.readWord ω (pos + j * w) w := by
  classical
  simp [rejIndex, not_le]

/-- When `k + 1 ∣ 2 ^ w`, rejection sampling accepts the first word (`some 0`). -/
theorem rejIndex_eq_zero_of_dvd {w k : ℕ} (hdvd : k + 1 ∣ 2 ^ w) (ω : ℕ → Bool) (pos : ℕ) :
    rejIndex w k ω pos = some 0 := by
  obtain ⟨_ | q, hq⟩ := hdvd
  · simp at hq
  · have hlim : rejLimit w k = 2 ^ w - 1 := by
      have : (k + 1) * (q + 1) = q * (k + 1) + k + 1 := by ring
      rw [rejLimit,
        show 2 ^ w - 1 - k = (k + 1) * q by rw [hq, mul_add, mul_one]; omega,
        Nat.mul_div_right _ (Nat.succ_pos k), hq]
      omega
    refine rejIndex_eq_some_iff.mpr ⟨?_, by omega⟩
    simpa [hlim] using Nat.le_sub_one_of_lt (WordRAM.readWord_lt ω pos w)

/-- When `w' ≤ w`, sampling from `[0, 2 ^ w' - 1]` at word size `w` accepts the first word. -/
theorem rejIndex_two_pow_sub_one {w w' : ℕ} (hw : w' ≤ w) (ω : ℕ → Bool) (pos : ℕ) :
    rejIndex w (2 ^ w' - 1) ω pos = some 0 :=
  rejIndex_eq_zero_of_dvd
    (by rw [Nat.sub_add_cancel Nat.one_le_two_pow]; exact Nat.pow_dvd_pow 2 hw) ω pos

/-- The try-`j` event with remainder `u` depends only on bits in `[pos, pos + (j + 1) * w)`. -/
theorem dependsOn_rejIndex_and_mod (w k pos j u : ℕ) :
    DependsOn (· ∈ {ω | rejIndex w k ω pos = some j ∧
        WordRAM.readWord ω (pos + j * w) w % (k + 1) = u})
      (Set.Ico pos (pos + (j + 1) * w)) := by
  intro ω₁ ω₂ heq
  have hw : ∀ i ≤ j,
      WordRAM.readWord ω₁ (pos + i * w) w = WordRAM.readWord ω₂ (pos + i * w) w :=
    fun i hi => WordRAM.readWord_congr fun m hm₁ hm₂ => heq m ⟨by omega,
      Nat.lt_of_lt_of_le (by rw [Nat.succ_mul]; omega)
        (Nat.add_le_add_left (Nat.mul_le_mul_right w (Nat.succ_le_succ hi)) pos)⟩
  simp only [Set.mem_ofPred_eq, rejIndex_eq_some_iff, hw j le_rfl]
  refine propext (and_congr (and_congr Iff.rfl ?_) Iff.rfl)
  exact forall₂_congr fun i hi => by rw [hw i hi.le]

/-- Uniformity and exponential try-count bound per outcome `u < k + 1`. -/
theorem tsum_coins_rejIndex_and_mod_and_pow {w k u : ℕ}
    (hk : k < 2 ^ w) (hu : u < k + 1) (pos : ℕ) :
    (∑' j : ℕ, WordRAM.coins {ω | rejIndex w k ω pos = some j ∧
        WordRAM.readWord ω (pos + j * w) w % (k + 1) = u}) = ((k + 1 : ℕ) : ENNReal)⁻¹ ∧
    (∑' j : ℕ, ((4 : ENNReal) / 3) ^ (j + 1) * WordRAM.coins {ω | rejIndex w k ω pos = some j ∧
        WordRAM.readWord ω (pos + j * w) w % (k + 1) = u}) ≤ 2 * ((k + 1 : ℕ) : ENNReal)⁻¹ := by
  set q : ℕ := (2 ^ w - 1 - k) / (k + 1) + 1
  set A : ℕ := rejLimit w k + 1
  set R : ℕ := 2 ^ w - A
  let E (j : ℕ) :=
    {ω | rejIndex w k ω pos = some j ∧ WordRAM.readWord ω (pos + j * w) w % (k + 1) = u}
  have hmul : A = q * (k + 1) := by simp only [A, rejLimit, q, add_mul, one_mul]; omega
  have hlt : rejLimit w k < 2 ^ w := rejLimit_lt hk
  have hqle : q * (k + 1) ≤ 2 ^ w := hmul ▸ hlt
  have hpred : ∀ p (P : ℕ → Prop) [DecidablePred P],
      WordRAM.coins {ω | P (WordRAM.readWord ω p w)} =
        ((((Finset.range (2 ^ w)).filter P).card / 2 ^ w : NNReal) : ENNReal) := fun p P _ => by
    change WordRAM.coins ((fun ω => WordRAM.readWord ω p w) ⁻¹' {x | P x}) = _
    rw [← Measure.map_apply (WordRAM.measurable_readWord p w) .of_discrete,
      WordRAM.coins_map_readWord, Measure.uniformOfFinset_apply]
    simp [ENNReal.coe_div]
  have hgt : ∀ p, WordRAM.coins {ω | rejLimit w k < WordRAM.readWord ω p w} =
      (((R : NNReal) / 2 ^ w : NNReal) : ENNReal) := fun p => by
    rw [hpred p (rejLimit w k < ·),
      show (Finset.range (2 ^ w)).filter (rejLimit w k < ·) = Finset.Ico A (2 ^ w) by
        ext x
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, A]
        omega,
      Nat.card_Ico]
  have hacc : ∀ p,
      WordRAM.coins {ω | WordRAM.readWord ω p w ≤ rejLimit w k ∧
        WordRAM.readWord ω p w % (k + 1) = u} =
        (((q : NNReal) / 2 ^ w : NNReal) : ENNReal) := fun p => by
    rw [hpred p (fun x => x ≤ rejLimit w k ∧ x % (k + 1) = u),
      show (Finset.range (2 ^ w)).filter (fun x => x ≤ rejLimit w k ∧ x % (k + 1) = u) =
          (Finset.range q).image (· * (k + 1) + u) by
        ext x
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
        refine ⟨fun ⟨_, hle, hm⟩ => ⟨x / (k + 1),
          Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega),
          by have := Nat.div_add_mod' x (k + 1); omega⟩, ?_⟩
        rintro ⟨m, hm, rfl⟩
        have := Nat.mul_le_mul_right (k + 1) hm
        rw [Nat.succ_mul] at this
        exact ⟨by omega, by omega, by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hu]⟩,
      Finset.card_image_of_injective _
        (fun _ _ h => Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k) (Nat.add_right_cancel h)),
      Finset.card_range]
  have hterm : ∀ j, WordRAM.coins (E j) =
      ((((R : NNReal) / 2 ^ w) ^ j * ((q : NNReal) / 2 ^ w) : NNReal) : ENNReal) := fun j => by
    let S (i : ℕ) : Set ℕ :=
      if i = j then {x | x ≤ rejLimit w k ∧ x % (k + 1) = u} else {x | rejLimit w k < x}
    have hset : E j =
        ⋂ i ∈ Finset.range (j + 1), (fun ω => WordRAM.readWord ω (pos + i * w) w) ⁻¹' S i := by
      ext ω
      simp only [E, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Finset.mem_range,
        rejIndex_eq_some_iff, S]
      refine ⟨fun ⟨⟨hle, hlt⟩, hm⟩ i hi => ?_, fun hall => ?_⟩
      · split_ifs with h
        · exact h ▸ ⟨hle, hm⟩
        · exact hlt i (by omega)
      · have hj : WordRAM.readWord ω (pos + j * w) w ≤ rejLimit w k ∧
            WordRAM.readWord ω (pos + j * w) w % (k + 1) = u := by simpa using hall j (by omega)
        exact ⟨⟨hj.1, fun i hi => by simpa [Nat.ne_of_lt hi] using hall i (by omega)⟩, hj.2⟩
    rw [hset,
      (WordRAM.iIndepFun_readWord_blocks pos w).measure_inter_preimage_eq_mul _
        (fun _ _ => .of_discrete),
      Finset.prod_range_succ,
      Finset.prod_congr rfl fun i hi => by
        simpa [S, Nat.ne_of_lt (Finset.mem_range.mp hi)] using hgt (pos + i * w),
      Finset.prod_const, Finset.card_range]
    simpa [S, ENNReal.coe_mul, ENNReal.coe_pow] using congrArg (_ * ·) (hacc (pos + j * w))
  have hsum : ∀ (c : NNReal), c * (R : NNReal) < 2 ^ w →
      (∑' j : ℕ, (c : ENNReal) ^ j * WordRAM.coins (E j)) =
      ((((2 ^ w : NNReal) - c * R)⁻¹ * A : NNReal) : ENNReal) *
        ((k + 1 : ℕ) : ENNReal)⁻¹ := fun c hc => by
    simp_rw [hterm, ← ENNReal.coe_pow, ← ENNReal.coe_mul, ← mul_assoc, ← mul_pow,
      ENNReal.coe_mul, ENNReal.coe_pow]
    have h1 : (1 : NNReal) - c * (R / 2 ^ w) ≠ 0 :=
      (tsub_pos_of_lt (by rw [← mul_div_assoc]; exact (div_lt_one (by positivity)).mpr hc)).ne'
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ← ENNReal.coe_one, ← ENNReal.coe_sub,
      ← ENNReal.coe_inv h1, ← ENNReal.coe_mul,
      show ((k + 1 : ℕ) : ENNReal)⁻¹ = ↑(((k + 1 : ℕ) : NNReal)⁻¹) by simp, ← ENNReal.coe_mul]
    congr 1
    have : (2 ^ w : NNReal) - c * R ≠ 0 := (tsub_pos_of_lt hc).ne'
    rw [show (1 : NNReal) - c * (R / 2 ^ w) = (2 ^ w - c * R) / 2 ^ w by
      rw [← mul_div_assoc, NNReal.sub_div, div_self (by positivity)], hmul]
    push_cast
    field_simp
  refine ⟨?_, ?_⟩
  · have h1 := hsum 1 (by rw [one_mul]; exact_mod_cast (by omega : R < 2 ^ w))
    have hsub : (2 ^ w : NNReal) - R = A :=
      tsub_eq_of_eq_add (by exact_mod_cast (Nat.add_sub_of_le hlt).symm)
    simpa [hsub, inv_mul_cancel₀ (by positivity : (A : NNReal) ≠ 0)] using h1
  · have hhalf : 2 ^ w ≤ 2 * A := by
      have := Nat.div_add_mod' (2 ^ w - 1 - k) (k + 1)
      have := Nat.mod_lt (2 ^ w - 1 - k) (by omega : 0 < k + 1)
      simp only [A, rejLimit]
      omega
    have hc : ((4 : NNReal) / 3) * R < 2 ^ w := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by norm_num)]
      exact_mod_cast (by omega : 4 * R < 2 ^ w * 3)
    simp_rw [pow_succ', mul_assoc, ENNReal.tsum_mul_left]
    rw [show ((4 : ENNReal) / 3) = ↑((4 : NNReal) / 3) by rw [ENNReal.coe_div (by norm_num)]; simp,
      show ∑' j, ↑((4 : NNReal) / 3) ^ j * WordRAM.coins (E j) = _ from hsum (4 / 3) hc,
      ← mul_assoc, ← ENNReal.coe_mul]
    refine mul_le_mul_left (ENNReal.coe_le_coe.mpr ?_) _
    rw [mul_left_comm, inv_mul_le_iff₀ (tsub_pos_of_lt hc), tsub_mul,
      le_tsub_iff_left (by gcongr), div_mul_eq_mul_div, div_mul_eq_mul_div,
      div_mul_eq_mul_div, ← add_div, div_le_iff₀ (by norm_num)]
    exact_mod_cast (by omega : 4 * R * 2 + 4 * A ≤ 2 ^ w * 2 * 3)

end WordRAMCslib
