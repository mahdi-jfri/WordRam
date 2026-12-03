module

public import WordRAM.Sep.Tactic
public import WordRAM.Syntax
public import WordRAM.Cost.Dominated
public import WordRAM.Sep.CostSpec
public import WordRAM.Module
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Nat.Log

/-!
# Bit length and binary logarithms of a word

* `bitLength (x)` returns `Nat.size x`, the number of bits of `x`, by shifting `x` right until
  it is `0`. It costs `O(Nat.size x + 1)` steps, so at most `O(w)`.
* `log2 (x)` returns `Nat.log 2 x`, and `clog2 (x)` returns `Nat.clog 2 x`; each makes one call
  of `bitLength` (`Nat.log 2 x = Nat.size x - 1` and `Nat.clog 2 x = Nat.size (x - 1)`). A loop
  that doubles `p` until `x ≤ p` is not used for `clog2`: `p + p` is not a word when
  `x > 2 ^ (w - 1)`.

The cost of a caller is stated for any cost `T` of its callee (`log2_meets`), so it holds for the
explicit cost and for the cost up to a constant (`log2_meetsO`). The module `bitsMod` holds the
bodies by name.
-/

@[expose] public section

open WordRAM.Sep

namespace WordRAM.Std

/-! ### Facts about the bit length -/

/-- Shifting a positive number right by one bit drops one bit. -/
theorem size_shiftRight_one {y : ℕ} (hy : 0 < y) : Nat.size (y >>> 1) + 1 = Nat.size y := by
  rw [Nat.shiftRight_eq_div_pow, pow_one]
  have hs : 0 < Nat.size y := Nat.size_pos.2 hy
  have h₁ : y < 2 ^ Nat.size y := Nat.lt_size_self y
  have h₂ : 2 ^ (Nat.size y - 1) ≤ y := Nat.lt_size.1 (by wr_omega)
  refine le_antisymm ?_ ?_
  · have : y / 2 < 2 ^ (Nat.size y - 1) := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num), ← pow_succ, Nat.sub_add_cancel hs]; exact h₁
    have := Nat.size_le.2 this
    wr_omega
  · rcases Nat.lt_or_ge (Nat.size y) 2 with hlt | hge
    · wr_omega
    · have : 2 ^ (Nat.size y - 2) ≤ y / 2 := by
        rw [Nat.le_div_iff_mul_le (by norm_num), ← pow_succ,
          show Nat.size y - 2 + 1 = Nat.size y - 1 by wr_omega]
        exact h₂
      have := Nat.lt_size.2 this
      wr_omega

/-- `Nat.log 2` is the bit length less one. -/
theorem log_two_eq_size_sub_one (x : ℕ) : Nat.log 2 x = Nat.size x - 1 := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · have hs : 0 < Nat.size x := Nat.size_pos.2 hx
    refine (Nat.log_eq_iff (Or.inr ⟨by norm_num, by wr_omega⟩)).2 ⟨Nat.lt_size.1 (by wr_omega), ?_⟩
    rw [Nat.sub_add_cancel hs]
    exact Nat.lt_size_self x

/-- `Nat.clog 2 x` is the bit length of `x - 1`. -/
theorem clog_two_eq_size_sub_one (x : ℕ) : Nat.clog 2 x = Nat.size (x - 1) := by
  refine le_antisymm ((Nat.clog_le_iff_le_pow (by norm_num)).2 ?_) (Nat.size_le.2 ?_)
  · have := Nat.lt_size_self (x - 1)
    wr_omega
  · have h₁ := (Nat.clog_le_iff_le_pow (b := 2) (by norm_num) (x := x)).1 le_rfl
    have h₂ := Nat.two_pow_pos (Nat.clog 2 x)
    wr_omega

/-! ### `bitLength` -/

wram_def bitLength (x) {
  k := 0
  while x {
    x := x >>> 1
    k := k + 1
  }
  return k
}

/-- `bitLength` returns the number of bits of `x`, `Nat.size x`. -/
def bitLengthSpec (w : ℕ) : Spec ℕ where
  pre x args := ⌜args = [x] ∧ 1 < 2 ^ w⌝
  post x args v := ⌜args = [x] ∧ v = Nat.size x⌝

theorem bitLength_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some bitLength) :
    Meets w p f ((bitLengthSpec w).withCost fun x _ => 12 * Nat.size x + 10) := by
  sep_enter x
  sep_words
  have hsw : Nat.size x ≤ w := Nat.size_le.2 hwords
  have hw : w < 2 ^ w := Nat.lt_two_pow_self
  sep_run
  sep_while (fun q : ℕ × ℕ => (⟨[q.1, q.2], q.2 + Nat.size q.1 = Nat.size x,
      12 * Nat.size q.1 + 5, []⟩ : SInv)) (fun q => q.1) from (x, 0) with ⟨y, k⟩
  · have hy := size_shiftRight_one (Nat.pos_of_ne_zero hcond)
    sep_run
  · simp only [Nat.size_zero, Nat.add_zero] at hinv
    sep_run

theorem bitLength_meetsO {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some bitLength) :
    MeetsO w p f (bitLengthSpec w) fun x _ => Nat.size x + 1 :=
  MeetsO.of_meets (bitLength_meets hp) (by wram_dominated)

/-! ### `log2` and `clog2` -/

wram_def log2 (bl : ℕ) (x) {
  r := bl(x)
  return r - 1
}

/-- `log2` returns `Nat.log 2 x` (which is `0` at `0`). -/
def log2Spec (w : ℕ) : Spec ℕ where
  pre x args := ⌜args = [x] ∧ 1 < 2 ^ w⌝
  post x args v := ⌜args = [x] ∧ v = Nat.log 2 x⌝

/-- `log2` costs what its call of `bitLength` costs, plus `7`. -/
theorem log2_meets {w : ℕ} {p : Program} {f bl : ℕ} {T : ℕ → ℕ}
    (hp : p.procs[f]? = some (log2 bl))
    (hbl : Meets w p bl ((bitLengthSpec w).withCost fun x _ => T x)) :
    Meets w p f ((log2Spec w).withCost fun x _ => T x + 7) := by
  sep_enter x
  sep_run
  rw [log_two_eq_size_sub_one]

theorem log2_meetsO {w : ℕ} {p : Program} {f bl : ℕ} (hp : p.procs[f]? = some (log2 bl))
    (hbl : MeetsO w p bl (bitLengthSpec w) fun x _ => Nat.size x + 1) :
    MeetsO w p f (log2Spec w) fun x _ => Nat.size x + 1 :=
  MeetsO.of_callee hbl fun K hK => ⟨_, log2_meets hp hK, by wram_dominated⟩

wram_def clog2 (bl : ℕ) (x) {
  r := bl(x - 1)
  return r
}

/-- `clog2` returns `Nat.clog 2 x`, the least `k` with `x ≤ 2 ^ k`. -/
def clog2Spec (w : ℕ) : Spec ℕ where
  pre x args := ⌜args = [x] ∧ 1 < 2 ^ w⌝
  post x args v := ⌜args = [x] ∧ v = Nat.clog 2 x⌝

/-- `clog2` costs what its call of `bitLength` on `x - 1` costs, plus `9`. -/
theorem clog2_meets {w : ℕ} {p : Program} {f bl : ℕ} {T : ℕ → ℕ}
    (hp : p.procs[f]? = some (clog2 bl))
    (hbl : Meets w p bl ((bitLengthSpec w).withCost fun x _ => T x)) :
    Meets w p f ((clog2Spec w).withCost fun x _ => T (x - 1) + 9) := by
  sep_enter x
  sep_run
  rw [hr, clog_two_eq_size_sub_one]

theorem clog2_meetsO {w : ℕ} {p : Program} {f bl : ℕ} (hp : p.procs[f]? = some (clog2 bl))
    (hbl : MeetsO w p bl (bitLengthSpec w) fun x _ => Nat.size x + 1) :
    MeetsO w p f (clog2Spec w) fun x _ => Nat.size x + 1 := by
  refine MeetsO.of_callee hbl fun K hK => ⟨_, clog2_meets hp hK, K + 9, fun xa => ?_⟩
  have := Nat.size_le_size (Nat.sub_le xa.1 1)
  dsimp only
  wr_nlinarith

/-! ### The module -/

/-- The procedures of this file, by name. `log2` and `clog2` call `bitLength`. -/
def bitsMod : Module String := ⟨[("bitLength", fun _ => bitLength),
  ("log2", fun idx => log2 (idx "bitLength")), ("clog2", fun idx => clog2 (idx "bitLength"))]⟩

/-- Every procedure of `bitsMod` meets its specification, with a cost up to a constant, in every
program that places the module. -/
theorem bitsMod_meetsO {w : ℕ} {p : Program} {idx : String → ℕ} (hp : bitsMod.Placed p idx) :
    MeetsO w p (idx "bitLength") (bitLengthSpec w) (fun x _ => Nat.size x + 1) ∧
    MeetsO w p (idx "log2") (log2Spec w) (fun x _ => Nat.size x + 1) ∧
    MeetsO w p (idx "clog2") (clog2Spec w) (fun x _ => Nat.size x + 1) := by
  have hb := bitLength_meetsO (w := w) (hp.get (n := "bitLength") (b := fun _ => bitLength)
    (by simp [bitsMod]))
  exact ⟨hb, log2_meetsO (hp.get (n := "log2") (b := fun idx => log2 (idx "bitLength"))
    (by simp [bitsMod])) hb, clog2_meetsO (hp.get (n := "clog2")
    (b := fun idx => clog2 (idx "bitLength")) (by simp [bitsMod])) hb⟩

end WordRAM.Std
