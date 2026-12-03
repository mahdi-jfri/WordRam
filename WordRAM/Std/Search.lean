module

public import WordRAM.Sep.Tactic
public import WordRAM.Syntax
public import WordRAM.Cost.Dominated
public import WordRAM.Sep.CostSpec
public import WordRAM.Module
public import Mathlib.Data.Nat.Log

/-!
# Search in a list in memory

* `find (a, n, key)`: linear search; the first index of `key`, or `n`. Cost `O(n + 1)`.
* `lowerBound (a, n, key)`: binary search in a sorted list (`List.Pairwise (· ≤ ·)`, the form
  that the sorts of `WordRAM/Std/Sort.lean` give); the first index whose value is at least
  `key`. Cost `O(Nat.log 2 n + 1)`: the credits of the loop are `24 * Nat.clog 2 (d + 1)` for a
  range of length `d`, and each turn at least halves `d` (`clog_half`).

The module `searchMod` holds the bodies by name.
-/

@[expose] public section

open WordRAM.Sep

namespace WordRAM.Std

/-! ### Linear search -/

wram_def find (a, n, key) {
  for i in 0 .. n {
    if mem[a + i] == key { return i }
  }
  return n
}

/-- `find` returns the first index of `key` in the list `xs` at `a`, or `xs.length` if `key` is
not in `xs`. -/
def findSpec (w : ℕ) : Spec (List ℕ × ℕ) where
  pre := fun (xs, key) args => ⨆ a : ℕ, ⌜args = [a, xs.length, key] ∧ 1 < 2 ^ w⌝ *
    Assn.list a xs
  post := fun (xs, key) args v => ⨆ a : ℕ, ⌜args = [a, xs.length, key] ∧ v ≤ xs.length ∧
    (∀ j < v, xs.getD j 0 ≠ key) ∧ (v < xs.length → xs.getD v 0 = key)⌝ * Assn.list a xs

theorem find_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some find) :
    Meets w p f ((findSpec w).withCost fun x _ => 20 * x.1.length + 20) := by
  sep_enter ⟨xs, key⟩
  sep_for fun i => ⟨[a, xs.length, key, i], i ≤ xs.length ∧ ∀ j < i, xs.getD j 0 ≠ key,
    10 * (xs.length - i) + 4, [Assn.list a xs]⟩
  · have hg : xs.getD i 0 = xs[i] := List.getD_eq_getElem _ _ hhi
    sep_run
    intro j hj
    rcases Nat.lt_or_ge j i with hj' | hj'
    · exact hinv_1 j hj'
    · rw [show j = i by wr_omega, hg]; exact hcond
  · sep_run

theorem find_meetsO {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some find) :
    MeetsO w p f (findSpec w) fun x _ => x.1.length + 1 :=
  MeetsO.of_meets (find_meets hp) (by wram_dominated)

/-! ### Binary search -/

wram_def lowerBound (a, n, key) {
  lo := 0
  hi := n
  while lo < hi {
    mid := lo + (hi - lo) / 2
    if mem[a + mid] < key { lo := mid + 1 } else { hi := mid }
  }
  return lo
}

/-- A step of binary search lowers `Nat.clog 2 (d + 1)` by one, for the length `d` of the
range. -/
theorem clog_half {d d' : ℕ} (hd : 1 ≤ d) (h : d' ≤ d / 2) :
    Nat.clog 2 (d' + 1) + 1 ≤ Nat.clog 2 (d + 1) := by
  rw [Nat.clog_of_two_le (by norm_num) (by wr_omega : 2 ≤ d + 1)]
  exact Nat.add_le_add_right (Nat.clog_mono_right 2 (by wr_omega)) 1

/-- In a sorted list, a later entry is at least as large. -/
theorem getD_le_getD_of_sorted {xs : List ℕ} (h : xs.Pairwise (· ≤ ·)) {i j : ℕ} (hij : i ≤ j)
    (hj : j < xs.length) : xs.getD i 0 ≤ xs.getD j 0 := by
  rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ hj]
  rcases Nat.lt_or_ge i j with hlt | hge
  · exact List.pairwise_iff_getElem.1 h i j (by wr_omega) hj hlt
  · simp [show i = j by wr_omega]

/-- `lowerBound` returns the first index of the sorted list `xs` whose value is at least `key`
(or `xs.length`). -/
def lowerBoundSpec (w : ℕ) : Spec (List ℕ × ℕ) where
  pre := fun (xs, key) args => ⨆ a : ℕ, ⌜args = [a, xs.length, key] ∧
    xs.Pairwise (· ≤ ·) ∧ 2 < 2 ^ w⌝ * Assn.list a xs
  post := fun (xs, key) args v => ⨆ a : ℕ, ⌜args = [a, xs.length, key] ∧ v ≤ xs.length ∧
    (∀ j < v, xs.getD j 0 < key) ∧ (∀ j, v ≤ j → j < xs.length → key ≤ xs.getD j 0)⌝ *
      Assn.list a xs

theorem lowerBound_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some lowerBound) :
    Meets w p f ((lowerBoundSpec w).withCost fun x _ => 24 * Nat.clog 2 (x.1.length + 1) + 20) := by
  sep_enter ⟨xs, key⟩
  sep_run
  sep_while (fun q : ℕ × ℕ × ℕ => (⟨[a, xs.length, key, q.1, q.2.1, q.2.2],
      q.1 ≤ q.2.1 ∧ q.2.1 ≤ xs.length ∧ (∀ j < q.1, xs.getD j 0 < key) ∧
        (∀ j, q.2.1 ≤ j → j < xs.length → key ≤ xs.getD j 0),
      24 * Nat.clog 2 (q.2.1 - q.1 + 1) + 6, [Assn.list a xs]⟩ : SInv))
    (fun q => q.2.1 - q.1) with ⟨lo, hi, mid⟩
  · sep_run
    · have := clog_half (d := hi - lo) (d' := hi - (mid_1 + 1)) (by wr_omega) (by wr_omega)
      wr_omega
    · intro j hj
      rcases Nat.lt_or_ge j lo with hl | hl
      · exact hinv_2 j hl
      · refine lt_of_le_of_lt (getD_le_getD_of_sorted h (by wr_omega : j ≤ mid_1) (by wr_omega)) ?_
        rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact hcond_1
    · have := clog_half (d := hi - lo) (d' := mid_1 - lo) (by wr_omega) (by wr_omega)
      wr_omega
    · intro j hj hjn
      refine le_trans ?_ (getD_le_getD_of_sorted h hj hjn)
      rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact hcond_1
  · sep_run
    exact fun j hj hjn => hinv_3 j (by wr_omega) hjn
  · simp only [Nat.sub_zero]
    wr_omega

theorem clog_succ_le_log_add_one (n : ℕ) : Nat.clog 2 (n + 1) ≤ Nat.log 2 n + 1 :=
  (Nat.clog_le_iff_le_pow (by norm_num)).2 (Nat.lt_pow_succ_log_self (by norm_num) n)

theorem lowerBound_meetsO {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some lowerBound) :
    MeetsO w p f (lowerBoundSpec w) fun x _ => Nat.log 2 x.1.length + 1 := by
  refine MeetsO.of_meets (lowerBound_meets hp) ⟨44, fun xa => ?_⟩
  have := clog_succ_le_log_add_one xa.1.1.length
  dsimp only
  wr_omega

/-! ### The module -/

/-- The procedures of this file, by name. Neither calls another procedure. -/
def searchMod : Module String := ⟨[("find", fun _ => find), ("lowerBound", fun _ => lowerBound)]⟩

/-- Both procedures of `searchMod` meet their specifications, with a cost up to a constant, in
every program that places the module. -/
theorem searchMod_meetsO {w : ℕ} {p : Program} {idx : String → ℕ} (hp : searchMod.Placed p idx) :
    MeetsO w p (idx "find") (findSpec w) (fun x _ => x.1.length + 1) ∧
    MeetsO w p (idx "lowerBound") (lowerBoundSpec w) (fun x _ => Nat.log 2 x.1.length + 1) :=
  ⟨find_meetsO (hp.get (n := "find") (b := fun _ => find) (by simp [searchMod])),
    lowerBound_meetsO (hp.get (n := "lowerBound") (b := fun _ => lowerBound)
      (by simp [searchMod]))⟩

end WordRAM.Std
