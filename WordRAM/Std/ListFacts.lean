module

public import Mathlib.Data.List.Basic
public import Mathlib.Data.List.TakeDrop
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Facts about lists for the standard procedures

A loop that writes a new list `P` over an old list `Y` from left to right holds
`P.take i ++ Y.drop i` after `i` turns. The store of turn `i` is `set_take_append_drop`, and the
end of the loop is `take_append_drop_eq`.
-/

@[expose] public section

namespace WordRAM.Std

variable {α : Type*}

/-- The store of turn `i` of a loop that writes `P` over `Y`. -/
theorem set_take_append_drop {P Y : List α} {i : ℕ} (hi : i < P.length)
    (hy : P.length ≤ Y.length) {v : α} (hv : P[i] = v) :
    (P.take i ++ Y.drop i).set i v = P.take (i + 1) ++ Y.drop (i + 1) := by
  have hi' : i < Y.length := by omega
  rw [List.set_append_right _ _ (by simp; omega), List.length_take, Nat.min_eq_left (Nat.le_of_lt hi),
    Nat.sub_self, List.drop_eq_getElem_cons hi', List.set_cons_zero, List.take_add_one,
    List.getElem?_eq_getElem hi, hv, List.append_assoc]
  rfl

/-- The end of a loop that writes `P` over `Y`. -/
theorem take_append_drop_eq {P Y : List α} {n : ℕ} (hn : P.length ≤ n) (hy : Y.length ≤ n) :
    P.take n ++ Y.drop n = P := by
  rw [List.take_of_length_le hn, List.drop_of_length_le hy, List.append_nil]

/-- The store of turn `t` of a loop that writes `P` over `Y` from index `k` on. -/
theorem set_offset {P Y : List α} {k t : ℕ} (ht : t < P.length) (hy : k + P.length ≤ Y.length)
    {v : α} (hv : P[t] = v) :
    (Y.take k ++ (P.take t ++ Y.drop (k + t))).set (k + t) v =
      Y.take k ++ (P.take (t + 1) ++ Y.drop (k + (t + 1))) := by
  rw [List.set_append_right _ _ (by simp; omega)]
  simp only [List.length_take, Nat.min_eq_left (show k ≤ Y.length by omega),
    Nat.add_sub_cancel_left]
  rw [← List.drop_drop, ← List.drop_drop, set_take_append_drop ht (by simp; omega) hv]

end WordRAM.Std

namespace WordRAM.Std

/-- A prefix has a smaller sum. -/
theorem sum_take_le (xs : List ℕ) (k : ℕ) : (xs.take k).sum ≤ xs.sum := by
  have := List.sum_take_add_sum_drop xs k
  omega

end WordRAM.Std

namespace WordRAM.Std

variable {α : Type*}

/-- In a loop that writes `P` over `Y`, cell `i` still holds `Y[i]` at turn `i`. -/
theorem getElem_take_append_drop {P Y : List α} {i : ℕ} (hi : i < P.length)
    (hy : Y.length = P.length) (h : i < (P.take i ++ Y.drop i).length) :
    (P.take i ++ Y.drop i)[i] = Y[i]'(hy ▸ hi) := by
  rw [List.getElem_append_right (by simp; omega)]
  simp [Nat.min_eq_left (Nat.le_of_lt hi)]

end WordRAM.Std
