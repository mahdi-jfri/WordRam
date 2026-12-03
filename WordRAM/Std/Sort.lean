module

public import WordRAM.Std.Array
public import WordRAM.Std.ListFacts
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.List.Destutter

/-!
# Sorting a list in memory

* `merge (a, n₁, b, n₂, d)`: merges two lists into a third one, as `List.merge` does (on a tie,
  the element of the first list comes first). Cost `O(n₁ + n₂ + 1)`.
* `msort (a, t, n)`: a recursive merge sort of the list at `a`, with a buffer of `n` cells at
  `t`. It splits at `n - n / 2`, the split of Lean's own `List.mergeSort`, so its result is
  exactly `xs.mergeSort` (`List.mergeSort_append`). That list is sorted and a permutation of
  `xs` (`mergeSort_sorted_perm`), and the sort is stable (`List.sublist_mergeSort`). Cost
  `O(n * Nat.clog 2 n + n + 1)`: `msortCost` satisfies the recursion of the two halves, the
  merge and the copy back (`msortCost_step`). The proof is by induction on the length
  (`meets_of_below` of `WordRAM/Sep/Spec.lean`).
* `sort (a, n, h)`: takes the buffer from the tank at the heap pointer `h`, calls `msort`, and
  returns `h + n`. `sortedSpec` states its post without `List.mergeSort`: the list becomes a
  sorted permutation of the input (`sort_meetsO_sorted`).
* `dedup (a, n)`: removes adjacent repeats in place (`List.destutter (· ≠ ·)`); on a sorted list
  these are its distinct values (`destutter_of_sorted`). Cost `O(n + 1)`.

The module `sortMod` holds the bodies by name; `msort` calls `copy` of `arrayMod`.
-/

@[expose] public section

open WordRAM.Sep

namespace WordRAM.Std

/-! ### Facts about `List.merge` -/

section MergeFacts

variable {α : Type*}

theorem drop_eq_cons_iff' {L rest : List α} {k : ℕ} {x : α} (h : L.drop k = x :: rest) :
    ∃ hk : k < L.length, L[k] = x ∧ L.drop (k + 1) = rest := by
  have hk : k < L.length := by
    by_contra hk; rw [List.drop_of_length_le (by wr_omega)] at h; cases h
  rw [List.drop_eq_getElem_cons hk] at h
  obtain ⟨h₁, h₂⟩ := List.cons.inj h
  exact ⟨hk, h₁, h₂⟩

/-- A step of a merge that takes the next element of the left list: it is the first one left
there, and the right list is empty or its next element is not smaller. -/
theorem merge_step_left {xs ys : List α} {le : α → α → Bool} {i j : ℕ}
    (hM : (xs.merge ys le).drop (i + j) = (xs.drop i).merge (ys.drop j) le)
    (hi : i < xs.length) (hle : ∀ hj : j < ys.length, le xs[i] ys[j]) :
    ∃ hk : i + j < (xs.merge ys le).length, (xs.merge ys le)[i + j] = xs[i] ∧
      (xs.merge ys le).drop (i + 1 + j) = (xs.drop (i + 1)).merge (ys.drop j) le := by
  rw [List.drop_eq_getElem_cons hi] at hM
  rcases Nat.lt_or_ge j ys.length with hj | hj
  · rw [List.drop_eq_getElem_cons hj, List.cons_merge_cons_pos _ _ _ (hle hj),
      ← List.drop_eq_getElem_cons hj] at hM
    obtain ⟨hk, h₁, h₂⟩ := drop_eq_cons_iff' hM
    exact ⟨hk, h₁, by rw [show i + 1 + j = i + j + 1 by wr_omega]; exact h₂⟩
  · rw [List.drop_of_length_le hj, List.merge_right] at hM
    obtain ⟨hk, h₁, h₂⟩ := drop_eq_cons_iff' hM
    refine ⟨hk, h₁, ?_⟩
    rw [show i + 1 + j = i + j + 1 by wr_omega, h₂, List.drop_of_length_le hj, List.merge_right]

/-- A step of a merge that takes the next element of the right list. -/
theorem merge_step_right {xs ys : List α} {le : α → α → Bool} {i j : ℕ}
    (hM : (xs.merge ys le).drop (i + j) = (xs.drop i).merge (ys.drop j) le)
    (hj : j < ys.length) (hlt : ∀ hi : i < xs.length, ¬ le xs[i] ys[j]) :
    ∃ hk : i + j < (xs.merge ys le).length, (xs.merge ys le)[i + j] = ys[j] ∧
      (xs.merge ys le).drop (i + (j + 1)) = (xs.drop i).merge (ys.drop (j + 1)) le := by
  rw [List.drop_eq_getElem_cons hj] at hM
  rcases Nat.lt_or_ge i xs.length with hi | hi
  · rw [List.drop_eq_getElem_cons hi, List.cons_merge_cons_neg _ _ _ (hlt hi),
      ← List.drop_eq_getElem_cons hi] at hM
    obtain ⟨hk, h₁, h₂⟩ := drop_eq_cons_iff' hM
    exact ⟨hk, h₁, by rw [← Nat.add_assoc]; exact h₂⟩
  · rw [List.drop_of_length_le hi, List.nil_merge] at hM
    obtain ⟨hk, h₁, h₂⟩ := drop_eq_cons_iff' hM
    refine ⟨hk, h₁, ?_⟩
    rw [← Nat.add_assoc, h₂, List.drop_of_length_le hi, List.nil_merge]

/-- The store of a step that takes from the left list, in a loop that writes the merge over `zs`. -/
theorem merge_set_left {xs ys zs : List α} {le : α → α → Bool} {i j : ℕ}
    (hM : (xs.merge ys le).drop (i + j) = (xs.drop i).merge (ys.drop j) le)
    (hi : i < xs.length) (hle : ∀ hj : j < ys.length, le xs[i] ys[j])
    (hz : (xs.merge ys le).length ≤ zs.length) :
    ((xs.merge ys le).take (i + j) ++ zs.drop (i + j)).set (i + j) xs[i] =
      (xs.merge ys le).take (i + 1 + j) ++ zs.drop (i + 1 + j) := by
  obtain ⟨hk, hv, -⟩ := merge_step_left hM hi hle
  rw [set_take_append_drop hk hz hv, show i + 1 + j = i + j + 1 by wr_omega]

/-- The store of a step that takes from the right list. -/
theorem merge_set_right {xs ys zs : List α} {le : α → α → Bool} {i j : ℕ}
    (hM : (xs.merge ys le).drop (i + j) = (xs.drop i).merge (ys.drop j) le)
    (hj : j < ys.length) (hlt : ∀ hi : i < xs.length, ¬ le xs[i] ys[j])
    (hz : (xs.merge ys le).length ≤ zs.length) :
    ((xs.merge ys le).take (i + j) ++ zs.drop (i + j)).set (i + j) ys[j] =
      (xs.merge ys le).take (i + (j + 1)) ++ zs.drop (i + (j + 1)) := by
  obtain ⟨hk, hv, -⟩ := merge_step_right hM hj hlt
  rw [set_take_append_drop hk hz hv, Nat.add_assoc]

end MergeFacts

/-! ### Merging two lists -/

wram_def merge (a, n1, b, n2, d) {
  i := 0
  j := 0
  k := 0
  while k < n1 + n2 {
    if i < n1 {
      if j < n2 {
        if mem[b + j] < mem[a + i] {
          mem[d + k] := mem[b + j]
          j := j + 1
        } else {
          mem[d + k] := mem[a + i]
          i := i + 1
        }
      } else {
        mem[d + k] := mem[a + i]
        i := i + 1
      }
    } else {
      mem[d + k] := mem[b + j]
      j := j + 1
    }
    k := k + 1
  }
  return 0
}

/-- `merge` merges the list `xs` at `a` and the list `ys` at `b` into the list `zs` at `d` (which
it overwrites). On a tie it takes the element of `xs` first, as `List.merge` does. -/
def mergeSpec (w : ℕ) : Spec (List ℕ × List ℕ × List ℕ) where
  pre := fun (xs, ys, zs) args => ⨆ (a : ℕ) (b : ℕ) (d : ℕ),
    ⌜args = [a, xs.length, b, ys.length, d] ∧ zs.length = xs.length + ys.length ∧
      xs.length + ys.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list a xs * Assn.list b ys * Assn.list d zs
  post := fun (xs, ys, _) args v => ⨆ (a : ℕ) (b : ℕ) (d : ℕ),
    ⌜args = [a, xs.length, b, ys.length, d] ∧ v = 0⌝ *
      Assn.list a xs * Assn.list b ys * Assn.list d (xs.merge ys)

theorem merge_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some merge) :
    Meets w p f ((mergeSpec w).withCost fun x _ => 43 * (x.1.length + x.2.1.length) + 20) := by
  sep_enter ⟨xs, ys, zs⟩
  have hM : (xs.merge ys).length = xs.length + ys.length := List.length_merge ..
  sep_run
  sep_while (fun q : ℕ × ℕ => (⟨[a, xs.length, b, ys.length, d, q.1, q.2, q.1 + q.2],
      q.1 ≤ xs.length ∧ q.2 ≤ ys.length ∧
        (xs.merge ys).drop (q.1 + q.2) = (xs.drop q.1).merge (ys.drop q.2),
      43 * (xs.length + ys.length - (q.1 + q.2)) + 8,
      [Assn.list a xs, Assn.list b ys,
        Assn.list d ((xs.merge ys).take (q.1 + q.2) ++ zs.drop (q.1 + q.2))]⟩ : SInv))
    (fun q => xs.length + ys.length - (q.1 + q.2)) from (0, 0) with ⟨i, j⟩
  · sep_run
    · exact merge_set_right hinv_2 hcond_2 (fun _ => by simp; wr_omega) (by wr_omega)
    · exact (merge_step_right hinv_2 hcond_2 fun _ => by simp; wr_omega).2.2
    · exact merge_set_left hinv_2 hcond_1 (fun _ => by simpa using hcond_3) (by wr_omega)
    · exact (merge_step_left hinv_2 hcond_1 fun _ => by simpa using hcond_3).2.2
    · exact merge_set_left hinv_2 hcond_1 (fun _ => by wr_omega) (by wr_omega)
    · exact (merge_step_left hinv_2 hcond_1 fun _ => by wr_omega).2.2
    · exact merge_set_right hinv_2 (by wr_omega) (fun _ => by wr_omega) (by wr_omega)
    · exact (merge_step_right hinv_2 (by wr_omega) fun _ => by wr_omega).2.2
  · sep_run
    exact take_append_drop_eq (by wr_omega) (by wr_omega)

theorem merge_meetsO {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some merge) :
    MeetsO w p f (mergeSpec w) fun x _ => x.1.length + x.2.1.length + 1 :=
  MeetsO.of_meets (merge_meets hp) (by wram_dominated)

/-! ### Merge sort -/

wram_def msort (mg cp ms : ℕ) (a, t, n) {
  if n < 2 { return 0 }
  m := n - n / 2
  r := ms(a, t, m)
  r := ms(a + m, t + m, n - m)
  r := mg(a, m, a + m, n - m, t)
  r := cp(t, a, n)
  return 0
}

/-- `msort` sorts the list `xs` at `a` in place, with a buffer `bs` of the same length at `t`.
The result is Lean's stable sort `List.mergeSort`; the buffer ends with some contents. -/
def msortSpec (w : ℕ) : Spec (List ℕ × List ℕ) where
  pre := fun (xs, bs) args => ⨆ (a : ℕ) (t : ℕ),
    ⌜args = [a, t, xs.length] ∧ bs.length = xs.length ∧ 2 < 2 ^ w⌝ *
      Assn.list a xs * Assn.list t bs
  post := fun (xs, _) args v => ⨆ (a : ℕ) (t : ℕ) (bs : List ℕ),
    ⌜args = [a, t, xs.length] ∧ v = 0 ∧ bs.length = xs.length⌝ *
      Assn.list a xs.mergeSort * Assn.list t bs

/-- A list at `a` is its first `h` cells and the rest. -/
theorem list_split (a : ℕ) {xs : List ℕ} {h : ℕ} (hh : h ≤ xs.length) :
    Assn.list a xs = Assn.list a (xs.take h) * Assn.list (a + h) (xs.drop h) := by
  conv_lhs => rw [← List.take_append_drop h xs]
  rw [Assn.list_append, List.length_take, Nat.min_eq_left hh]

/-- Two lists side by side are one list. -/
theorem list_join (a : ℕ) {xs ys : List ℕ} {h : ℕ} (hh : xs.length = h) :
    Assn.list a xs * Assn.list (a + h) ys = Assn.list a (xs ++ ys) := by
  rw [Assn.list_append, hh]

/-- The cost of `msort` for the costs `Km * (n + 1)` of `merge` and `Kc * (n + 1)` of `copy`. -/
def msortCost (Km Kc n : ℕ) : ℕ := (3 * (Km + Kc) + 50) * (n * Nat.clog 2 n + 2 * n + 1)

theorem le_msortCost (Km Kc n : ℕ) : 40 ≤ msortCost Km Kc n := by
  unfold msortCost
  exact le_trans (by wr_omega) (Nat.le_mul_of_pos_right _ (by wr_omega))

/-- Splitting `n ≥ 2` into `n - n / 2` and `n / 2` lowers `Nat.clog 2` by one on the larger
part, so the two halves cost `n` less than `n * Nat.clog 2 n`. -/
theorem clog_split {n : ℕ} (hn : 2 ≤ n) :
    (n - n / 2) * Nat.clog 2 (n - n / 2) + n / 2 * Nat.clog 2 (n / 2) + n ≤ n * Nat.clog 2 n := by
  have h₁ : Nat.clog 2 n = Nat.clog 2 (n - n / 2) + 1 := by
    rw [Nat.clog_of_two_le (by norm_num) hn, show (n + 2 - 1) / 2 = n - n / 2 by wr_omega]
  have h₂ : Nat.clog 2 (n / 2) ≤ Nat.clog 2 (n - n / 2) := Nat.clog_mono_right 2 (by wr_omega)
  rw [h₁]
  have h₃ : n / 2 * Nat.clog 2 (n / 2) ≤ n / 2 * Nat.clog 2 (n - n / 2) :=
    Nat.mul_le_mul_left _ h₂
  have h₄ : (n - n / 2) * Nat.clog 2 (n - n / 2) + n / 2 * Nat.clog 2 (n - n / 2) =
      n * Nat.clog 2 (n - n / 2) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.div_le_self n 2)]
  rw [Nat.mul_add, Nat.mul_one]
  wr_omega

/-- The recursion of the cost of `msort`: two halves, a merge, a copy, and `47` steps. -/
theorem msortCost_step {n : ℕ} (Km Kc : ℕ) (hn : 2 ≤ n) :
    msortCost Km Kc (n - n / 2) + msortCost Km Kc (n / 2) + Km * (n + 1) + Kc * (n + 1) + 47 ≤
      msortCost Km Kc n := by
  have hs := clog_split hn
  unfold msortCost
  wr_set C := 3 * (Km + Kc) + 50
  wr_set k := n - n / 2
  wr_set l := n / 2
  have hkl : k + l = n := by wr_omega
  have hc : (Km + Kc) * (n + 1) + 47 ≤ C * (n - 1) := by
    have : n + 1 ≤ 3 * (n - 1) := by wr_omega
    have : (Km + Kc) * (n + 1) ≤ (Km + Kc) * (3 * (n - 1)) := Nat.mul_le_mul_left _ this
    have : 50 ≤ 50 * (n - 1) := by wr_omega
    simp only [C]; wr_nlinarith
  have : C * (k * Nat.clog 2 k + 2 * k + 1) + C * (l * Nat.clog 2 l + 2 * l + 1) + C * (n - 1) ≤
      C * (n * Nat.clog 2 n + 2 * n + 1) := by
    rw [← Nat.mul_add, ← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by wr_omega)
  wr_nlinarith

attribute [irreducible] msortCost

/-- A list of length at most one is sorted. -/
theorem mergeSort_short {α : Type*} {le : α → α → Bool} {xs : List α} (h : xs.length < 2) :
    xs.mergeSort le = xs := by
  match xs, h with
  | [], _ => simp
  | [x], _ => simp

/-- Merging the sorted halves gives the sorted list, for the split of `msort`. -/
theorem mergeSort_halves {α : Type*} {le : α → α → Bool} (xs : List α) {k : ℕ}
    (hk : k = xs.length - xs.length / 2) :
    ((xs.take k).mergeSort le).merge ((xs.drop k).mergeSort le) le = xs.mergeSort le := by
  conv_rhs => rw [← List.take_append_drop k xs]
  rw [List.mergeSort_append] <;> simp <;> wr_omega

theorem msort_meets {w : ℕ} {p : Program} {f mg cp Km Kc : ℕ}
    (hp : p.procs[f]? = some (msort mg cp f))
    (hmg : Meets w p mg ((mergeSpec w).withCost fun x _ => Km * (x.1.length + x.2.1.length + 1)))
    (hcp : Meets w p cp ((copySpec w).withCost fun x _ => Kc * (x.1.length + 1))) :
    Meets w p f ((msortSpec w).withCost fun x _ => msortCost Km Kc x.1.length) := by
  refine meets_of_below (fun x _ => x.1.length) hp fun N hN => ?_
  sep_enter ⟨xs, bs⟩
  have hC := le_msortCost Km Kc xs.length
  sep_step
  · sep_apply congrArg (Assn.list a) (mergeSort_short (le := fun x y => decide (x ≤ y)) hcond).symm
    sep_run
  · sep_step
    sep_step
    sep_apply list_split a (xs := xs) (h := m) (by wr_omega)
    sep_apply list_split t (xs := bs) (h := m) (by wr_omega)
    sep_step
    sep_step
    sep_apply list_join t (xs := bs_1) (ys := bs_2) (h := m) (by simp at *; wr_omega)
    sep_step
    sep_apply list_join a (h := m) h_8.symm
    sep_run
    · exact mergeSort_halves xs hm
    · have := msortCost_step Km Kc hcond
      simp only [sep_len]
      rw [show min m xs.length = xs.length - xs.length / 2 by wr_omega,
        show xs.length - m = xs.length / 2 by wr_omega, Nat.sub_add_cancel (Nat.div_le_self _ _)]
      wr_omega
    -- the pointers of the second halves fit in a word
    all_goals simp only [sep_len] at * <;> wr_omega

theorem msort_meetsO {w : ℕ} {p : Program} {f mg cp : ℕ}
    (hp : p.procs[f]? = some (msort mg cp f))
    (hmg : MeetsO w p mg (mergeSpec w) fun x _ => x.1.length + x.2.1.length + 1)
    (hcp : MeetsO w p cp (copySpec w) fun x _ => x.1.length + 1) :
    MeetsO w p f (msortSpec w) fun x _ => x.1.length * Nat.clog 2 x.1.length + x.1.length + 1 := by
  obtain ⟨Km, hKm⟩ := hmg
  obtain ⟨Kc, hKc⟩ := hcp
  refine MeetsO.of_meets (msort_meets hp hKm hKc) ⟨2 * (3 * (Km + Kc) + 50), fun xa => ?_⟩
  unfold msortCost
  dsimp only
  calc _ ≤ (3 * (Km + Kc) + 50) *
        (2 * (xa.1.1.length * Nat.clog 2 xa.1.1.length + xa.1.1.length + 1)) :=
      Nat.mul_le_mul_left _ (by wr_omega)
    _ = _ := by ring

/-- `List.mergeSort` gives a sorted permutation. -/
theorem mergeSort_sorted_perm (xs : List ℕ) :
    xs.mergeSort.Pairwise (· ≤ ·) ∧ xs.mergeSort.Perm xs :=
  ⟨(List.pairwise_mergeSort (le := fun a b => decide (a ≤ b))
    (fun a b c hab hbc => by simp at hab hbc ⊢; wr_omega) (fun a b => by simp; wr_omega) xs).imp
      (by simp), List.mergeSort_perm xs _⟩

/-! ### Sorting with a buffer from the tank -/

wram_def sort (ms : ℕ) (a, n, h) {
  r := ms(a, h, n)
  return h + n
}

/-- `sort` sorts the list `xs` at `a` in place. It takes its buffer of `n` cells from the tank at
the heap pointer `h`, and returns the new heap pointer `h + n`; the buffer ends with some
contents. -/
def sortSpec (w : ℕ) : Spec (List ℕ × ℕ) where
  pre := fun (xs, m) args => ⨆ (a : ℕ) (h : ℕ),
    ⌜args = [a, xs.length, h] ∧ h + xs.length < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list a xs * Assn.tank h (xs.length + m)
  post := fun (xs, m) args v => ⨆ (a : ℕ) (h : ℕ) (bs : List ℕ),
    ⌜args = [a, xs.length, h] ∧ v = h + xs.length ∧ bs.length = xs.length⌝ *
      Assn.list a xs.mergeSort * Assn.list h bs * Assn.tank (h + xs.length) m

/-- `sort` costs what its call of `msort` costs, plus `10`. -/
theorem sort_meets {w : ℕ} {p : Program} {f ms : ℕ} {T : ℕ → ℕ}
    (hp : p.procs[f]? = some (sort ms))
    (hms : Meets w p ms ((msortSpec w).withCost fun x _ => T x.1.length)) :
    Meets w p f ((sortSpec w).withCost fun x _ => T x.1.length + 10) := by
  sep_enter ⟨xs, m⟩
  sep_apply Assn.tank_take h xs.length m
  sep_run

theorem sort_meetsO {w : ℕ} {p : Program} {f ms : ℕ} (hp : p.procs[f]? = some (sort ms))
    (hms : MeetsO w p ms (msortSpec w)
      fun x _ => x.1.length * Nat.clog 2 x.1.length + x.1.length + 1) :
    MeetsO w p f (sortSpec w) fun x _ => x.1.length * Nat.clog 2 x.1.length + x.1.length + 1 :=
  MeetsO.of_callee hms fun K hK =>
    ⟨_, sort_meets (T := fun n => K * (n * Nat.clog 2 n + n + 1)) hp hK, by wram_dominated⟩

/-- The specification of `sort` that names no sorting function: the list at `a` becomes a sorted
permutation of `xs`. -/
def sortedSpec (w : ℕ) : Spec (List ℕ × ℕ) where
  pre := (sortSpec w).pre
  post := fun (xs, m) args v => ⨆ (a : ℕ) (h : ℕ) (bs : List ℕ) (ys : List ℕ),
    ⌜args = [a, xs.length, h] ∧ v = h + xs.length ∧ bs.length = xs.length ∧
      ys.Pairwise (· ≤ ·) ∧ ys.Perm xs⌝ *
      Assn.list a ys * Assn.list h bs * Assn.tank (h + xs.length) m

theorem sort_meetsO_sorted {w : ℕ} {p : Program} {f ms : ℕ} (hp : p.procs[f]? = some (sort ms))
    (hms : MeetsO w p ms (msortSpec w)
      fun x _ => x.1.length * Nat.clog 2 x.1.length + x.1.length + 1) :
    MeetsO w p f (sortedSpec w) fun x _ => x.1.length * Nat.clog 2 x.1.length + x.1.length + 1 := by
  refine (sort_meetsO hp hms).conseq (fun _ _ => Assn.le_mul_gc _) fun ⟨xs, m⟩ args v => ?_
  have hs := mergeSort_sorted_perm xs
  sep_entail
  · exact hs.1
  · exact hs.2

/-! ### Removal of repeats -/

section Destutter

variable {α : Type*} [DecidableEq α]

/-- `destutter'` with two more elements at the end: the last one is kept exactly when it differs
from the one before it. -/
theorem destutter'_append_pair (x a b : α) (l : List α) :
    (l ++ [a, b]).destutter' (· ≠ ·) x = if a ≠ b then (l ++ [a]).destutter' (· ≠ ·) x ++ [b]
      else (l ++ [a]).destutter' (· ≠ ·) x := by
  induction l generalizing x with
  | nil =>
    by_cases hxa : x = a
    · subst hxa; by_cases hab : x = b <;> simp [hab]
    · by_cases hab : a = b <;> simp [List.destutter'_cons, hxa, hab]
  | cons h t ih =>
    by_cases hxh : x = h
    · simp only [List.cons_append, List.destutter'_cons, hxh, ne_eq, not_true_eq_false,
        ite_false]
      exact ih h
    · simp only [List.cons_append, List.destutter'_cons, hxh, ne_eq, not_false_eq_true,
        ite_true]
      rw [ih h]; split_ifs <;> simp

/-- The repeats removed from the first `i + 1` entries, from those of the first `i`. -/
theorem destutter_take_succ {xs : List α} {i : ℕ} (hi : 1 ≤ i) (hn : i < xs.length) :
    (xs.take (i + 1)).destutter (· ≠ ·) =
      if xs[i - 1] ≠ xs[i] then (xs.take i).destutter (· ≠ ·) ++ [xs[i]]
      else (xs.take i).destutter (· ≠ ·) := by
  have t : ∀ k (hk : k < xs.length), xs.take (k + 1) = xs.take k ++ [xs[k]] := fun k hk => by
    rw [List.take_add_one, List.getElem?_eq_getElem hk]; rfl
  have e₂ : xs.take i = xs.take (i - 1) ++ [xs[i - 1]] := by
    have := t (i - 1) (by wr_omega); rwa [Nat.sub_add_cancel hi] at this
  have e₁ : xs.take (i + 1) = xs.take (i - 1) ++ [xs[i - 1], xs[i]] := by
    rw [t i hn, e₂, List.append_assoc]; rfl
  rw [e₁, e₂]
  cases h : xs.take (i - 1) with
  | nil => simp only [List.nil_append, List.destutter_pair, List.destutter_singleton]; split_ifs <;> rfl
  | cons y ys =>
    simp only [List.cons_append, List.destutter_cons']
    exact destutter'_append_pair _ _ _ _

omit [DecidableEq α] in
theorem length_destutter_le (R : α → α → Prop) [DecidableRel R] (l : List α) :
    (l.destutter R).length ≤ l.length :=
  (List.destutter_sublist R l).length_le

/-- The repeats removed from the first `i` entries, followed by the entries from there on. -/
abbrev dedupPrefix (xs : List α) (i : ℕ) : List α := (xs.take i).destutter (· ≠ ·)

theorem dedupPrefix_length_le (xs : List α) (i : ℕ) : (dedupPrefix xs i).length ≤ i :=
  (length_destutter_le _ _).trans (List.length_take_le _ _)

/-- Cell `i` is not yet overwritten at turn `i`. -/
theorem getElem_dedupPrefix_append {xs : List α} {i : ℕ} (hi : i < xs.length)
    (h : i < (dedupPrefix xs i ++ xs.drop (dedupPrefix xs i).length).length) :
    (dedupPrefix xs i ++ xs.drop (dedupPrefix xs i).length)[i] = xs[i] := by
  have hl := dedupPrefix_length_le xs i
  rw [List.getElem_append_right (by wr_omega), List.getElem_drop]
  congr 1; wr_omega

/-- The store of a new value at the end of the kept prefix. -/
theorem set_dedupPrefix_append {xs : List α} {i : ℕ} (hi : i < xs.length) {v : α} :
    (dedupPrefix xs i ++ xs.drop (dedupPrefix xs i).length).set (dedupPrefix xs i).length v =
      (dedupPrefix xs i ++ [v]) ++ xs.drop ((dedupPrefix xs i).length + 1) := by
  have hl := dedupPrefix_length_le xs i
  rw [List.set_append_right _ _ (by wr_omega), Nat.sub_self,
    List.drop_eq_getElem_cons (by wr_omega : (dedupPrefix xs i).length < xs.length)]
  simp only [List.set_cons_zero, List.append_assoc, List.singleton_append]

theorem dedupPrefix_succ_eq {xs : List α} {i : ℕ} (hi : 1 ≤ i) (hn : i < xs.length)
    (h : xs[i - 1] = xs[i]) : dedupPrefix xs (i + 1) = dedupPrefix xs i := by
  simp only [dedupPrefix, destutter_take_succ hi hn, h, ne_eq, not_true_eq_false, ite_false]

theorem dedupPrefix_succ_ne {xs : List α} {i : ℕ} (hi : 1 ≤ i) (hn : i < xs.length)
    (h : xs[i - 1] ≠ xs[i]) : dedupPrefix xs (i + 1) = dedupPrefix xs i ++ [xs[i]] := by
  simp only [dedupPrefix, destutter_take_succ hi hn, h, ne_eq, not_false_eq_true, ite_true]

end Destutter

wram_def dedup (a, n) {
  if n == 0 { return 0 }
  r := 1
  x := mem[a]
  y := x
  for i in 1 .. n {
    y := mem[a + i]
    if y == x { skip } else {
      mem[a + r] := y
      r := r + 1
    }
    x := y
  }
  return r
}

/-- `dedup` removes adjacent repeats of the list `xs` at `a` in place: the first `v` cells
hold `xs.destutter (· ≠ ·)`, and the other cells are as before. On a sorted list this is the
list of its distinct values (`destutter_eq_dedup_of_sorted`). -/
def dedupSpec (w : ℕ) : Spec (List ℕ) where
  pre xs args := ⨆ a : ℕ, ⌜args = [a, xs.length] ∧ 1 < 2 ^ w⌝ * Assn.list a xs
  post xs args v := ⨆ a : ℕ, ⌜args = [a, xs.length] ∧ v = (xs.destutter (· ≠ ·)).length⌝ *
    Assn.list a (xs.destutter (· ≠ ·) ++ xs.drop (xs.destutter (· ≠ ·)).length)

theorem dedup_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some dedup) :
    Meets w p f ((dedupSpec w).withCost fun xs _ => 33 * xs.length + 30) := by
  sep_enter xs
  sep_step
  · have he := List.eq_nil_of_length_eq_zero hcond
    sep_run
  · sep_run
    sep_for fun i => ⟨[a, xs.length, (dedupPrefix xs i).length, xs.getD (i - 1) 0,
        xs.getD (i - 1) 0, i], 1 ≤ i ∧ i ≤ xs.length,
      24 * (xs.length - i) + 4,
      [Assn.list a (dedupPrefix xs i ++ xs.drop (dedupPrefix xs i).length)]⟩
    · have hl := dedupPrefix_length_le xs i
      have hy := getElem_dedupPrefix_append (xs := xs) (i := i) hhi
      have hg : xs.getD i 0 = xs[i] := List.getD_eq_getElem _ _ hhi
      have hg' : xs.getD (i - 1) 0 = xs[i - 1] := List.getD_eq_getElem _ _ (by wr_omega)
      sep_run
      · rw [dedupPrefix_succ_eq hinv hhi (by rw [← hg', ← hcond_1, hy_1, hy])]
      · rw [dedupPrefix_succ_eq hinv hhi (by rw [← hg', ← hcond_1, hy_1, hy])]
      · have hN : xs[i - 1] ≠ xs[i] := by
          rw [← hg']; intro e; apply hcond_1; rw [hy_1, hy, e]
        rw [dedupPrefix_succ_ne hinv hhi hN, hy_1, hy, set_dedupPrefix_append hhi]
        simp
      · have hN : xs[i - 1] ≠ xs[i] := by
          rw [← hg']; intro e; apply hcond_1; rw [hy_1, hy, e]
        rw [hr, dedupPrefix_succ_ne hinv hhi hN]
        simp
    · sep_run <;> simp [dedupPrefix]
    all_goals cases xs with
      | nil => simp at hcond
      | cons x t => simp [dedupPrefix]

theorem dedup_meetsO {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some dedup) :
    MeetsO w p f (dedupSpec w) fun xs _ => xs.length + 1 :=
  MeetsO.of_meets (dedup_meets hp) (by wram_dominated)

/-- On a sorted list, removing adjacent repeats gives the list of its distinct values, which
is strictly increasing. -/
theorem destutter_of_sorted {xs : List ℕ} (h : xs.Pairwise (· ≤ ·)) :
    xs.destutter (· ≠ ·) = xs.dedup ∧ (xs.destutter (· ≠ ·)).Pairwise (· < ·) := by
  refine ⟨h.destutter_eq_dedup, ?_⟩
  have hs : (xs.destutter (· ≠ ·)).Pairwise (· ≤ ·) := h.sublist (List.destutter_sublist _ _)
  have hn : (xs.destutter (· ≠ ·)).Nodup := by rw [h.destutter_eq_dedup]; exact List.nodup_dedup xs
  exact (hs.and hn).imp fun ⟨h₁, h₂⟩ => lt_of_le_of_ne h₁ h₂

/-! ### The module -/

/-- The procedures of this file, by name. `msort` calls `merge`, itself, and `copy` of
`arrayMod`; `sort` calls `msort`. -/
def sortMod : Module String := ⟨[("merge", fun _ => merge),
  ("msort", fun idx => msort (idx "merge") (idx "copy") (idx "msort")),
  ("sort", fun idx => sort (idx "msort")), ("dedup", fun _ => dedup)]⟩

/-- Every procedure of `sortMod` meets its specification, with a cost up to a constant, in every
program that places the module and has `copy` at the index of `"copy"`. -/
theorem sortMod_meetsO {w : ℕ} {p : Program} {idx : String → ℕ} (hp : sortMod.Placed p idx)
    (hcopy : MeetsO w p (idx "copy") (copySpec w) fun x _ => x.1.length + 1) :
    MeetsO w p (idx "merge") (mergeSpec w) (fun x _ => x.1.length + x.2.1.length + 1) ∧
    MeetsO w p (idx "msort") (msortSpec w)
      (fun x _ => x.1.length * Nat.clog 2 x.1.length + x.1.length + 1) ∧
    MeetsO w p (idx "sort") (sortSpec w)
      (fun x _ => x.1.length * Nat.clog 2 x.1.length + x.1.length + 1) ∧
    MeetsO w p (idx "dedup") (dedupSpec w) (fun xs _ => xs.length + 1) := by
  have hm := merge_meetsO (w := w) (hp.get (n := "merge") (b := fun _ => merge) (by simp [sortMod]))
  have hs := msort_meetsO (hp.get (n := "msort")
    (b := fun idx => msort (idx "merge") (idx "copy") (idx "msort")) (by simp [sortMod])) hm hcopy
  exact ⟨hm, hs, sort_meetsO (hp.get (n := "sort") (b := fun idx => sort (idx "msort"))
    (by simp [sortMod])) hs, dedup_meetsO (hp.get (n := "dedup") (b := fun _ => dedup)
    (by simp [sortMod]))⟩

end WordRAM.Std
