module

public import WordRAM.Sep.Tactic
public import WordRAM.Syntax
public import WordRAM.Cost.Dominated
public import WordRAM.Sep.CostSpec
public import WordRAM.Std.ListFacts
public import WordRAM.Module

/-!
# Simple loops on lists in memory

Each procedure has a specification without credits, `fooSpec w`, whose named value is the list
(or lists) in memory. Two theorems give its cost: `foo_meets` with the cost written out, and
`foo_meetsO` with a cost up to a constant (`MeetsO`). All costs here are linear in the length.

* `copy (src, dst, n)`: copies a list over another one; owning both says that they do not overlap.
* `copyDown (src, dst, n)`: copies from the top down, for overlapping ranges with `src ≤ dst`.
* `fill (a, n, v)`, `equal (a, b, n)`, `reverse (a, n)` (in place), `sum (a, n)`,
  `argmax (a, n)` (the first index of a maximum), `prefixSums (a, n)` (in place).
* `copySlice (src, i, dst, k, m)`: copies `m` cells from index `i` of one list to index `k` of
  another one. The specification speaks of the whole lists, so a caller need not split them.

The module `arrayMod` holds the bodies by name, and `arrayMod_meetsO` gives all specifications in
any program that places it. The bodies are unfolded by `sep_enter`, so this file exposes its
definitions.
-/

@[expose] public section

open WordRAM.Sep

namespace WordRAM.Std

wram_def copy (src, dst, n) {
  for i in 0 .. n {
    mem[dst + i] := mem[src + i]
  }
  return 0
}

/-- `copy` writes the list `xs` at `s` over the list `ys` at `d`, of the same length. -/
def copySpec (w : ℕ) : Spec (List ℕ × List ℕ) where
  pre := fun (xs, ys) args => ⨆ (s : ℕ) (d : ℕ),
    ⌜args = [s, d, xs.length] ∧ ys.length = xs.length ∧ 1 < 2 ^ w⌝ *
      Assn.list s xs * Assn.list d ys
  post := fun (xs, _) args v => ⨆ (s : ℕ) (d : ℕ), ⌜args = [s, d, xs.length] ∧ v = 0⌝ *
    Assn.list s xs * Assn.list d xs

theorem copy_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some copy) :
    Meets w p f ((copySpec w).withCost fun x _ => 17 * x.1.length + 10) := by
  sep_enter ⟨xs, ys⟩
  sep_for fun i => ⟨[s, d, xs.length, i], i ≤ xs.length, 8 * (xs.length - i) + 2,
    [Assn.list s xs, Assn.list d (xs.take i ++ ys.drop i)]⟩
  · sep_run
    exact set_take_append_drop hhi h.ge rfl
  · sep_run

theorem copy_meetsO {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some copy) :
    MeetsO w p f (copySpec w) fun x _ => x.1.length + 1 :=
  MeetsO.of_meets (copy_meets hp) (by wram_dominated)

wram_def copyDown (src, dst, n) {
  i := n
  while i {
    i := i - 1
    mem[dst + i] := mem[src + i]
  }
  return 0
}

/-- `copyDown` on the list `zs` at `s`: the first `n` cells are copied to the cells from `k` on.
The target starts at `s + k`; the ranges may overlap. -/
def copyDownSpec (w : ℕ) : Spec (List ℕ × ℕ × ℕ) where
  pre := fun (zs, k, n) args => ⨆ s : ℕ,
    ⌜args = [s, s + k, n] ∧ zs.length = k + n ∧ 1 < 2 ^ w⌝ * Assn.list s zs
  post := fun (zs, k, n) args v => ⨆ s : ℕ, ⌜args = [s, s + k, n] ∧ v = 0⌝ *
    Assn.list s (zs.take k ++ zs.take n)

/-- The store of turn `i` of `copyDown`: cell `k + i - 1` gets the old cell `i - 1`. -/
theorem copyDown_set {zs : List ℕ} {k n i : ℕ} (hz : zs.length = k + n) (hi : i ≤ n)
    (h0 : i ≠ 0) (hlt : i - 1 < (zs.take (k + i) ++ (zs.take n).drop i).length) :
    (zs.take (k + i) ++ (zs.take n).drop i).set (k + (i - 1))
        (zs.take (k + i) ++ (zs.take n).drop i)[i - 1] =
      zs.take (k + (i - 1)) ++ (zs.take n).drop (i - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by wr_omega⟩
  simp only [Nat.add_sub_cancel]
  have hkj : k + j < zs.length := by wr_omega
  have hj : j < (zs.take n).length := by simp; wr_omega
  rw [List.getElem_append_left (by simp; wr_omega), List.getElem_take]
  generalize hv : zs[j] = v
  have e : zs.take (k + (j + 1)) = zs.take (k + j) ++ [zs[k + j]] := by
    rw [← Nat.add_assoc, List.take_add_one, List.getElem?_eq_getElem hkj]; rfl
  rw [e, List.append_assoc, List.set_append_right _ _ (by simp)]
  simp only [List.length_take, Nat.min_eq_left hkj.le, Nat.sub_self, List.singleton_append,
    List.set_cons_zero]
  rw [List.drop_eq_getElem_cons hj, List.getElem_take, hv]

theorem copyDown_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some copyDown) :
    Meets w p f ((copyDownSpec w).withCost fun x _ => 20 * x.2.2 + 10) := by
  sep_enter ⟨zs, k, n⟩
  sep_run
  sep_while (fun i : ℕ => (⟨[s, s + k, n, i], i ≤ n, 20 * i + 5,
      [Assn.list s (zs.take (k + i) ++ (zs.take n).drop i)]⟩ : SInv)) (fun i => i) from n with i
  · sep_run
    exact copyDown_set h hinv hcond _
  · sep_run

theorem copyDown_meetsO {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some copyDown) :
    MeetsO w p f (copyDownSpec w) fun x _ => x.2.2 + 1 :=
  MeetsO.of_meets (copyDown_meets hp) (by wram_dominated)

wram_def fill (a, n, v) {
  for i in 0 .. n {
    mem[a + i] := v
  }
  return 0
}

/-- `fill` writes `v` in every cell of the list `xs` at `a`. -/
def fillSpec (w : ℕ) : Spec (List ℕ × ℕ) where
  pre := fun (xs, v) args => ⨆ a : ℕ, ⌜args = [a, xs.length, v] ∧ 1 < 2 ^ w⌝ * Assn.list a xs
  post := fun (xs, v) args r => ⨆ a : ℕ, ⌜args = [a, xs.length, v] ∧ r = 0⌝ *
    Assn.list a (List.replicate xs.length v)

theorem fill_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some fill) :
    Meets w p f ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10) := by
  sep_enter ⟨xs, v⟩
  sep_for fun i => ⟨[a, xs.length, v, i], i ≤ xs.length, 5 * (xs.length - i) + 2,
    [Assn.list a ((List.replicate xs.length v).take i ++ xs.drop i)]⟩
  · sep_run
    exact set_take_append_drop (by simpa using hhi) (by simp) (by simp)
  · sep_run

theorem fill_meetsO {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some fill) :
    MeetsO w p f (fillSpec w) fun x _ => x.1.length + 1 :=
  MeetsO.of_meets (fill_meets hp) (by wram_dominated)

wram_def equal (a, b, n) {
  for i in 0 .. n {
    if mem[a + i] == mem[b + i] { skip } else { return 0 }
  }
  return 1
}

/-- `equal` returns `1` if the lists `xs` at `a` and `ys` at `b` are equal, and `0` if not. -/
def equalSpec (w : ℕ) : Spec (List ℕ × List ℕ) where
  pre := fun (xs, ys) args => ⨆ (a : ℕ) (b : ℕ),
    ⌜args = [a, b, xs.length] ∧ ys.length = xs.length ∧ 1 < 2 ^ w⌝ *
      Assn.list a xs * Assn.list b ys
  post := fun (xs, ys) args v => ⨆ (a : ℕ) (b : ℕ),
    ⌜args = [a, b, xs.length] ∧ v = if xs = ys then 1 else 0⌝ * Assn.list a xs * Assn.list b ys

theorem equal_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some equal) :
    Meets w p f ((equalSpec w).withCost fun x _ => 21 * x.1.length + 10) := by
  sep_enter ⟨xs, ys⟩
  sep_for fun i => ⟨[a, b, xs.length, i], i ≤ xs.length ∧ xs.take i = ys.take i,
    12 * (xs.length - i) + 2, [Assn.list a xs, Assn.list b ys]⟩
  · sep_run
    · rw [List.take_add_one, List.take_add_one, hinv_1, List.getElem?_eq_getElem hhi,
        List.getElem?_eq_getElem (by wr_omega), hcond]
    · split
      · rename_i he; subst he; exact absurd rfl hcond
      · rfl
  · sep_run
    rw [List.take_of_length_le le_rfl, List.take_of_length_le h.le] at hinv_1
    simp [hinv_1]

theorem equal_meetsO {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some equal) :
    MeetsO w p f (equalSpec w) fun x _ => x.1.length + 1 :=
  MeetsO.of_meets (equal_meets hp) (by wram_dominated)

wram_def reverse (a, n) {
  i := 0
  while i + 1 < n - i {
    t := mem[a + i]
    mem[a + i] := mem[a + (n - 1 - i)]
    mem[a + (n - 1 - i)] := t
    i := i + 1
  }
  return 0
}

/-- `reverse` reverses the list `xs` at `a` in place. -/
def reverseSpec (w : ℕ) : Spec (List ℕ) where
  pre xs args := ⨆ a : ℕ, ⌜args = [a, xs.length] ∧ 1 < 2 ^ w⌝ * Assn.list a xs
  post xs args v := ⨆ a : ℕ, ⌜args = [a, xs.length] ∧ v = 0⌝ * Assn.list a xs.reverse

/-- The list after `i` swaps of `reverse`. -/
def RevAt (xs L : List ℕ) (i : ℕ) : Prop :=
  ∀ k < xs.length,
    L.getD k 0 = if k < i ∨ xs.length - i ≤ k then xs.getD (xs.length - 1 - k) 0 else xs.getD k 0

/-- One swap of `reverse`. -/
theorem revAt_step {xs L : List ℕ} {i : ℕ} (hL : L.length = xs.length)
    (hi : i + 1 < xs.length - i) (h : RevAt xs L i) :
    RevAt xs ((L.set i L[xs.length - 1 - i]).set (xs.length - 1 - i) L[i]) (i + 1) := by
  have e : ∀ j (hj : j < L.length), L[j] = if j < i ∨ xs.length - i ≤ j then
      xs.getD (xs.length - 1 - j) 0 else xs.getD j 0 := fun j hj =>
    (List.getD_eq_getElem L 0 hj).symm.trans (h j (hL ▸ hj))
  intro k hk
  rw [List.getD_eq_getElem _ _ (by simp; wr_omega)]
  simp only [List.getElem_set, e]
  split_ifs <;> first | rfl | wr_omega | (congr 1; wr_omega)

/-- After the last swap, the list is the reverse. -/
theorem revAt_done {xs L : List ℕ} {i : ℕ} (hL : L.length = xs.length)
    (hi : xs.length - i ≤ i + 1) (h : RevAt xs L i) : L = xs.reverse := by
  refine List.ext_getElem (by simp [hL]) fun k h₁ h₂ => ?_
  have := h k (by wr_omega)
  rw [List.getD_eq_getElem _ _ h₁] at this
  rw [this, List.getElem_reverse]
  split_ifs
  · exact List.getD_eq_getElem _ _ _
  · rw [List.getD_eq_getElem _ _ (by wr_omega)]; congr 1; wr_omega

theorem reverse_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some reverse) :
    Meets w p f ((reverseSpec w).withCost fun xs _ => 21 * xs.length + 20) := by
  sep_enter xs
  sep_run
  sep_while (fun q : ℕ × List ℕ × ℕ => (⟨[a, xs.length, q.1, q.2.2], q.1 + q.1 ≤ xs.length ∧
      q.2.1.length = xs.length ∧ RevAt xs q.2.1 q.1, 21 * (xs.length - q.1 - q.1) + 12,
      [Assn.list a q.2.1]⟩ : SInv))
    (fun q => xs.length - q.1 - q.1) from (0, xs, 0) with ⟨i, L, t⟩
  · sep_run
    exact revAt_step hinv_1 hcond hinv_2
  · sep_run
    exact revAt_done hinv_1 hcond hinv_2
  · intro k hk
    simp [show ¬ xs.length ≤ k by wr_omega]

theorem reverse_meetsO {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some reverse) :
    MeetsO w p f (reverseSpec w) fun xs _ => xs.length + 1 :=
  MeetsO.of_meets (reverse_meets hp) (by wram_dominated)

wram_def sum (a, n) {
  s := 0
  for i in 0 .. n {
    s := s + mem[a + i]
  }
  return s
}

/-- `sum` returns the sum of the list `xs` at `a`, which must be a word. -/
def sumSpec (w : ℕ) : Spec (List ℕ) where
  pre xs args := ⨆ a : ℕ, ⌜args = [a, xs.length] ∧ 1 < 2 ^ w ∧ xs.sum < 2 ^ w⌝ * Assn.list a xs
  post xs args v := ⨆ a : ℕ, ⌜args = [a, xs.length] ∧ v = xs.sum⌝ * Assn.list a xs

theorem sum_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some sum) :
    Meets w p f ((sumSpec w).withCost fun xs _ => 20 * xs.length + 20) := by
  sep_enter xs
  sep_run
  sep_for fun i => ⟨[a, xs.length, (xs.take i).sum, i], i ≤ xs.length, 8 * (xs.length - i) + 2,
    [Assn.list a xs]⟩
  · sep_run
    rw [← List.sum_take_succ xs i hhi]; exact lt_of_le_of_lt (sum_take_le xs _) h_1
  · sep_run

theorem sum_meetsO {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some sum) :
    MeetsO w p f (sumSpec w) fun xs _ => xs.length + 1 :=
  MeetsO.of_meets (sum_meets hp) (by wram_dominated)

wram_def argmax (a, n) {
  b := 0
  m := mem[a]
  i := 1
  while i < n {
    if m < mem[a + i] {
      m := mem[a + i]
      b := i
    }
    i := i + 1
  }
  return b
}

/-- `argmax` returns the first index of a maximum of the nonempty list `xs` at `a`. -/
def argmaxSpec (w : ℕ) : Spec (List ℕ) where
  pre xs args := ⨆ a : ℕ, ⌜args = [a, xs.length] ∧ 1 < 2 ^ w ∧ 0 < xs.length⌝ * Assn.list a xs
  post xs args v := ⨆ a : ℕ, ⌜args = [a, xs.length] ∧ v < xs.length ∧
    (∀ j < xs.length, xs.getD j 0 ≤ xs.getD v 0) ∧ ∀ j < v, xs.getD j 0 < xs.getD v 0⌝ *
      Assn.list a xs

theorem argmax_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some argmax) :
    Meets w p f ((argmaxSpec w).withCost fun xs _ => 30 * xs.length + 30) := by
  sep_enter xs
  sep_run
  sep_while (fun q : ℕ × ℕ => (⟨[a, xs.length, q.2, xs.getD q.2 0, q.1], q.2 < q.1 ∧
      q.1 ≤ xs.length ∧ (∀ j < q.1, xs.getD j 0 ≤ xs.getD q.2 0) ∧
      ∀ j < q.2, xs.getD j 0 < xs.getD q.2 0, 30 * (xs.length - q.1) + 8,
      [Assn.list a xs]⟩ : SInv))
    (fun q => xs.length - q.1) from (1, 0) with ⟨i, b⟩
  · have hg : xs.getD i 0 = xs[i] := List.getD_eq_getElem _ _ hcond
    sep_run
    · intro j hj
      rcases Nat.lt_or_ge j i with hj' | hj'
      · exact (hinv_2 j hj').trans (by rw [hg]; exact hcond_1.le)
      · rw [show j = i by wr_omega]
    · intro j hj
      exact lt_of_le_of_lt (hinv_2 j hj) (by rw [hg]; exact hcond_1)
    · intro j hj
      rcases Nat.lt_or_ge j i with hj' | hj'
      · exact hinv_2 j hj'
      · rw [show j = i by wr_omega, hg]; exact hcond_1
  · sep_run
    exact fun j hj => hinv_2 j (by wr_omega)

theorem argmax_meetsO {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some argmax) :
    MeetsO w p f (argmaxSpec w) fun xs _ => xs.length + 1 :=
  MeetsO.of_meets (argmax_meets hp) (by wram_dominated)

wram_def prefixSums (a, n) {
  s := 0
  for i in 0 .. n {
    s := s + mem[a + i]
    mem[a + i] := s
  }
  return 0
}

/-- The sums `xs[0] + ⋯ + xs[i]`, for `i < xs.length`. -/
def prefixSumList (xs : List ℕ) : List ℕ := (List.range xs.length).map fun i => (xs.take (i + 1)).sum

@[simp] theorem length_prefixSumList (xs : List ℕ) : (prefixSumList xs).length = xs.length := by
  simp [prefixSumList]

theorem getElem_prefixSumList {xs : List ℕ} {i : ℕ} (hi : i < (prefixSumList xs).length) :
    (prefixSumList xs)[i] = (xs.take (i + 1)).sum := by
  simp [prefixSumList]

/-- `prefixSums` replaces cell `i` of the list `xs` at `a` by `xs[0] + ⋯ + xs[i]`. The
sum of `xs` must be a word. -/
def prefixSumsSpec (w : ℕ) : Spec (List ℕ) where
  pre xs args := ⨆ a : ℕ, ⌜args = [a, xs.length] ∧ 1 < 2 ^ w ∧ xs.sum < 2 ^ w⌝ * Assn.list a xs
  post xs args v := ⨆ a : ℕ, ⌜args = [a, xs.length] ∧ v = 0⌝ * Assn.list a (prefixSumList xs)

theorem prefixSums_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some prefixSums) :
    Meets w p f ((prefixSumsSpec w).withCost fun xs _ => 22 * xs.length + 15) := by
  sep_enter xs
  have hP := length_prefixSumList xs
  sep_run
  sep_for fun i => ⟨[a, xs.length, (xs.take i).sum, i], i ≤ xs.length, 13 * (xs.length - i) + 2,
    [Assn.list a ((prefixSumList xs).take i ++ xs.drop i)]⟩
  · sep_run
    · rw [getElem_take_append_drop (by wr_omega) hP.symm, ← List.sum_take_succ xs i hhi]
      exact lt_of_le_of_lt (sum_take_le xs _) h_1
    · refine set_take_append_drop (by wr_omega) hP.le ?_
      rw [getElem_prefixSumList, hs, getElem_take_append_drop (by wr_omega) hP.symm,
        List.sum_take_succ xs i hhi]
  · sep_run

theorem prefixSums_meetsO {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some prefixSums) :
    MeetsO w p f (prefixSumsSpec w) fun xs _ => xs.length + 1 :=
  MeetsO.of_meets (prefixSums_meets hp) (by wram_dominated)

wram_def copySlice (src, i, dst, k, m) {
  for t in 0 .. m {
    mem[dst + k + t] := mem[src + i + t]
  }
  return 0
}

/-- `copySlice` copies the cells `i, …, i + m - 1` of the list `A` at `s` to the cells
`k, …, k + m - 1` of the list `D` at `d`. -/
def copySliceSpec (w : ℕ) : Spec (List ℕ × List ℕ × ℕ × ℕ × ℕ) where
  pre := fun (A, D, i, k, m) args => ⨆ (s : ℕ) (d : ℕ),
    ⌜args = [s, i, d, k, m] ∧ i + m ≤ A.length ∧ k + m ≤ D.length ∧ 1 < 2 ^ w⌝ *
      Assn.list s A * Assn.list d D
  post := fun (A, D, i, k, m) args v => ⨆ (s : ℕ) (d : ℕ), ⌜args = [s, i, d, k, m] ∧ v = 0⌝ *
    Assn.list s A * Assn.list d (D.take k ++ ((A.drop i).take m ++ D.drop (k + m)))

theorem copySlice_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some copySlice) :
    Meets w p f ((copySliceSpec w).withCost fun x _ => 21 * x.2.2.2.2 + 15) := by
  sep_enter ⟨A, D, i, k, m⟩
  sep_for fun t => ⟨[s, i, d, k, m, t], t ≤ m, 12 * (m - t) + 2,
    [Assn.list s A, Assn.list d (D.take k ++ (((A.drop i).take m).take t ++ D.drop (k + t)))]⟩
  · sep_run
    exact set_offset (by simp; wr_omega) (by simp; wr_omega) (by simp)
  · sep_run

theorem copySlice_meetsO {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some copySlice) :
    MeetsO w p f (copySliceSpec w) fun x _ => x.2.2.2.2 + 1 :=
  MeetsO.of_meets (copySlice_meets hp) (by wram_dominated)

/-! ### The module -/

/-- The procedures of this file, by name. None of them calls another procedure. -/
def arrayMod : Module String := ⟨[("copy", fun _ => copy), ("copyDown", fun _ => copyDown),
  ("fill", fun _ => fill), ("equal", fun _ => equal), ("reverse", fun _ => reverse),
  ("sum", fun _ => sum), ("argmax", fun _ => argmax), ("prefixSums", fun _ => prefixSums),
  ("copySlice", fun _ => copySlice)]⟩

/-- A body of `arrayMod` that calls nothing is at the index of its name. -/
theorem arrayMod_get {p : Program} {idx : String → ℕ} (hp : arrayMod.Placed p idx) {n : String}
    {s : Stmt} (h : (n, fun _ => s) ∈ arrayMod.procs) : p.procs[idx n]? = some s :=
  hp.get h

/-- Every procedure of `arrayMod` meets its specification, with a cost up to a constant, in
every program that places the module. -/
theorem arrayMod_meetsO {w : ℕ} {p : Program} {idx : String → ℕ} (hp : arrayMod.Placed p idx) :
    MeetsO w p (idx "copy") (copySpec w) (fun x _ => x.1.length + 1) ∧
    MeetsO w p (idx "copyDown") (copyDownSpec w) (fun x _ => x.2.2 + 1) ∧
    MeetsO w p (idx "fill") (fillSpec w) (fun x _ => x.1.length + 1) ∧
    MeetsO w p (idx "equal") (equalSpec w) (fun x _ => x.1.length + 1) ∧
    MeetsO w p (idx "reverse") (reverseSpec w) (fun xs _ => xs.length + 1) ∧
    MeetsO w p (idx "sum") (sumSpec w) (fun xs _ => xs.length + 1) ∧
    MeetsO w p (idx "argmax") (argmaxSpec w) (fun xs _ => xs.length + 1) ∧
    MeetsO w p (idx "prefixSums") (prefixSumsSpec w) (fun xs _ => xs.length + 1) ∧
    MeetsO w p (idx "copySlice") (copySliceSpec w) (fun x _ => x.2.2.2.2 + 1) :=
  ⟨copy_meetsO (arrayMod_get hp (by simp [arrayMod])), copyDown_meetsO (arrayMod_get hp (by simp [arrayMod])),
    fill_meetsO (arrayMod_get hp (by simp [arrayMod])), equal_meetsO (arrayMod_get hp (by simp [arrayMod])),
    reverse_meetsO (arrayMod_get hp (by simp [arrayMod])), sum_meetsO (arrayMod_get hp (by simp [arrayMod])),
    argmax_meetsO (arrayMod_get hp (by simp [arrayMod])), prefixSums_meetsO (arrayMod_get hp (by simp [arrayMod])),
    copySlice_meetsO (arrayMod_get hp (by simp [arrayMod]))⟩

end WordRAM.Std
