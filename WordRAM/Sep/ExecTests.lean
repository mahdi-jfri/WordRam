module

public import WordRAM.Sep.Tactic
public import WordRAM.Syntax
public import WordRAM.Cost.Dominated

/-!
# Tests of the symbolic executor

Each test is a procedure written with `wram_def`, a specification, and a proof of `Meets` with
the tactics of `WordRAM/Sep/Tactic.lean` (the guide is in its header).

* `fillZero_meets`, `copyWords_meets`: the two procedures of the first layer
  (`WordRAM/Logic.lean`, `WordRAM/CopyWords.lean`), now with a `for` loop and `sep_for`.
* `lowerBound_meets`: binary search in a sorted list, a `while` loop with `sep_while`.
* `dup_meets`: takes a heap pointer with `Assn.tank`, allocates a block, calls `copyWords`
  through a `Meets` hypothesis, and returns the new heap pointer.
* `sumList_meets`: sums a linked list in memory, given by the recursive assertion `lseg`.
* `straight_meets`: a straight-line body of 60 assignments and 20 stores on 12 registers.
* `fillZero_meets_linear`: a cost up to a constant, `∃ K, Meets … $ (K * (n + 1))`, with
  `wram_dominated`.

The bodies of `wram_def` are unfolded by `sep_enter`, so this file exposes its definitions.
-/

@[expose] public section

open WordRAM.Sep

namespace WordRAM.ExecTests

/-! ### `fillZero` -/

wram_def fillZero (a, len) {
  for i in 0 .. len {
    mem[a + i] := 0
  }
  return a + len
}

/-- `fillZero` on the list `xs` at `a`. The return value `a + n` must be a word. -/
def fillZeroSpec (w : ℕ) : Spec (List ℕ) where
  pre xs args := ⨆ a, ⌜args = [a, xs.length] ∧ a + xs.length < 2 ^ w⌝ * Assn.list a xs *
    $ (14 * xs.length + 12)
  post xs args v := ⨆ a, ⌜args = [a, xs.length] ∧ v = a + xs.length⌝ *
    Assn.list a (List.replicate xs.length 0)

theorem set_replicate_append_drop {xs : List ℕ} {i : ℕ} (v : ℕ) (h : i < xs.length) :
    (List.replicate i v ++ xs.drop i).set i v = List.replicate (i + 1) v ++ xs.drop (i + 1) := by
  rw [List.set_append_right _ _ (by simp), List.length_replicate, Nat.sub_self,
    List.drop_eq_getElem_cons h, List.set_cons_zero, List.replicate_succ', List.append_assoc]
  rfl

theorem fillZero_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some fillZero) : Meets w p f (fillZeroSpec w) := by
  sep_enter xs
  sep_for fun i => ⟨[a, xs.length, i], i ≤ xs.length, 5 * (xs.length - i) + 4,
    [Assn.list a (List.replicate i 0 ++ xs.drop i)]⟩
  · sep_run
    exact set_replicate_append_drop 0 hhi
  · sep_run

/-! ### `copyWords` -/

wram_def copyWords (src, dst, len) {
  for i in 0 .. len {
    mem[dst + i] := mem[src + i]
  }
  return 0
}

/-- `copyWords` from the list `xs` at `s` to the list `ys` at `d`, of the same length. -/
def copyWordsSpec : Spec (List ℕ × List ℕ) where
  pre := fun (xs, ys) args => ⨆ (s : ℕ) (d : ℕ),
    ⌜args = [s, d, xs.length] ∧ ys.length = xs.length⌝ *
      Assn.list s xs * Assn.list d ys * $ (17 * xs.length + 10)
  post := fun (xs, _) args v => ⨆ (s : ℕ) (d : ℕ), ⌜args = [s, d, xs.length] ∧ v = 0⌝ *
    Assn.list s xs * Assn.list d xs

theorem set_take_append_drop {xs ys : List ℕ} {i : ℕ} (h : i < xs.length)
    (hy : ys.length = xs.length) :
    (xs.take i ++ ys.drop i).set i xs[i] = xs.take (i + 1) ++ ys.drop (i + 1) := by
  have hi : i < ys.length := hy ▸ h
  rw [List.set_append_right _ _ (by simp), List.length_take, Nat.min_eq_left h.le,
    Nat.sub_self, List.drop_eq_getElem_cons hi, List.set_cons_zero, List.take_add_one,
    List.getElem?_eq_getElem h, List.append_assoc]
  rfl

theorem copyWords_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some copyWords) : Meets w p f copyWordsSpec := by
  sep_enter ⟨xs, ys⟩
  sep_for fun i => ⟨[s, d, xs.length, i], i ≤ xs.length, 8 * (xs.length - i) + 2,
    [Assn.list s xs, Assn.list d (xs.take i ++ ys.drop i)]⟩
  · sep_run
    exact set_take_append_drop hhi h
  · sep_run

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

/-- `xs` is sorted. -/
def Sorted (xs : List ℕ) : Prop := ∀ i j, i ≤ j → j < xs.length → xs.getD i 0 ≤ xs.getD j 0

/-- The first index of the sorted list `xs` whose value is at least `k`. -/
def lowerBoundSpec : Spec (List ℕ × ℕ) where
  pre := fun (xs, k) args => ⨆ a, ⌜args = [a, xs.length, k] ∧ Sorted xs⌝ * Assn.list a xs *
    $ (24 * xs.length + 13)
  post := fun (xs, k) args v => ⨆ a, ⌜args = [a, xs.length, k] ∧ v ≤ xs.length ∧
    (∀ j < v, xs.getD j 0 < k) ∧ (∀ j, v ≤ j → j < xs.length → k ≤ xs.getD j 0)⌝ *
      Assn.list a xs

theorem lowerBound_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 2 < 2 ^ w)
    (hp : p.procs[f]? = some lowerBound) : Meets w p f lowerBoundSpec := by
  sep_enter ⟨xs, k⟩
  sep_run
  sep_while (fun (q : ℕ × ℕ × ℕ) => (⟨[a, xs.length, k, q.1, q.2.1, q.2.2],
      q.1 ≤ q.2.1 ∧ q.2.1 ≤ xs.length ∧ (∀ j < q.1, xs.getD j 0 < k) ∧
        (∀ j, q.2.1 ≤ j → j < xs.length → k ≤ xs.getD j 0),
      24 * (q.2.1 - q.1) + 6, [Assn.list a xs]⟩ : SInv))
    (fun q => q.2.1 - q.1) with ⟨lo, hi, mid⟩
  · sep_run
    · intro j hj
      have hm : xs.getD mid_1 0 < k := by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact hcond_1
      rcases Nat.lt_or_ge j lo with hl | hl
      · exact hinv_2 j hl
      · exact lt_of_le_of_lt (h j mid_1 (by wr_omega) (by wr_omega)) hm
    · intro j hj hjn
      have hm : k ≤ xs.getD mid_1 0 := by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact hcond_1
      exact le_trans hm (h mid_1 j hj hjn)
  · sep_run
    intro j hj hjn
    exact hinv_3 j (by wr_omega) hjn

/-! ### Allocation from the tank, and a call -/

wram_def dup (cp : ℕ) (src, len, h) {
  r := cp(src, h, len)
  return h + len
}

/-- Copy the list `xs` at `s` to a new block taken from the tank at `h`; return the new heap
pointer `h + n`. -/
def dupSpec (w : ℕ) : Spec (List ℕ × ℕ) where
  pre := fun (xs, m) args => ⨆ (s : ℕ) (h : ℕ),
    ⌜args = [s, xs.length, h] ∧ h + xs.length < 2 ^ w⌝ *
      Assn.list s xs * Assn.tank h (xs.length + m) * $ (17 * xs.length + 30)
  post := fun (xs, m) args v => ⨆ (s : ℕ) (h : ℕ),
    ⌜args = [s, xs.length, h] ∧ v = h + xs.length⌝ *
      Assn.list s xs * Assn.list h xs * Assn.tank (h + xs.length) m

theorem dup_meets {w : ℕ} {p : Program} {f cp : ℕ} (hp : p.procs[f]? = some (dup cp))
    (hcp : Meets w p cp copyWordsSpec) : Meets w p f (dupSpec w) := by
  sep_enter ⟨xs, m⟩
  sep_apply Assn.tank_take h xs.length m
  sep_run

/-! ### A linked list -/

/-- A linked list segment from `p` to `q`: each node is two cells, the value and the address
of the next node. -/
def lseg : ℕ → ℕ → List ℕ → Assn
  | p, q, [] => ⌜p = q⌝
  | p, q, x :: xs => ⨆ n, ⌜p ≠ 0⌝ * (p ↦ x) * (p + 1 ↦ n) * lseg n q xs

/-- A list at a nonzero address has a first node. -/
theorem lseg_open {p : ℕ} {l : List ℕ} (hp : p ≠ 0) :
    lseg p 0 l ≤ (⨆ n, ⌜l ≠ []⌝ * (p ↦ l.headD 0) * (p + 1 ↦ n) * lseg n 0 l.tail) * Assn.gc := by
  cases l with
  | nil => intro _ _ h; simp [lseg] at h; exact absurd h.1 hp
  | cons x xs => simp only [lseg, List.headD_cons, List.tail_cons]; sep_entail

/-- A list at address `0` is empty. -/
theorem lseg_zero {l : List ℕ} : lseg 0 0 l ≤ ⌜l = []⌝ * Assn.gc := by
  cases l with
  | nil => simp only [lseg]; sep_entail
  | cons x xs => simp only [lseg]; sep_entail

/-- A node at the end of a segment. -/
theorem lseg_snoc {p n x : ℕ} (hp : p ≠ 0) (h : ℕ) (pre : List ℕ) :
    lseg h p pre * (p ↦ x) * (p + 1 ↦ n) ≤ lseg h n (pre ++ [x]) * Assn.gc := by
  induction pre generalizing h with
  | nil => simp only [lseg, List.nil_append]; sep_entail
  | cons y ys ih =>
    simp only [lseg, List.cons_append]
    conv_lhs => rw [Assn.iSup_mul, Assn.iSup_mul]
    refine Assn.iSup_le_iff'.2 fun m => ?_
    calc ⌜h ≠ 0⌝ * (h ↦ y) * (h + 1 ↦ m) * lseg m p ys * (p ↦ x) * (p + 1 ↦ n)
        = ⌜h ≠ 0⌝ * (h ↦ y) * (h + 1 ↦ m) * (lseg m p ys * (p ↦ x) * (p + 1 ↦ n)) := by ac_rfl
      _ ≤ ⌜h ≠ 0⌝ * (h ↦ y) * (h + 1 ↦ m) * (lseg m n (ys ++ [x]) * Assn.gc) :=
        Assn.mul_le_mul_of_le le_rfl (ih m)
      _ ≤ _ := by sep_entail

/-- `lseg_snoc` for a prefix of a list. -/
theorem lseg_snoc_take {p n : ℕ} {xs : List ℕ} {k : ℕ} (hp : p ≠ 0) (hk : k < xs.length)
    (h : ℕ) : lseg h p (xs.take k) * (p ↦ (xs.drop k).headD 0) * (p + 1 ↦ n) ≤
      lseg h n (xs.take (k + 1)) * Assn.gc := by
  have : xs.take (k + 1) = xs.take k ++ [(xs.drop k).headD 0] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hk, List.drop_eq_getElem_cons hk]; rfl
  rw [this]; exact lseg_snoc hp h _

theorem sum_take_succ {xs : List ℕ} {k : ℕ} (hk : k < xs.length) :
    (xs.take (k + 1)).sum = (xs.take k).sum + (xs.drop k).headD 0 := by
  rw [List.take_add_one, List.sum_append, List.getElem?_eq_getElem hk,
    List.drop_eq_getElem_cons hk]; simp [List.getElem?_eq_getElem hk]

theorem sum_take_le (xs : List ℕ) (k : ℕ) : (xs.take k).sum ≤ xs.sum := by
  have := List.sum_take_add_sum_drop xs k; wr_omega

wram_def sumList (head) {
  s := 0
  cur := head
  while cur {
    s := s + mem[cur]
    cur := mem[cur + 1]
  }
  return s
}

/-- The sum of the linked list at `h`. The sum must be a word. -/
def sumListSpec (w : ℕ) : Spec (List ℕ) where
  pre xs args := ⨆ h, ⌜args = [h] ∧ xs.sum < 2 ^ w⌝ * lseg h 0 xs * $ (19 * xs.length + 13)
  post xs args v := ⨆ h, ⌜args = [h] ∧ v = xs.sum⌝ * lseg h 0 xs

theorem sumList_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some sumList) :
    Meets w p f (sumListSpec w) := by
  sep_enter xs
  sep_run
  -- the index: the number of nodes seen, and the current node
  sep_while (fun (q : ℕ × ℕ) => (⟨[h, (xs.take q.1).sum, q.2], q.1 ≤ xs.length,
      19 * (xs.length - q.1) + 6, [lseg h q.2 (xs.take q.1), lseg q.2 0 (xs.drop q.1)]⟩ : SInv))
    (fun q => xs.length - q.1) from (0, h) with ⟨k, cur⟩
  · sep_apply lseg_open hcond
    have hk : k < xs.length := by rw [Ne, List.drop_eq_nil_iff] at h_2; wr_omega
    sep_run
    · rw [← sum_take_succ hk]; exact lt_of_le_of_lt (sum_take_le xs _) h_1
    · sep_apply lseg_snoc_take hcond hk h
      sep_entail
  · sep_apply lseg_zero
    sep_run
    · exact List.take_of_length_le (by rw [List.drop_eq_nil_iff] at h_2; wr_omega)
    · rw [List.take_of_length_le (by rw [List.drop_eq_nil_iff] at h_2; wr_omega)]
  · simp only [List.take_zero, lseg]; sep_entail

/-! ### A long straight-line body -/

/-- 60 assignments and 20 stores on 12 registers, with operations whose results are words
without side conditions. -/
wram_def straight (p0, p1, p2, p3, x) {
  r0 := x - r0
  r1 := r2 &&& r5
  r2 := r5 ||| r2
  mem[p0] := r0
  r3 := r0 ^^^ x
  r4 := r3 >>> r4
  r5 := r6 / r1
  mem[p1] := r1
  r6 := r1 % r6
  r0 := r4 < r3
  r1 := x == r0
  mem[p2] := r2
  r2 := mem[p1] - r2
  r3 := r5 &&& r2
  r4 := r0 ||| x
  mem[p3] := r3
  r5 := r3 ^^^ r4
  r6 := r6 >>> r1
  r0 := r1 / r6
  mem[p0] := r4
  r1 := r4 % r3
  r2 := x < r0
  r3 := r2 == r5
  mem[p1] := r5
  r4 := r5 - r2
  r5 := mem[p3] &&& r0
  r6 := r3 ||| r4
  mem[p2] := r6
  r0 := r6 ^^^ r1
  r1 := r1 >>> r6
  r2 := r4 / r3
  mem[p3] := r0
  r3 := x % r0
  r4 := r2 < r5
  r5 := r5 == r2
  mem[p0] := r1
  r6 := r0 - x
  r0 := r3 &&& r4
  r1 := mem[p1] ||| r6
  mem[p1] := r2
  r2 := r1 ^^^ r6
  r3 := r4 >>> r3
  r4 := x / r0
  mem[p2] := r3
  r5 := r2 % r5
  r6 := r5 < r2
  r0 := r0 == x
  mem[p3] := r4
  r1 := r3 - r4
  r2 := r6 &&& r1
  r3 := r1 ||| r6
  mem[p0] := r5
  r4 := mem[p3] ^^^ r4
  r5 := x >>> r0
  r6 := r2 / r5
  mem[p1] := r6
  r0 := r5 % r2
  r1 := r0 < x
  r2 := r3 == r4
  mem[p2] := r0
  r3 := r6 - r1
  r4 := r1 &&& r6
  r5 := r4 ||| r3
  mem[p3] := r1
  r6 := x ^^^ r0
  r0 := mem[p1] >>> r2
  r1 := r5 / r2
  mem[p0] := r2
  r2 := r0 % x
  r3 := r3 < r4
  r4 := r6 == r1
  mem[p1] := r3
  r5 := r1 - r6
  r6 := r4 &&& r3
  r0 := x ||| r0
  mem[p2] := r4
  r1 := r2 ^^^ r5
  r2 := r5 >>> r2
  r3 := mem[p3] / r0
  mem[p3] := r5
  return 0
}

/-- Four cells at `q₀, …, q₃`; at the end they hold some values. -/
def straightSpec : Spec (ℕ × ℕ × ℕ × ℕ) where
  pre := fun (v₀, v₁, v₂, v₃) args => ⨆ (q₀ : ℕ) (q₁ : ℕ) (q₂ : ℕ) (q₃ : ℕ) (y : ℕ),
    ⌜args = [q₀, q₁, q₂, q₃, y]⌝ * (q₀ ↦ v₀) * (q₁ ↦ v₁) * (q₂ ↦ v₂) * (q₃ ↦ v₃) * $ 1000
  post := fun _ args v => ⨆ (q₀ : ℕ) (q₁ : ℕ) (q₂ : ℕ) (q₃ : ℕ) (y : ℕ) (u₀ : ℕ) (u₁ : ℕ)
    (u₂ : ℕ) (u₃ : ℕ), ⌜args = [q₀, q₁, q₂, q₃, y] ∧ v = 0⌝ * (q₀ ↦ u₀) * (q₁ ↦ u₁) *
      (q₂ ↦ u₂) * (q₃ ↦ u₃)

theorem straight_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some straight) : Meets w p f straightSpec := by
  sep_enter ⟨v₀, v₁, v₂, v₃⟩
  sep_run

/-! ### A cost up to a constant -/

/-- `fillZeroSpec` with the cost `K * (n + 1)`. -/
def fillZeroSpecK (w K : ℕ) : Spec (List ℕ) where
  pre xs args := ⨆ a, ⌜args = [a, xs.length] ∧ a + xs.length < 2 ^ w⌝ * Assn.list a xs *
    $ (K * (xs.length + 1))
  post := (fillZeroSpec w).post

theorem fillZero_meets_linear {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some fillZero) : ∃ K, Meets w p f (fillZeroSpecK w K) := by
  obtain ⟨K, hK⟩ : Dominated (fun n => 14 * n + 12) (fun n => n + 1) := by wram_dominated
  refine ⟨K, (fillZero_meets hw hp).conseq (fun xs _ => ?_) (fun _ _ _ => Assn.le_mul_gc _)⟩
  simp only [fillZeroSpecK, fillZeroSpec]
  sep_entail
  have : (14 * xs.length + 12 : ℤ) ≤ K * (xs.length + 1) := by exact_mod_cast hK xs.length
  wr_omega

end WordRAM.ExecTests
