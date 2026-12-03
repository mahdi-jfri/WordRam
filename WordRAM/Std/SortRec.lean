module

public import WordRAM.Std.Sort

/-!
# Sorting records by one key field

A record of width `m` is a list of `m` numbers, and a list `L` of records lies in memory as the
flat list `L.flatten` (`Uniform m L` says that every record has `m` fields). The key is field
`kf < m`, and `keyLe kf` compares two records by their keys.

* `mergeRec (a, n₁, b, n₂, d, m, kf)`: merges two lists of records into a third one, as
  `List.merge` with `keyLe kf` does. A record is moved by a call of `copySlice`; the loop keeps
  the offsets `i * m` and `j * m` in registers, so the program has no multiplication in the loop.
  Cost `O((m + 1) * (n₁ + n₂ + 1))`.
* `msortRec (a, t, n, m, kf)`: the merge sort of `Sort.lean` on records, with a buffer of `n * m`
  cells at `t`. Its result is `L.mergeSort (keyLe kf)`, which is sorted by the key, a permutation
  of `L`, and stable: the records of one key keep their order (`mergeSort_keyLe`). Cost
  `O((m + 1) * (n * Nat.clog 2 n + n + 1))`.
* `sortRec (a, n, m, kf, h)`: takes the buffer from the tank at `h`, calls `msortRec`, and
  returns `h + n * m`. `sortedRecSpec` states its post without `List.mergeSort`.

The module `sortRecMod` holds the bodies by name; it calls `copy` and `copySlice` of `arrayMod`.
-/

@[expose] public section

open WordRAM.Sep

namespace WordRAM.Std

/-! ### Lists of records of one width -/

section Flat

variable {α : Type*} {m : ℕ}

/-- Every record of `L` has `m` fields. -/
def Uniform (m : ℕ) (L : List (List α)) : Prop := ∀ r ∈ L, r.length = m

theorem Uniform.length_flatten {L : List (List α)} (h : Uniform m L) :
    L.flatten.length = L.length * m := by
  induction L with
  | nil => simp
  | cons r L ih =>
    simp only [List.flatten_cons, List.length_append, List.length_cons]
    rw [h r (by simp), ih fun s hs => h s (by simp [hs])]; ring

theorem Uniform.drop_flatten {L : List (List α)} (h : Uniform m L) (i : ℕ) :
    L.flatten.drop (i * m) = (L.drop i).flatten := by
  induction L generalizing i with
  | nil => simp
  | cons r L ih =>
    cases i with
    | zero => simp
    | succ i =>
      have hr : r.length = m := h r (by simp)
      have e : (r ++ L.flatten).drop (m + i * m) = L.flatten.drop (i * m) := by
        simp [List.drop_append, hr]
      rw [List.flatten_cons, Nat.succ_mul, Nat.add_comm, e,
        ih (fun s hs => h s (by simp [hs])), List.drop_succ_cons]

theorem Uniform.take_flatten {L : List (List α)} (h : Uniform m L) (i : ℕ) :
    L.flatten.take (i * m) = (L.take i).flatten := by
  induction L generalizing i with
  | nil => simp
  | cons r L ih =>
    cases i with
    | zero => simp
    | succ i =>
      have hr : r.length = m := h r (by simp)
      have e : (r ++ L.flatten).take (m + i * m) = r ++ L.flatten.take (i * m) := by
        simp [List.take_append, hr]
      rw [List.flatten_cons, Nat.succ_mul, Nat.add_comm, e,
        ih (fun s hs => h s (by simp [hs])), List.take_succ_cons, List.flatten_cons]

/-- The `m` cells of record `i`. -/
theorem Uniform.slice {L : List (List α)} (h : Uniform m L) {i : ℕ} (hi : i < L.length) :
    (L.flatten.drop (i * m)).take m = L[i] := by
  rw [h.drop_flatten, List.drop_eq_getElem_cons hi, List.flatten_cons,
    ← h L[i] (List.getElem_mem hi), List.take_left]

/-- Field `t` of record `i`. -/
theorem Uniform.getElem_flatten {L : List (List α)} (h : Uniform m L) {i t : ℕ}
    (hi : i < L.length) (ht : t < m) (hk : i * m + t < L.flatten.length) :
    L.flatten[i * m + t] = L[i][t]'(by rw [h L[i] (List.getElem_mem hi)]; exact ht) := by
  have e : L.flatten[i * m + t] = (L.flatten.drop (i * m))[t]'(by rw [List.length_drop]; wr_omega) := by
    rw [List.getElem_drop]
  rw [e]
  simp only [h.drop_flatten, List.drop_eq_getElem_cons hi, List.flatten_cons]
  rw [List.getElem_append_left]

/-- The first `k + 1` records, from the first `k`. -/
theorem Uniform.take_succ_flatten {L : List (List α)} (h : Uniform m L) {k : ℕ}
    (hk : k < L.length) : L.flatten.take ((k + 1) * m) = L.flatten.take (k * m) ++ L[k] := by
  have e : L.take (k + 1) = L.take k ++ [L[k]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hk]; rfl
  rw [h.take_flatten, h.take_flatten, e, List.flatten_append, List.flatten_singleton]

theorem Uniform.perm {L L' : List (List α)} (h : Uniform m L) (hp : L'.Perm L) : Uniform m L' :=
  fun r hr => h r (hp.mem_iff.1 hr)

/-- The key of record `i`, read in the flat list. -/
theorem Uniform.getD_key {L : List (List α)} (h : Uniform m L) {i kf : ℕ} (d : α)
    (hi : i < L.length) (hkf : kf < m) (hk : i * m + kf < L.flatten.length) :
    L[i].getD kf d = L.flatten[i * m + kf] := by
  rw [h.getElem_flatten hi hkf hk, List.getD_eq_getElem]

theorem Uniform.take {L : List (List α)} (h : Uniform m L) (k : ℕ) : Uniform m (L.take k) :=
  fun r hr => h r (List.mem_of_mem_take hr)

theorem Uniform.drop {L : List (List α)} (h : Uniform m L) (k : ℕ) : Uniform m (L.drop k) :=
  fun r hr => h r (List.mem_of_mem_drop hr)

theorem Uniform.merge {L L' : List (List α)} {le : List α → List α → Bool} (h : Uniform m L)
    (h' : Uniform m L') : Uniform m (L.merge L' le) := fun r hr => by
  rcases List.mem_merge.1 hr with hr | hr
  · exact h r hr
  · exact h' r hr

theorem Uniform.append {L L' : List (List α)} (h : Uniform m L) (h' : Uniform m L') :
    Uniform m (L ++ L') := fun r hr => by
  rcases List.mem_append.1 hr with hr | hr
  · exact h r hr
  · exact h' r hr


/-- The store of one record in a loop that writes the merge `M` record by record over `D`:
at offset `o = k * m`, the record `M[k]` goes to the cells `o, …, o + m - 1`. -/
theorem Uniform.store {M : List (List α)} {D : List α} (hU : Uniform m M) {k o : ℕ}
    (hk : k < M.length) (ho : o = k * m) {r : List α}
    (hr : M[k] = r) :
    (M.flatten.take o ++ D.drop o).take o ++ (r ++ (M.flatten.take o ++ D.drop o).drop (o + m)) =
      M.flatten.take (o + m) ++ D.drop (o + m) := by
  subst ho
  have hk' : k * m + m ≤ M.length * m := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hk
  have hl : (M.flatten.take (k * m)).length = k * m := by
    rw [List.length_take, hU.length_flatten]; wr_omega
  have e : (M.flatten.take (k * m) ++ D.drop (k * m)).drop (k * m + m) = D.drop (k * m + m) := by
    rw [List.drop_append, hl, List.drop_eq_nil_of_le (by wr_omega), List.nil_append, List.drop_drop]
    congr 1; wr_omega
  rw [List.take_left' hl, e, show k * m + m = (k + 1) * m by rw [Nat.succ_mul],
    hU.take_succ_flatten hk, hr, List.append_assoc]

/-- The store of a step of a record merge that takes the next record of the right list. -/
theorem merge_store_right {L₁ L₂ : List (List α)} {le : List α → List α → Bool} {D : List α}
    {i j : ℕ} (h₁ : Uniform m L₁) (h₂ : Uniform m L₂)
    (hM : (L₁.merge L₂ le).drop (i + j) = (L₁.drop i).merge (L₂.drop j) le)
    (hj : j < L₂.length) (hlt : ∀ hi : i < L₁.length, ¬ le L₁[i] L₂[j]) :
    ((L₁.merge L₂ le).flatten.take (i * m + j * m) ++ D.drop (i * m + j * m)).take (i * m + j * m) ++
        ((L₂.flatten.drop (j * m)).take m ++
          ((L₁.merge L₂ le).flatten.take (i * m + j * m) ++ D.drop (i * m + j * m)).drop
            (i * m + j * m + m)) =
      (L₁.merge L₂ le).flatten.take (i * m + j * m + m) ++ D.drop (i * m + j * m + m) := by
  obtain ⟨hk, hv, -⟩ := merge_step_right hM hj hlt
  refine Uniform.store (h₁.merge h₂) hk (by rw [Nat.add_mul]) ?_
  rw [hv, h₂.slice hj]

/-- The store of a step of a record merge that takes the next record of the left list. -/
theorem merge_store_left {L₁ L₂ : List (List α)} {le : List α → List α → Bool} {D : List α}
    {i j : ℕ} (h₁ : Uniform m L₁) (h₂ : Uniform m L₂)
    (hM : (L₁.merge L₂ le).drop (i + j) = (L₁.drop i).merge (L₂.drop j) le)
    (hi : i < L₁.length) (hle : ∀ hj : j < L₂.length, le L₁[i] L₂[j]) :
    ((L₁.merge L₂ le).flatten.take (i * m + j * m) ++ D.drop (i * m + j * m)).take (i * m + j * m) ++
        ((L₁.flatten.drop (i * m)).take m ++
          ((L₁.merge L₂ le).flatten.take (i * m + j * m) ++ D.drop (i * m + j * m)).drop
            (i * m + j * m + m)) =
      (L₁.merge L₂ le).flatten.take (i * m + j * m + m) ++ D.drop (i * m + j * m + m) := by
  obtain ⟨hk, hv, -⟩ := merge_step_left hM hi hle
  refine Uniform.store (h₁.merge h₂) hk (by rw [Nat.add_mul]) ?_
  rw [hv, h₁.slice hi]

end Flat

/-! ### Merging two lists of records by one key field -/

/-- The order of records by field `kf`. With it, `List.merge` and `List.mergeSort` are stable:
records with equal keys keep their order. -/
def keyLe (kf : ℕ) (r s : List ℕ) : Bool := decide (r.getD kf 0 ≤ s.getD kf 0)

wram_def mergeRec (cs : ℕ) (a, n1, b, n2, d, m, kf) {
  N1 := n1 * m
  N2 := n2 * m
  p := 0
  q := 0
  while p + q < N1 + N2 {
    if p < N1 {
      if q < N2 {
        if mem[b + q + kf] < mem[a + p + kf] {
          r := cs(b, q, d, p + q, m)
          q := q + m
        } else {
          r := cs(a, p, d, p + q, m)
          p := p + m
        }
      } else {
        r := cs(a, p, d, p + q, m)
        p := p + m
      }
    } else {
      r := cs(b, q, d, p + q, m)
      q := q + m
    }
  }
  return 0
}

/-- `mergeRec` merges the records `L₁` at `a` and `L₂` at `b`, all of width `m`, by field `kf`,
into the cells `D` at `d`. -/
def mergeRecSpec (w : ℕ) : Spec (List (List ℕ) × List (List ℕ) × List ℕ × ℕ × ℕ) where
  pre := fun (L₁, L₂, D, m, kf) args => ⨆ (a : ℕ) (b : ℕ) (d : ℕ),
    ⌜args = [a, L₁.length, b, L₂.length, d, m, kf] ∧ Uniform m L₁ ∧ Uniform m L₂ ∧ kf < m ∧
      D.length = (L₁.length + L₂.length) * m ∧ (L₁.length + L₂.length) * m < 2 ^ w ∧
      1 < 2 ^ w⌝ * Assn.list a L₁.flatten * Assn.list b L₂.flatten * Assn.list d D
  post := fun (L₁, L₂, _, m, kf) args v => ⨆ (a : ℕ) (b : ℕ) (d : ℕ),
    ⌜args = [a, L₁.length, b, L₂.length, d, m, kf] ∧ v = 0⌝ *
      Assn.list a L₁.flatten * Assn.list b L₂.flatten * Assn.list d (L₁.merge L₂ (keyLe kf)).flatten

theorem mergeRec_meets {w : ℕ} {p : Program} {f cs Kc : ℕ}
    (hp : p.procs[f]? = some (mergeRec cs))
    (hcs : Meets w p cs ((copySliceSpec w).withCost fun x _ => Kc * (x.2.2.2.2 + 1))) :
    Meets w p f ((mergeRecSpec w).withCost fun x _ =>
      (Kc * (x.2.2.2.1 + 1) + 50) * (x.1.length + x.2.1.length) + 30) := by
  sep_enter ⟨L₁, L₂, D, m, kf⟩
  have hM : (L₁.merge L₂ (keyLe kf)).length = L₁.length + L₂.length := List.length_merge ..
  have hm : 0 < m := by wr_omega
  have hN : L₁.length * m + L₂.length * m < 2 ^ w := by rw [← Nat.add_mul]; exact h_4
  have hU : Uniform m (L₁.merge L₂ (keyLe kf)) := h.merge h_1
  have hMf : (L₁.merge L₂ (keyLe kf)).flatten.length = L₁.length * m + L₂.length * m := by
    rw [hU.length_flatten, hM, Nat.add_mul]
  sep_run
  sep_while (fun q : ℕ × ℕ => (⟨[a, L₁.length, b, L₂.length, d, m, kf, L₁.length * m,
      L₂.length * m, q.1 * m, q.2 * m, 0],
      q.1 ≤ L₁.length ∧ q.2 ≤ L₂.length ∧
        (L₁.merge L₂ (keyLe kf)).drop (q.1 + q.2) =
          (L₁.drop q.1).merge (L₂.drop q.2) (keyLe kf),
      (Kc * (m + 1) + 50) * (L₁.length + L₂.length - (q.1 + q.2)) + 10,
      [Assn.list a L₁.flatten, Assn.list b L₂.flatten,
        Assn.list d ((L₁.merge L₂ (keyLe kf)).flatten.take (q.1 * m + q.2 * m) ++
          D.drop (q.1 * m + q.2 * m))]⟩ : SInv))
    (fun q => L₁.length + L₂.length - (q.1 + q.2)) from (0, 0) with ⟨i, j⟩
  · have hl₁ := h.length_flatten
    have hl₂ := h_1.length_flatten
    have hDl : ((L₁.merge L₂ (keyLe kf)).flatten.take (i * m + j * m) ++
        D.drop (i * m + j * m)).length = L₁.length * m + L₂.length * m := by
      have : i * m + j * m ≤ L₁.length * m + L₂.length * m := by wr_omega
      simp only [List.length_append, List.length_take, List.length_drop, hMf]
      rw [Nat.add_mul] at h_3; wr_omega
    have hij : i + j < L₁.length + L₂.length := by
      rw [← Nat.add_mul, ← Nat.add_mul] at hcond; exact (Nat.mul_lt_mul_right hm).1 hcond
    have him : i * m ≤ L₁.length * m := Nat.mul_le_mul_right _ hinv
    have hjm : j * m ≤ L₂.length * m := Nat.mul_le_mul_right _ hinv_1
    sep_step
    · have hi : i < L₁.length := (Nat.mul_lt_mul_right hm).1 hcond_1
      have hi' : i * m + m ≤ L₁.length * m := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi
      sep_step
      · have hj : j < L₂.length := (Nat.mul_lt_mul_right hm).1 hcond_2
        have hj' : j * m + m ≤ L₂.length * m := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
        have hk₁ : i * m + kf < L₁.flatten.length := by wr_omega
        have hk₂ : j * m + kf < L₂.flatten.length := by wr_omega
        have e₁ := h.getD_key 0 hi h_2 hk₁
        have e₂ := h_1.getD_key 0 hj h_2 hk₂
        sep_step
        · have hkey : ∀ _ : i < L₁.length, ¬ keyLe kf L₁[i] L₂[j] := fun _ => by
            simp only [keyLe, e₁, e₂, decide_eq_true_eq, not_le]; exact hcond_3
          sep_step
          sep_run
          sep_exists (i, j + 1)
          · rw [Nat.add_one_mul, ← Nat.add_assoc]; exact merge_store_right h h_1 hinv_2 hj hkey
          · rw [← Nat.add_assoc]; exact (merge_step_right hinv_2 hj hkey).2.2
        · have hkey : ∀ _ : j < L₂.length, keyLe kf L₁[i] L₂[j] := fun _ => by
            simp only [keyLe, e₁, e₂, decide_eq_true_eq]; exact hcond_3
          sep_step
          sep_run
          sep_exists (i + 1, j)
          · rw [Nat.add_one_mul, Nat.add_right_comm (i * m) m (j * m)]
            exact merge_store_left h h_1 hinv_2 hi hkey
          · exact (merge_step_left hinv_2 hi hkey).2.2
      · have hj : L₂.length ≤ j := Nat.le_of_mul_le_mul_right hcond_2 hm
        have hkey : ∀ hj : j < L₂.length, keyLe kf L₁[i] L₂[j] := fun h => absurd h (by wr_omega)
        sep_step
        sep_run
        sep_exists (i + 1, j)
        · rw [Nat.add_one_mul, Nat.add_right_comm (i * m) m (j * m)]
          exact merge_store_left h h_1 hinv_2 hi hkey
        · exact (merge_step_left hinv_2 hi hkey).2.2
    · have hi : L₁.length ≤ i := Nat.le_of_mul_le_mul_right hcond_1 hm
      have hj : j < L₂.length := by wr_omega
      have hj' : j * m + m ≤ L₂.length * m := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
      have hkey : ∀ hi : i < L₁.length, ¬ keyLe kf L₁[i] L₂[j] := fun h => absurd h (by wr_omega)
      sep_step
      sep_run
      sep_exists (i, j + 1)
      · rw [Nat.add_one_mul, ← Nat.add_assoc]; exact merge_store_right h h_1 hinv_2 hj hkey
      · rw [← Nat.add_assoc]; exact (merge_step_right hinv_2 hj hkey).2.2
  · have hij : L₁.length + L₂.length ≤ i + j := by
      rw [← Nat.add_mul, ← Nat.add_mul] at hcond; exact Nat.le_of_mul_le_mul_right hcond hm
    obtain rfl : i = L₁.length := by wr_omega
    obtain rfl : j = L₂.length := by wr_omega
    sep_run
    exact take_append_drop_eq (by wr_omega) (by rw [h_3, Nat.add_mul])

theorem mergeRec_meetsO {w : ℕ} {p : Program} {f cs : ℕ} (hp : p.procs[f]? = some (mergeRec cs))
    (hcs : MeetsO w p cs (copySliceSpec w) fun x _ => x.2.2.2.2 + 1) :
    MeetsO w p f (mergeRecSpec w) fun x _ => (x.2.2.2.1 + 1) * (x.1.length + x.2.1.length + 1) :=
  MeetsO.of_callee hcs fun K hK => ⟨_, mergeRec_meets hp hK, by wram_dominated⟩

/-! ### Merge sort of records -/

wram_def msortRec (mg cp ms : ℕ) (a, t, n, m, kf) {
  if n < 2 { return 0 }
  k := n - n / 2
  o := k * m
  r := ms(a, t, k, m, kf)
  r := ms(a + o, t + o, n - k, m, kf)
  r := mg(a, k, a + o, n - k, t, m, kf)
  r := cp(t, a, n * m)
  return 0
}

/-- `msortRec` sorts the records `L` at `a`, all of width `m`, by field `kf`, with a buffer of
`n * m` cells at `t`. The result is `L.mergeSort (keyLe kf)`, so the sort is stable. -/
def msortRecSpec (w : ℕ) : Spec (List (List ℕ) × List ℕ × ℕ × ℕ) where
  pre := fun (L, bs, m, kf) args => ⨆ (a : ℕ) (t : ℕ),
    ⌜args = [a, t, L.length, m, kf] ∧ Uniform m L ∧ kf < m ∧ bs.length = L.length * m ∧
      L.length * m < 2 ^ w ∧ 2 < 2 ^ w⌝ * Assn.list a L.flatten * Assn.list t bs
  post := fun (L, _, m, kf) args v => ⨆ (a : ℕ) (t : ℕ) (bs : List ℕ),
    ⌜args = [a, t, L.length, m, kf] ∧ v = 0 ∧ bs.length = L.length * m⌝ *
      Assn.list a (L.mergeSort (keyLe kf)).flatten * Assn.list t bs

/-- Records side by side, split after `k` of them. -/
theorem list_split_rec (a : ℕ) {L : List (List ℕ)} {m : ℕ} (hU : Uniform m L) {k : ℕ}
    (hk : k ≤ L.length) :
    Assn.list a L.flatten =
      Assn.list a (L.take k).flatten * Assn.list (a + k * m) (L.drop k).flatten := by
  conv_lhs => rw [← List.take_append_drop k L]
  rw [List.flatten_append, Assn.list_append, (hU.take k).length_flatten, List.length_take,
    Nat.min_eq_left hk]

/-- The recursion of the cost of `msortRec`: the cost of `msort` times `m + 1`. -/
theorem msortRecCost_step {n m : ℕ} (Km Kc : ℕ) (hn : 2 ≤ n) (hm : 0 < m) :
    (m + 1) * msortCost Km Kc (n - n / 2) + (m + 1) * msortCost Km Kc (n / 2) +
        Km * ((m + 1) * (n + 1)) + Kc * (n * m + 1) + 60 ≤ (m + 1) * msortCost Km Kc n := by
  have h₁ := Nat.mul_le_mul_left (m + 1) (msortCost_step Km Kc hn)
  have h₂ : Kc * (n * m + 1) ≤ Kc * ((m + 1) * (n + 1)) := Nat.mul_le_mul_left _ (by wr_nlinarith)
  have h₃ : 60 ≤ (m + 1) * 47 := by wr_omega
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add] at h₁
  have e₁ : (m + 1) * (Km * (n + 1)) = Km * ((m + 1) * (n + 1)) := by ring
  have e₂ : (m + 1) * (Kc * (n + 1)) = Kc * ((m + 1) * (n + 1)) := by ring
  wr_omega

theorem msortRec_meets {w : ℕ} {p : Program} {f mg cp Km Kc : ℕ}
    (hp : p.procs[f]? = some (msortRec mg cp f))
    (hmg : Meets w p mg ((mergeRecSpec w).withCost fun x _ =>
      Km * ((x.2.2.2.1 + 1) * (x.1.length + x.2.1.length + 1))))
    (hcp : Meets w p cp ((copySpec w).withCost fun x _ => Kc * (x.1.length + 1))) :
    Meets w p f ((msortRecSpec w).withCost fun x _ =>
      (x.2.2.1 + 1) * msortCost Km Kc x.1.length) := by
  refine meets_of_below (fun x _ => x.1.length) hp fun N hN => ?_
  sep_enter ⟨L, bs, m, kf⟩
  have hC := le_msortCost Km Kc L.length
  have hC' : 40 ≤ (m + 1) * msortCost Km Kc L.length :=
    le_trans hC (Nat.le_mul_of_pos_left _ (by wr_omega))
  have hl := h_1.length_flatten
  sep_step
  · sep_apply congrArg (fun l => Assn.list a (List.flatten l))
      (mergeSort_short (le := keyLe kf) hcond).symm
    sep_run
  · have hm : 0 < m := by wr_omega
    have hkm : (L.length - L.length / 2) * m ≤ L.length * m := Nat.mul_le_mul_right _ (by wr_omega)
    have hpos : 0 < L.length * m := Nat.mul_pos (by wr_omega) hm
    sep_step
    sep_step
    have hkL : k ≤ L.length := by wr_omega
    have hkm' : k * m ≤ L.length * m := hk ▸ hkm
    have hk₁ : (L.take k).length = k := by simp; wr_omega
    have hk₂ : (L.drop k).length = L.length - k := by simp
    have hbs₁ : (bs.take (k * m)).length = (L.take k).length * m := by
      rw [List.length_take, hk₁, h_3, Nat.min_eq_left hkm']
    have hbs₂ : (bs.drop (k * m)).length = (L.drop k).length * m := by
      simp only [List.length_drop, h_3, hk₂, Nat.sub_mul]
    have hw₁ : (L.take k).length * m < 2 ^ w := by rw [hk₁]; wr_omega
    have hw₂ : (L.drop k).length * m < 2 ^ w := by
      rw [hk₂, Nat.sub_mul]; wr_omega
    have hkm'' : k * m < L.length * m := Nat.mul_lt_mul_of_pos_right (by wr_omega) hm
    have hU₁ := h_1.take k
    have hU₂ := h_1.drop k
    have hf₂ : (L.drop k).flatten.length = L.length * m - k * m := by
      rw [hU₂.length_flatten, hk₂, Nat.sub_mul]
    sep_step
    sep_apply list_split_rec a h_1 (k := k) hkL
    sep_apply list_split t (xs := bs) (h := k * m) (by wr_omega)
    sep_step
    have hs₁l : ((L.take k).mergeSort (keyLe kf)).length = k := by rw [List.length_mergeSort, hk₁]
    have hS₁ : Uniform m ((L.take k).mergeSort (keyLe kf)) := hU₁.perm (List.mergeSort_perm _ _)
    generalize hs₁ : (L.take k).mergeSort (keyLe kf) = s₁ at hs₁l hS₁ ⊢
    sep_step
    have hs₂l : ((L.drop k).mergeSort (keyLe kf)).length = L.length - k := by
      rw [List.length_mergeSort, hk₂]
    have hS₂ : Uniform m ((L.drop k).mergeSort (keyLe kf)) := hU₂.perm (List.mergeSort_perm _ _)
    generalize hs₂ : (L.drop k).mergeSort (keyLe kf) = s₂ at hs₂l hS₂ ⊢
    have hf₂' : s₂.flatten.length = L.length * m - k * m := by
      rw [hS₂.length_flatten, hs₂l, Nat.sub_mul]
    have hb₁ : bs_1.length = k * m := by rw [h_7, hk₁]
    sep_apply list_join t (xs := bs_1) (ys := bs_2) (h := k * m) hb₁
    have hD : (bs_1 ++ bs_2).length = (s₁.length + s₂.length) * m := by
      rw [List.length_append, hb₁, h_9, hk₂, hs₁l, hs₂l]; ring
    have hDw : (s₁.length + s₂.length) * m < 2 ^ w := by
      rw [hs₁l, hs₂l, Nat.add_sub_cancel' hkL]; exact h_4
    sep_step
    sep_apply list_join a (xs := s₁.flatten) (ys := s₂.flatten) (h := k * m)
      (by rw [hS₁.length_flatten, hs₁l])
    have hML : (s₁.merge s₂ (keyLe kf)).flatten.length = L.length * m := by
      rw [(hS₁.merge hS₂).length_flatten, List.length_merge, hs₁l, hs₂l, Nat.add_sub_cancel' hkL]
    have hJ : (s₁.flatten ++ s₂.flatten).length = (s₁.merge s₂ (keyLe kf)).flatten.length := by
      rw [List.length_append, hS₁.length_flatten, hS₂.length_flatten, hML, hs₁l, hs₂l,
        ← Nat.add_mul, Nat.add_sub_cancel' hkL]
    sep_run
    · rw [← hs₁, ← hs₂, mergeSort_halves (le := keyLe kf) L hk]
    · have e₃ : s₁.length + s₂.length = L.length := by wr_omega
      rw [hk₁, hk₂, e₃, hML, hk, show L.length - (L.length - L.length / 2) = L.length / 2 by wr_omega]
      have := msortRecCost_step Km Kc hcond hm
      wr_omega
    -- the pointer of the second half fits in a word
    all_goals simp only [sep_len] at * <;> wr_omega

theorem msortRec_meetsO {w : ℕ} {p : Program} {f mg cp : ℕ}
    (hp : p.procs[f]? = some (msortRec mg cp f))
    (hmg : MeetsO w p mg (mergeRecSpec w)
      fun x _ => (x.2.2.2.1 + 1) * (x.1.length + x.2.1.length + 1))
    (hcp : MeetsO w p cp (copySpec w) fun x _ => x.1.length + 1) :
    MeetsO w p f (msortRecSpec w) fun x _ =>
      (x.2.2.1 + 1) * (x.1.length * Nat.clog 2 x.1.length + x.1.length + 1) := by
  obtain ⟨Km, hKm⟩ := hmg
  obtain ⟨Kc, hKc⟩ := hcp
  refine MeetsO.of_meets (msortRec_meets hp hKm hKc) ⟨2 * (3 * (Km + Kc) + 50), fun xa => ?_⟩
  unfold msortCost
  dsimp only
  calc _ ≤ (xa.1.2.2.1 + 1) * ((3 * (Km + Kc) + 50) *
        (2 * (xa.1.1.length * Nat.clog 2 xa.1.1.length + xa.1.1.length + 1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by wr_omega))
    _ = _ := by ring

/-! ### Sorting records with a buffer from the tank -/

wram_def sortRec (ms : ℕ) (a, n, m, kf, h) {
  r := ms(a, h, n, m, kf)
  return h + n * m
}

/-- `sortRec` sorts the records `L` at `a` by field `kf`, stably. It takes its buffer of
`n * m` cells from the tank at the heap pointer `h`, and returns the new heap pointer. -/
def sortRecSpec (w : ℕ) : Spec (List (List ℕ) × ℕ × ℕ × ℕ) where
  pre := fun (L, m, kf, e) args => ⨆ (a : ℕ) (h : ℕ),
    ⌜args = [a, L.length, m, kf, h] ∧ Uniform m L ∧ kf < m ∧ h + L.length * m < 2 ^ w ∧
      2 < 2 ^ w⌝ * Assn.list a L.flatten * Assn.tank h (L.length * m + e)
  post := fun (L, m, kf, e) args v => ⨆ (a : ℕ) (h : ℕ) (bs : List ℕ),
    ⌜args = [a, L.length, m, kf, h] ∧ v = h + L.length * m ∧ bs.length = L.length * m⌝ *
      Assn.list a (L.mergeSort (keyLe kf)).flatten * Assn.list h bs *
      Assn.tank (h + L.length * m) e

/-- `sortRec` costs what its call of `msortRec` costs, plus `15`. -/
theorem sortRec_meets {w : ℕ} {p : Program} {f ms : ℕ} {T : ℕ → ℕ → ℕ}
    (hp : p.procs[f]? = some (sortRec ms))
    (hms : Meets w p ms ((msortRecSpec w).withCost fun x _ => T x.2.2.1 x.1.length)) :
    Meets w p f ((sortRecSpec w).withCost fun x _ => T x.2.1 x.1.length + 15) := by
  sep_enter ⟨L, m, kf, e⟩
  sep_apply Assn.tank_take h (L.length * m) e
  sep_run

theorem sortRec_meetsO {w : ℕ} {p : Program} {f ms : ℕ} (hp : p.procs[f]? = some (sortRec ms))
    (hms : MeetsO w p ms (msortRecSpec w) fun x _ =>
      (x.2.2.1 + 1) * (x.1.length * Nat.clog 2 x.1.length + x.1.length + 1)) :
    MeetsO w p f (sortRecSpec w) fun x _ =>
      (x.2.1 + 1) * (x.1.length * Nat.clog 2 x.1.length + x.1.length + 1) :=
  MeetsO.of_callee hms fun K hK =>
    ⟨_, sortRec_meets (T := fun m n => K * ((m + 1) * (n * Nat.clog 2 n + n + 1))) hp hK,
      by wram_dominated⟩

/-- The post of `sortRec` in plain terms: the records are sorted by the key, they are a
permutation of the input, and records with equal keys keep their order. -/
theorem mergeSort_keyLe (L : List (List ℕ)) (kf : ℕ) :
    (L.mergeSort (keyLe kf)).Pairwise (fun r s => r.getD kf 0 ≤ s.getD kf 0) ∧
      (L.mergeSort (keyLe kf)).Perm L ∧
      ∀ c, (L.mergeSort (keyLe kf)).filter (fun r => r.getD kf 0 = c) =
        L.filter (fun r => r.getD kf 0 = c) := by
  have trans : ∀ a b c : List ℕ, keyLe kf a b → keyLe kf b c → keyLe kf a c := fun a b c hab hbc => by
    simp only [keyLe, decide_eq_true_eq] at hab hbc ⊢; wr_omega
  have total : ∀ a b : List ℕ, keyLe kf a b || keyLe kf b a := fun a b => by
    simp only [keyLe, Bool.or_eq_true, decide_eq_true_eq]; wr_omega
  refine ⟨(List.pairwise_mergeSort trans total L).imp (by simp [keyLe]), List.mergeSort_perm L _,
    fun c => ?_⟩
  -- the records of key `c`, in input order, are a chain for `keyLe kf`, so they stay a sublist
  have hc : (L.filter fun r => r.getD kf 0 = c).Pairwise (fun r s => keyLe kf r s = true) :=
    List.pairwise_of_forall_mem_list fun r hr s hs => by
      simp only [List.mem_filter, decide_eq_true_eq] at hr hs
      simp only [keyLe, hr.2, hs.2, le_refl, decide_true]
  have hsub := List.sublist_mergeSort trans total hc List.filter_sublist
  have hsub' := hsub.filter (fun r => decide (r.getD kf 0 = c))
  simp only [List.filter_filter, Bool.and_self] at hsub'
  refine (hsub'.eq_of_length ?_).symm
  exact ((List.mergeSort_perm L (keyLe kf)).filter _).length_eq.symm

/-- The specification of `sortRec` that names no sorting function: the records at `a` become a
permutation of `L`, sorted by field `kf`, in which records with equal keys keep their order. -/
def sortedRecSpec (w : ℕ) : Spec (List (List ℕ) × ℕ × ℕ × ℕ) where
  pre := (sortRecSpec w).pre
  post := fun (L, m, kf, e) args v => ⨆ (a : ℕ) (h : ℕ) (bs : List ℕ) (Y : List (List ℕ)),
    ⌜args = [a, L.length, m, kf, h] ∧ v = h + L.length * m ∧ bs.length = L.length * m ∧
      Y.Pairwise (fun r s => r.getD kf 0 ≤ s.getD kf 0) ∧ Y.Perm L ∧
      ∀ c, Y.filter (fun r => r.getD kf 0 = c) = L.filter (fun r => r.getD kf 0 = c)⌝ *
      Assn.list a Y.flatten * Assn.list h bs * Assn.tank (h + L.length * m) e

theorem sortRec_meetsO_sorted {w : ℕ} {p : Program} {f ms : ℕ}
    (hp : p.procs[f]? = some (sortRec ms))
    (hms : MeetsO w p ms (msortRecSpec w) fun x _ =>
      (x.2.2.1 + 1) * (x.1.length * Nat.clog 2 x.1.length + x.1.length + 1)) :
    MeetsO w p f (sortedRecSpec w) fun x _ =>
      (x.2.1 + 1) * (x.1.length * Nat.clog 2 x.1.length + x.1.length + 1) := by
  refine (sortRec_meetsO hp hms).conseq (fun _ _ => Assn.le_mul_gc _)
    fun ⟨L, m, kf, e⟩ args v => ?_
  have hs := mergeSort_keyLe L kf
  sep_entail
  · exact hs.1
  · exact hs.2.1
  · exact hs.2.2

/-! ### The module -/

/-- The procedures of this file, by name. `mergeRec` calls `copySlice` of `arrayMod`;
`msortRec` calls `mergeRec`, itself, and `copy` of `arrayMod`; `sortRec` calls `msortRec`. -/
def sortRecMod : Module String := ⟨[("mergeRec", fun idx => mergeRec (idx "copySlice")),
  ("msortRec", fun idx => msortRec (idx "mergeRec") (idx "copy") (idx "msortRec")),
  ("sortRec", fun idx => sortRec (idx "msortRec"))]⟩

/-- Every procedure of `sortRecMod` meets its specification, with a cost up to a constant, in
every program that places the module and has `copy` and `copySlice` at the indices of their
names. -/
theorem sortRecMod_meetsO {w : ℕ} {p : Program} {idx : String → ℕ} (hp : sortRecMod.Placed p idx)
    (hcopy : MeetsO w p (idx "copy") (copySpec w) fun x _ => x.1.length + 1)
    (hslice : MeetsO w p (idx "copySlice") (copySliceSpec w) fun x _ => x.2.2.2.2 + 1) :
    MeetsO w p (idx "mergeRec") (mergeRecSpec w)
      (fun x _ => (x.2.2.2.1 + 1) * (x.1.length + x.2.1.length + 1)) ∧
    MeetsO w p (idx "msortRec") (msortRecSpec w)
      (fun x _ => (x.2.2.1 + 1) * (x.1.length * Nat.clog 2 x.1.length + x.1.length + 1)) ∧
    MeetsO w p (idx "sortRec") (sortedRecSpec w)
      (fun x _ => (x.2.1 + 1) * (x.1.length * Nat.clog 2 x.1.length + x.1.length + 1)) := by
  have hm := mergeRec_meetsO (hp.get (n := "mergeRec") (b := fun idx => mergeRec (idx "copySlice"))
    (by simp [sortRecMod])) hslice
  have hs := msortRec_meetsO (hp.get (n := "msortRec")
    (b := fun idx => msortRec (idx "mergeRec") (idx "copy") (idx "msortRec"))
    (by simp [sortRecMod])) hm hcopy
  exact ⟨hm, hs, sortRec_meetsO_sorted (hp.get (n := "sortRec")
    (b := fun idx => sortRec (idx "msortRec")) (by simp [sortRecMod])) hs⟩

end WordRAM.Std
