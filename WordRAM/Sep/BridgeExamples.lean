module

public import WordRAM.Sep.Bridge
public import WordRAM.Sep.Examples

/-!
# A test of the bridge from `MeetsContract`

`copyWords_meetsContract` (`WordRAM/CopyWords.lean`) is a first-layer proof. Here it gives:

* `copyWords_meets_specOn`: `Meets` for `(copyWordsContract w).specOn copyWordsCells`, by
  `MeetsContract.meets`. The contract is local to the two ranges, since its pre and its cost do
  not read memory and its post keeps every cell outside `[dst, dst + len)`.
* `copyWords_meets_of_contract`: `Meets` for `copyWordsSpec` of `WordRAM/Sep/Examples.lean`, the
  specification proved there with the rules of the new logic, now from the old proof, by
  `Meets.weaken`.
-/

@[expose] public section

open WordRAM.Sep

namespace WordRAM.Sep.Examples

open WordRAM

/-- The cells that `copyWords` reads and writes: the two ranges. -/
def copyWordsCells : List ℕ → Set ℕ
  | [src, dst, len] => Set.Ico src (src + len) ∪ Set.Ico dst (dst + len)
  | _ => ∅

theorem copyWordsContract_localTo (w : ℕ) : (copyWordsContract w).LocalTo copyWordsCells where
  pre _ _ _ _ h := h
  cost _ _ _ _ _ := le_rfl
  frame := by
    rintro args m v m' - ⟨src, dst, len, rfl, -, -, hkeep⟩ a ha
    refine hkeep a ?_
    simp only [copyWordsCells, Set.mem_union, Set.mem_Ico, not_or, not_and, not_lt] at ha
    by_cases h : dst ≤ a
    · exact Or.inr (ha.2 h)
    · exact Or.inl (by omega)

/-- `copyWords` meets the specification of its contract, from the first-layer proof. -/
theorem copyWords_meets_specOn {w : ℕ} {p : Program} {b : ℕ} (hp : p.HasAt b [copyWords]) :
    Meets w p b ((copyWordsContract w).specOn copyWordsCells) :=
  (copyWords_meetsContract hp).meets (copyWordsContract_localTo w) hp.head

/-- Two lists that are owned together lie in disjoint ranges. -/
private theorem ranges_disjoint {src dst len : ℕ}
    (h : Disjoint (Set.Ico src (src + len)) (Set.Ico dst (dst + len))) :
    dst + len ≤ src ∨ src + len ≤ dst := by
  rcases Nat.eq_zero_or_pos len with rfl | hlen
  · omega
  by_contra hne
  rcases le_total src dst with hsd | hds
  · exact Set.disjoint_left.mp h (show dst ∈ Set.Ico src (src + len) by simp; omega)
      (by simp; omega)
  · exact Set.disjoint_left.mp h (show src ∈ Set.Ico src (src + len) by simp; omega)
      (by simp; omega)

private theorem ranges_disjoint' {src dst len : ℕ} (h : dst + len ≤ src ∨ src + len ≤ dst) :
    Disjoint (Set.Ico src (src + len)) (Set.Ico dst (dst + len)) := by
  rw [Set.disjoint_left]
  intro a ha hb
  simp only [Set.mem_Ico] at ha hb
  omega

/-- **The test.** `copyWordsSpec`, from the first-layer proof `copyWords_meetsContract`. -/
theorem copyWords_meets_of_contract {w : ℕ} {p : Program} {b : ℕ} (hp : p.HasAt b [copyWords]) :
    Meets w p b (copyWordsSpec w) := by
  refine (copyWords_meets_specOn hp).weaken fun ⟨src, dst, l, d⟩ args hargs h c hok hpre => ?_
  simp only [copyWordsSpec, Assn.pure_credits_apply] at hpre
  obtain ⟨⟨rfl, hdlen, hw⟩, hL⟩ := hpre
  set len := l.length with hlen
  set I₁ := Set.Ico src (src + len)
  set I₂ := Set.Ico dst (dst + len)
  rw [Assn.list_eq_cells, Assn.list_eq_cells, hdlen] at hL
  have hdisj : Disjoint I₁ I₂ := Assn.cells_mul_cells_disjoint hL
  -- The named memory: `l` on the first range, `d` elsewhere.
  let m₀ : ℕ → ℕ := fun x => if x ∈ I₁ then l.getD (x - src) 0 else d.getD (x - dst) 0
  have hcells : Assn.cells I₁ (fun x => l.getD (x - src) 0) *
      Assn.cells I₂ (fun x => d.getD (x - dst) 0) = Assn.cells (copyWordsCells [src, dst, len]) m₀ := by
    rw [copyWordsCells, Assn.cells_union hdisj]
    congr 1
    · exact Assn.cells_congr fun x hx => by simp [m₀, hx]
    · exact Assn.cells_congr fun x hx => by simp [m₀, Set.disjoint_right.mp hdisj hx]
  rw [hcells] at hL
  have hown := Heap.addrOk_restrict.mp (hL.1 ▸ hok)
  have hfit : ∀ a, a ∈ [src, dst, len] → a + len ≤ 2 ^ w ∨ a ∉ [src, dst] := by
    intro a _
    by_cases ha : a ∈ [src, dst]
    · left
      rcases Nat.eq_zero_or_pos len with h0 | hpos
      · rw [h0, add_zero]; exact (hargs a (by simp at ha ⊢; tauto)).le
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · have := hown (a + len - 1) (by simp [copyWordsCells]; omega); omega
        · have := hown (a + len - 1) (by simp [copyWordsCells]; omega); omega
    · exact Or.inr ha
  have hsrc := (hfit src (by simp)).resolve_right (by simp)
  have hdst := (hfit dst (by simp)).resolve_right (by simp)
  refine ⟨m₀, ?_, fun v => ?_⟩
  · simp only [Contract.specOn, Assn.pure_credits_apply]
    exact ⟨⟨src, dst, len, rfl, hw, hsrc, hdst, ranges_disjoint hdisj⟩, hL⟩
  · -- The post: the second range now holds `l`, and the first is unchanged.
    refine Assn.iSup_le_iff'.mpr fun m₁ => Assn.pure_mul_le.mpr ?_
    rintro ⟨m, hm, ⟨s₀, d₀, n₀, he, -, -, -, hnov⟩, ⟨src', dst', len', he', rfl, hcopy, hkeep⟩⟩
    simp only [List.cons.injEq] at he he'
    obtain ⟨rfl, rfl, rfl, -⟩ := he
    obtain ⟨rfl, rfl, rfl, -⟩ := he'
    have hdisj' := ranges_disjoint' hnov
    refine le_trans (le_of_eq ?_) (Assn.le_mul_gc _)
    simp only [copyWordsSpec, Assn.pure_true, one_mul]
    rw [copyWordsCells, Assn.cells_union hdisj',
      Assn.list_eq_cells, Assn.list_eq_cells]
    congr 1
    · refine Assn.cells_congr fun x hx => ?_
      have hx₂ : x ∉ I₂ := Set.disjoint_left.mp hdisj' hx
      rw [hkeep x (by simp only [I₂, Set.mem_Ico, not_and_or, not_le, not_lt] at hx₂; omega),
        hm x (Or.inl hx)]
      simp [m₀, show x ∈ I₁ from hx]
    · refine Assn.cells_congr fun x hx => ?_
      simp only [Set.mem_Ico] at hx
      have hi : x - dst < len := by omega
      rw [show x = dst + (x - dst) by omega, hcopy _ hi, hm _ (Or.inl (by simp; omega))]
      have hmem : src + (x - dst) ∈ I₁ := by simp [I₁]; omega
      simp [m₀, hmem]

end WordRAM.Sep.Examples
