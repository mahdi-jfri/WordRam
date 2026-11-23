module

public import WordRAM.Sep.Layout
public import WordRAM.Layout
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Set.Basic

/-!
# General layouts

Programs keep their data in memory in a few usual forms. This file gives an assertion for each,
with the lemmas to read, write, split and join it. In the separation logic an assertion owns its
cells, so no lemma of the form "unchanged outside these cells" is needed: the frame rule says it.

* `Assn.cells D m`: the cells of a set `D`, with the contents of a memory `m`. This is the form
  that the bridges from the first layer use (`WordRAM/Sep/Bridge.lean`). A list is the cells of
  an interval (`list_eq_cells`).
* A conjunction over a finite set is `∏ i ∈ s, P i`, since `*` is the product of a commutative
  monoid. One index is taken out with `prod_eq_mul_erase` and put back changed with
  `prod_update`; a list is such a product (`list_eq_prod`).
* `Assn.table a n f`: the values `f 0, …, f (n - 1)` at `a, …, a + n - 1` (the list `tab n f`).
  Reading entry `i` is `table_le_pointsTo`; writing it is `table_eq_mid` followed by
  `table_update`, which gives the table of `Function.update f i v`.
* `Assn.block a n`: `n` cells at `a` with any contents.
* `Assn.seq a l`: a length-prefixed list, the form of `SeqAt`.
* `Assn.vec a cap l`: a list with a capacity (a stack in an array): the length, the elements, and
  the unused cells up to the capacity, owned with any contents. Push and pop are the equations
  `vec_eq_iSup` and `vec_concat`.

Each layout has its word facts (`WordFact.cells`, `WordFact.table`, …) and `NoDebt` lemma.
Records are in `WordRAM/Sep/Record.lean`.
-/

@[expose] public section

open WordRAM.Sep

namespace WordRAM

/-! ### The cells of a set -/

namespace Heap

open Classical in
/-- The heap that owns the cells of `D`, with the contents of `m`. -/
noncomputable def restrict (D : Set ℕ) (m : ℕ → ℕ) : Heap :=
  fun a => if a ∈ D then some (m a) else none

theorem restrict_apply_of_mem {D : Set ℕ} {m : ℕ → ℕ} {a : ℕ} (ha : a ∈ D) :
    restrict D m a = some (m a) := by
  simp [restrict, ha]

theorem restrict_apply_of_not_mem {D : Set ℕ} {m : ℕ → ℕ} {a : ℕ} (ha : a ∉ D) :
    restrict D m a = none := by
  simp [restrict, ha]

theorem restrict_eq_none {D : Set ℕ} {m : ℕ → ℕ} {a : ℕ} : restrict D m a = none ↔ a ∉ D := by
  by_cases ha : a ∈ D
  · simp [restrict_apply_of_mem ha, ha]
  · simp [restrict_apply_of_not_mem ha, ha]

/-- Only the contents on `D` matter. -/
theorem restrict_congr {D : Set ℕ} {m m' : ℕ → ℕ} (h : ∀ a ∈ D, m a = m' a) :
    restrict D m = restrict D m' := by
  funext a
  by_cases ha : a ∈ D
  · rw [restrict_apply_of_mem ha, restrict_apply_of_mem ha, h a ha]
  · rw [restrict_apply_of_not_mem ha, restrict_apply_of_not_mem ha]

@[simp] theorem restrict_empty (m : ℕ → ℕ) : restrict ∅ m = empty := by
  funext a; exact restrict_apply_of_not_mem (Set.notMem_empty a)

theorem restrict_union (D E : Set ℕ) (m : ℕ → ℕ) :
    restrict (D ∪ E) m = (restrict D m).union (restrict E m) := by
  funext a
  by_cases hD : a ∈ D
  · rw [restrict_apply_of_mem (Set.mem_union_left E hD), union_apply_of_some
      (restrict_apply_of_mem hD)]
  · rw [union_apply_of_none (restrict_apply_of_not_mem hD)]
    by_cases hE : a ∈ E
    · rw [restrict_apply_of_mem (Set.mem_union_right D hE), restrict_apply_of_mem hE]
    · rw [restrict_apply_of_not_mem (by simp [hD, hE]), restrict_apply_of_not_mem hE]

theorem restrict_singleton (a : ℕ) (m : ℕ → ℕ) : restrict {a} m = single a (m a) := by
  funext x
  by_cases hx : x = a
  · subst hx; simp [restrict_apply_of_mem (Set.mem_singleton x)]
  · rw [restrict_apply_of_not_mem (by simpa using hx), single_apply_of_ne hx]

theorem disjoint_restrict_left {D : Set ℕ} {m : ℕ → ℕ} {g : Heap} :
    (restrict D m).Disjoint g ↔ ∀ a ∈ D, g a = none := by
  constructor
  · intro hd a ha
    rcases hd a with h | h
    · rw [restrict_apply_of_mem ha] at h; cases h
    · exact h
  · intro h a
    by_cases ha : a ∈ D
    · exact Or.inr (h a ha)
    · exact Or.inl (restrict_apply_of_not_mem ha)

theorem disjoint_restrict_restrict {D E : Set ℕ} {m m' : ℕ → ℕ} :
    (restrict D m).Disjoint (restrict E m') ↔ _root_.Disjoint D E := by
  rw [disjoint_restrict_left, Set.disjoint_left]
  exact forall₂_congr fun a _ => restrict_eq_none

theorem in_restrict {D : Set ℕ} {m mem : ℕ → ℕ} :
    (restrict D m).In mem ↔ ∀ a ∈ D, mem a = m a := by
  constructor
  · intro h a ha; exact h a (m a) (restrict_apply_of_mem ha)
  · intro h a v hv
    by_cases ha : a ∈ D
    · rw [restrict_apply_of_mem ha] at hv; cases hv; exact h a ha
    · rw [restrict_apply_of_not_mem ha] at hv; cases hv

theorem addrOk_restrict {w : ℕ} {D : Set ℕ} {m : ℕ → ℕ} :
    (restrict D m).AddrOk w ↔ ∀ a ∈ D, a < 2 ^ w := by
  constructor
  · intro h a ha; exact h a (m a) (restrict_apply_of_mem ha)
  · intro h a v hv
    by_cases ha : a ∈ D
    · exact h a ha
    · rw [restrict_apply_of_not_mem ha] at hv; cases hv

end Heap

namespace Assn

/-- Owns exactly the cells of `D`, with the contents of `m`, and no credits. Only the contents
on `D` matter (`cells_congr`). -/
def cells (D : Set ℕ) (m : ℕ → ℕ) : Assn := fun h c => h = Heap.restrict D m ∧ c = 0

@[simp] theorem cells_apply {D : Set ℕ} {m : ℕ → ℕ} {h : Heap} {c : ℤ} :
    cells D m h c ↔ h = Heap.restrict D m ∧ c = 0 := Iff.rfl

theorem cells_congr {D : Set ℕ} {m m' : ℕ → ℕ} (h : ∀ a ∈ D, m a = m' a) :
    cells D m = cells D m' := by
  ext g c; simp only [cells_apply, Heap.restrict_congr h]

@[simp] theorem cells_empty (m : ℕ → ℕ) : cells ∅ m = 1 := by
  ext h c; simp [one_apply]

/-- The cells of two disjoint sets. -/
theorem cells_union {D E : Set ℕ} (hDE : Disjoint D E) (m : ℕ → ℕ) :
    cells (D ∪ E) m = cells D m * cells E m := by
  ext h c
  rw [mul_apply]
  constructor
  · rintro ⟨rfl, rfl⟩
    exact ⟨_, _, 0, 0, Heap.disjoint_restrict_restrict.mpr hDE, Heap.restrict_union D E m,
      by simp, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  · rintro ⟨h₁, h₂, c₁, c₂, -, rfl, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    exact ⟨(Heap.restrict_union D E m).symm, by simp⟩

theorem cells_singleton (a : ℕ) (m : ℕ → ℕ) : cells {a} m = (a ↦ m a) := by
  ext h c; simp [Heap.restrict_singleton]

theorem cells_insert {a : ℕ} {D : Set ℕ} (ha : a ∉ D) (m : ℕ → ℕ) :
    cells (insert a D) m = (a ↦ m a) * cells D m := by
  rw [Set.insert_eq, cells_union (Set.disjoint_singleton_left.mpr ha), cells_singleton]

/-- Two owned sets of cells are disjoint. -/
theorem cells_mul_cells_disjoint {D E : Set ℕ} {m m' : ℕ → ℕ} {h : Heap} {c : ℤ}
    (hx : (cells D m * cells E m') h c) : Disjoint D E := by
  obtain ⟨h₁, h₂, c₁, c₂, hd, -, -, ⟨rfl, -⟩, ⟨rfl, -⟩⟩ := hx
  exact Heap.disjoint_restrict_restrict.mp hd

theorem noDebt_cells (D : Set ℕ) (m : ℕ → ℕ) : NoDebt (cells D m) := fun _ _ h => le_of_eq h.2.symm

/-- A list is the cells of an interval. -/
theorem list_eq_cells (a : ℕ) (l : List ℕ) :
    list a l = cells (Set.Ico a (a + l.length)) (fun x => l.getD (x - a) 0) := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    have hI : Set.Ico a (a + (x :: xs).length) = insert a (Set.Ico (a + 1) (a + 1 + xs.length)) := by
      ext y; simp only [List.length_cons, Set.mem_Ico, Set.mem_insert_iff]; omega
    rw [list_cons, ih, hI, cells_insert (by simp)]
    simp only [Nat.sub_self, List.getD_cons_zero]
    congr 1
    refine cells_congr fun y hy => ?_
    simp only [Set.mem_Ico] at hy
    rw [show y - a = (y - (a + 1)) + 1 by omega, List.getD_cons_succ]

/-- The cells of an interval are a list. -/
theorem cells_Ico_eq_list (a n : ℕ) (m : ℕ → ℕ) :
    cells (Set.Ico a (a + n)) m = list a ((List.range n).map fun i => m (a + i)) := by
  rw [list_eq_cells]
  simp only [List.length_map, List.length_range]
  refine cells_congr fun y hy => ?_
  simp only [Set.mem_Ico] at hy
  rw [List.getD_eq_getElem _ _ (by simp; omega)]
  simp only [List.getElem_map, List.getElem_range]
  congr 1; omega

theorem free_eq_cells (h n : ℕ) : free h n = cells (Set.Ico h (h + n)) (fun _ => 0) := by
  rw [free, list_eq_cells, List.length_replicate]
  refine cells_congr fun y hy => ?_
  simp only [Set.mem_Ico] at hy
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate]

end Assn

/-- Owning the cells of `D`: each is at a word address and holds a word. -/
theorem WordFact.cells {w : ℕ} (D : Set ℕ) (m : ℕ → ℕ) :
    WordFact w (Assn.cells D m) (∀ a ∈ D, a < 2 ^ w ∧ m a < 2 ^ w) := by
  rintro h c ⟨rfl, -⟩ hok mem hin hmem a ha
  exact ⟨Heap.addrOk_restrict.mp hok a ha, Heap.in_restrict.mp hin a ha ▸ hmem a⟩

/-! ### Conjunction over a finite set -/

namespace Assn

/-- Take index `j` out of a conjunction over `s`. -/
theorem prod_eq_mul_erase {ι : Type*} [DecidableEq ι] {s : Finset ι} {j : ι} (hj : j ∈ s)
    (P : ι → Assn) : ∏ i ∈ s, P i = P j * ∏ i ∈ s.erase j, P i :=
  (Finset.mul_prod_erase s P hj).symm

/-- The rest of a conjunction does not see a change at the index taken out. -/
theorem prod_erase_update {ι : Type*} [DecidableEq ι] (s : Finset ι) (j : ι) (P : ι → Assn)
    (Q : Assn) : ∏ i ∈ s.erase j, Function.update P j Q i = ∏ i ∈ s.erase j, P i :=
  Finset.prod_congr rfl fun _ hi => Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _

/-- Put index `j` back, changed to `Q`. -/
theorem prod_update {ι : Type*} [DecidableEq ι] {s : Finset ι} {j : ι} (hj : j ∈ s)
    (P : ι → Assn) (Q : Assn) :
    ∏ i ∈ s, Function.update P j Q i = Q * ∏ i ∈ s.erase j, P i := by
  rw [prod_eq_mul_erase hj, Function.update_self, prod_erase_update]

/-- A conjunction owns what each of its factors owns. -/
theorem prod_le_mul_top {ι : Type*} [DecidableEq ι] {s : Finset ι} {j : ι} (hj : j ∈ s)
    (P : ι → Assn) : ∏ i ∈ s, P i ≤ P j * ⊤ := by
  rw [prod_eq_mul_erase hj]; exact mul_le_mul_of_le le_rfl le_top

/-- A list is a conjunction over its indices. -/
theorem list_eq_prod (a : ℕ) (l : List ℕ) :
    list a l = ∏ i ∈ Finset.range l.length, (a + i ↦ l.getD i 0) := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    rw [list_cons, ih, List.length_cons, Finset.prod_range_succ', mul_comm]
    simp only [add_zero, List.getD_cons_zero, List.getD_cons_succ]
    congr 1
    exact Finset.prod_congr rfl fun i _ => by rw [show a + 1 + i = a + (i + 1) by omega]

end Assn

/-- The word facts of a conjunction: those of every factor. -/
theorem WordFact.prod {w : ℕ} {ι : Type*} (s : Finset ι) {P : ι → Assn} {φ : ι → Prop}
    (h : ∀ i ∈ s, WordFact w (P i) (φ i)) : WordFact w (∏ i ∈ s, P i) (∀ i ∈ s, φ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact WordFact.of_true fun i hi => absurd hi (Finset.notMem_empty i)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    refine ((h a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))).mono ?_
    rintro ⟨h₁, h₂⟩ i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact h₁
    · exact h₂ i hi

/-! ### Tables -/

namespace Assn

/-- The values `f 0, …, f (n - 1)` at `a, …, a + n - 1`. -/
def table (a n : ℕ) (f : ℕ → ℕ) : Assn := ∏ i ∈ Finset.range n, (a + i ↦ f i)

/-- The table without its entry `i`. -/
def tableExcept (a n : ℕ) (f : ℕ → ℕ) (i : ℕ) : Assn :=
  ∏ j ∈ (Finset.range n).erase i, (a + j ↦ f j)

@[simp] theorem table_zero (a : ℕ) (f : ℕ → ℕ) : table a 0 f = 1 := by simp [table]

theorem table_succ (a n : ℕ) (f : ℕ → ℕ) : table a (n + 1) f = table a n f * (a + n ↦ f n) := by
  simp [table, Finset.prod_range_succ]

/-- Only the entries below `n` matter. -/
theorem table_congr {a n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, f i = g i) : table a n f = table a n g :=
  Finset.prod_congr rfl fun i hi => by rw [h i (Finset.mem_range.mp hi)]

/-- The table is the list `tab n f`. -/
theorem table_eq_list (a n : ℕ) (f : ℕ → ℕ) : table a n f = list a (tab n f) := by
  rw [list_eq_prod, tab, List.length_map, List.length_range]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]
  simp

/-- Take entry `i` out of the table. -/
theorem table_eq_mid {a n i : ℕ} (hi : i < n) (f : ℕ → ℕ) :
    table a n f = (a + i ↦ f i) * tableExcept a n f i :=
  prod_eq_mul_erase (Finset.mem_range.mpr hi) _

theorem tableExcept_update (a n : ℕ) (f : ℕ → ℕ) (i v : ℕ) :
    tableExcept a n (Function.update f i v) i = tableExcept a n f i :=
  Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- **Write** entry `i`: the table of `Function.update f i v`. -/
theorem table_update {a n i : ℕ} (hi : i < n) (f : ℕ → ℕ) (v : ℕ) :
    (a + i ↦ v) * tableExcept a n f i = table a n (Function.update f i v) := by
  rw [table_eq_mid hi, tableExcept_update, Function.update_self]

/-- **Read** entry `i`. -/
theorem table_le_pointsTo {a n i : ℕ} (hi : i < n) (f : ℕ → ℕ) :
    table a n f ≤ (a + i ↦ f i) * ⊤ := by
  rw [table_eq_mid hi]; exact mul_le_mul_of_le le_rfl le_top

theorem noDebt_table (a n : ℕ) (f : ℕ → ℕ) : NoDebt (table a n f) :=
  noDebt_prod _ fun _ _ => noDebt_pointsTo _ _

theorem noDebt_tableExcept (a n : ℕ) (f : ℕ → ℕ) (i : ℕ) : NoDebt (tableExcept a n f i) :=
  noDebt_prod _ fun _ _ => noDebt_pointsTo _ _

end Assn

/-- A table at word addresses: if it is not empty, it ends at most at `2 ^ w`; and each entry is
a word. -/
theorem WordFact.table {w : ℕ} (a n : ℕ) (f : ℕ → ℕ) :
    WordFact w (Assn.table a n f) ((0 < n → a + n ≤ 2 ^ w) ∧ ∀ i < n, f i < 2 ^ w) := by
  refine (WordFact.prod (Finset.range n) fun i _ => WordFact.pointsTo (a + i) (f i)).mono ?_
  intro h
  refine ⟨fun hn => ?_, fun i hi => (h i (Finset.mem_range.mpr hi)).2⟩
  have := (h (n - 1) (Finset.mem_range.mpr (by omega))).1
  omega

/-! ### Blocks of cells with any contents -/

namespace Assn

/-- `n` owned cells at `a, …, a + n - 1`, with any contents. -/
def block (a n : ℕ) : Assn := ⨆ l : List ℕ, ⌜l.length = n⌝ * list a l

theorem list_le_block {a n : ℕ} {l : List ℕ} (hl : l.length = n) : list a l ≤ block a n :=
  le_iSup_of l (le_pure_mul hl le_rfl)

theorem block_le_iff {a n : ℕ} {P : Assn} : block a n ≤ P ↔ ∀ l : List ℕ, l.length = n → list a l ≤ P := by
  simp only [block, iSup_le_iff', pure_mul_le]

theorem free_le_block (a n : ℕ) : free a n ≤ block a n := list_le_block (List.length_replicate)

@[simp] theorem block_zero (a : ℕ) : block a 0 = 1 :=
  le_antisymm (block_le_iff.mpr fun l hl => by rw [List.length_eq_zero_iff.mp hl]; exact le_rfl)
    (list_le_block (l := []) rfl)

theorem block_succ (a n : ℕ) : block a (n + 1) = ⨆ y, (a ↦ y) * block (a + 1) n := by
  refine le_antisymm (block_le_iff.mpr fun l hl => ?_) (iSup_le_iff'.mpr fun y => ?_)
  · obtain ⟨y, l, rfl⟩ : ∃ y l', l = y :: l' := by
      cases l with
      | nil => simp at hl
      | cons y l' => exact ⟨y, l', rfl⟩
    rw [list_cons]
    exact le_iSup_of y (mul_le_mul_of_le le_rfl (list_le_block (by simpa using hl)))
  · rw [block, mul_iSup]
    refine iSup_le_iff'.mpr fun l => ?_
    rw [mul_left_comm, pure_mul_le]
    intro hl
    rw [← list_cons]
    exact list_le_block (by simp [hl])

theorem block_add (a n k : ℕ) : block a (n + k) = block a n * block (a + n) k := by
  refine le_antisymm (block_le_iff.mpr fun l hl => ?_) ?_
  · rw [← List.take_append_drop n l, list_append]
    exact mul_le_mul_of_le (list_le_block (by simp; omega))
      (by rw [List.length_take, Nat.min_eq_left (by omega)]; exact list_le_block (by simp; omega))
  · rw [block, iSup_mul]
    refine iSup_le_iff'.mpr fun l₁ => ?_
    rw [block, mul_iSup]
    refine iSup_le_iff'.mpr fun l₂ => ?_
    rw [mul_assoc, pure_mul_le]
    intro h₁
    rw [mul_left_comm, pure_mul_le]
    intro h₂
    rw [← h₁, ← list_append]
    exact list_le_block (by simp [h₁, h₂])

/-- The cells of an interval, with any contents, are a block. -/
theorem cells_Ico_le_block (a n : ℕ) (m : ℕ → ℕ) : cells (Set.Ico a (a + n)) m ≤ block a n := by
  rw [cells_Ico_eq_list]; exact list_le_block (by simp)

/-- The cells of an interval that hold a list in memory are that list. -/
theorem cells_Ico_eq_list_of_listAt {a : ℕ} {l : List ℕ} {m : ℕ → ℕ} (hl : ListAt m a l) :
    cells (Set.Ico a (a + l.length)) m = list a l := by
  rw [list_eq_cells]
  refine cells_congr fun x hx => ?_
  simp only [Set.mem_Ico] at hx
  have hi : x - a < l.length := by omega
  rw [List.getD_eq_getElem _ _ hi, ← hl (x - a) hi, Nat.add_sub_cancel' hx.1]

/-- Split the cells of an interval in two. -/
theorem cells_Ico_add (a n k : ℕ) (m : ℕ → ℕ) :
    cells (Set.Ico a (a + (n + k))) m = cells (Set.Ico a (a + n)) m * cells (Set.Ico (a + n) (a + n + k)) m := by
  rw [← cells_union (Set.Ico_disjoint_Ico_same), Set.Ico_union_Ico_eq_Ico (by omega) (by omega),
    Nat.add_assoc]

theorem noDebt_block (a n : ℕ) : NoDebt (block a n) :=
  noDebt_iSup fun _ => (noDebt_pure _).mul (noDebt_list _ _)

end Assn

/-- A block that is not empty ends at most at `2 ^ w`. -/
theorem WordFact.block {w : ℕ} (a n : ℕ) : WordFact w (Assn.block a n) (0 < n → a + n ≤ 2 ^ w) :=
  WordFact.iSup fun l => by
    refine (((WordFact.pure _).mul (WordFact.list a l))).mono ?_
    rintro ⟨rfl, h, -⟩ hn
    exact h (List.ne_nil_of_length_pos hn)

/-! ### Length-prefixed lists -/

namespace Assn

/-- The length of `l` at `a`, then the elements of `l` at `a + 1, …, a + l.length`. -/
def seq (a : ℕ) (l : List ℕ) : Assn := (a ↦ l.length) * list (a + 1) l

/-- Add an element at the end (push), or take it off (pop, read from right to left). -/
theorem seq_concat (a : ℕ) (l : List ℕ) (x : ℕ) :
    seq a (l ++ [x]) = (a ↦ l.length + 1) * list (a + 1) l * (a + 1 + l.length ↦ x) := by
  rw [seq, list_concat, List.length_append, List.length_singleton, mul_assoc]

@[simp] theorem seq_nil (a : ℕ) : seq a [] = (a ↦ 0) := by simp [seq]

/-- The element at index `i` and the rest. -/
theorem seq_le_pointsTo {a i : ℕ} {l : List ℕ} (hi : i < l.length) :
    seq a l ≤ (a + 1 + i ↦ l[i]) * ⊤ :=
  calc seq a l ≤ (a ↦ l.length) * ((a + 1 + i ↦ l[i]) * ⊤) :=
        mul_le_mul_of_le le_rfl (list_le_pointsTo hi)
    _ = (a + 1 + i ↦ l[i]) * ((a ↦ l.length) * ⊤) := mul_left_comm _ _ _
    _ ≤ _ := mul_le_mul_of_le le_rfl le_top

theorem noDebt_seq (a : ℕ) (l : List ℕ) : NoDebt (seq a l) :=
  (noDebt_pointsTo _ _).mul (noDebt_list _ _)

/-- The cells of an interval that hold a length-prefixed list, and then anything up to `n`
elements: the list and a block. -/
theorem cells_Ico_le_seq_block {a n : ℕ} {l : List ℕ} {m : ℕ → ℕ} (hm : m a = l.length)
    (hl : ListAt m (a + 1) l) (hn : l.length ≤ n) :
    cells (Set.Ico a (a + 1 + n)) m ≤ seq a l * block (a + 1 + l.length) (n - l.length) := by
  rw [Nat.add_assoc, cells_Ico_add a 1 n, show Set.Ico a (a + 1) = {a} by ext; simp; omega,
    cells_singleton, hm, show n = l.length + (n - l.length) by omega, cells_Ico_add,
    cells_Ico_eq_list_of_listAt hl, show l.length + (n - l.length) - l.length = n - l.length by omega,
    seq, mul_assoc]
  exact mul_le_mul_of_le le_rfl (mul_le_mul_of_le le_rfl (cells_Ico_le_block _ _ _))

/-- The cells of a length-prefixed list give the first layer's `SeqAt`. -/
theorem seqAt_of_seq {a : ℕ} {l : List ℕ} {h : Heap} {c : ℤ} {mem : ℕ → ℕ} (hl : seq a l h c)
    (hin : h.In mem) : SeqAt mem a l := by
  obtain ⟨h₁, h₂, c₁, c₂, hd, rfl, -, ⟨rfl, -⟩, h₂'⟩ := hl
  obtain ⟨hin₁, hin₂⟩ := (Heap.in_union hd).mp hin
  exact ⟨Heap.in_single.mp hin₁, listAt_of_list h₂' hin₂⟩

/-- Cells that hold a length-prefixed list in memory, at word addresses, can be owned. -/
theorem exists_seq_of_seqAt {w a : ℕ} {l : List ℕ} {mem : ℕ → ℕ} (hl : SeqAt mem a l)
    (hlen : a + 1 + l.length ≤ 2 ^ w) : ∃ h, seq a l h 0 ∧ h.In mem ∧ h.AddrOk w := by
  obtain ⟨h₂, hl₂, hin₂, hok₂⟩ := exists_list_of_listAt (w := w) hl.2 hlen
  have hd : (Heap.single a l.length).Disjoint h₂ := by
    refine Heap.disjoint_single_left.mpr ?_
    by_contra hne
    have := list_dom hl₂ hne
    omega
  exact ⟨(Heap.single a l.length).union h₂, ⟨_, _, 0, 0, hd, rfl, rfl, ⟨rfl, rfl⟩, hl₂⟩,
    (Heap.in_union hd).mpr ⟨Heap.in_single.mpr hl.1, hin₂⟩,
    Heap.addrOk_union.mpr ⟨Heap.addrOk_single.mpr (by omega), hok₂⟩⟩

end Assn

/-- A length-prefixed list: its length is a word, it ends at most at `2 ^ w`, and its elements
are words. -/
theorem WordFact.seq {w : ℕ} (a : ℕ) (l : List ℕ) :
    WordFact w (Assn.seq a l) (l.length < 2 ^ w ∧ a + 1 + l.length ≤ 2 ^ w ∧ ∀ x ∈ l, x < 2 ^ w) := by
  refine ((WordFact.pointsTo a l.length).mul (WordFact.list (a + 1) l)).mono ?_
  rintro ⟨⟨ha, hl⟩, hend, hall⟩
  refine ⟨hl, ?_, hall⟩
  rcases l with _ | ⟨x, xs⟩
  · simp; omega
  · exact hend (by simp)

/-! ### Lists with a capacity -/

namespace Assn

/-- A list with capacity `cap` at `a`: the length at `a`, the elements from `a + 1` on, and the
unused cells up to `a + cap`, owned with any contents. -/
def vec (a cap : ℕ) (l : List ℕ) : Assn :=
  ⌜l.length ≤ cap⌝ * seq a l * block (a + 1 + l.length) (cap - l.length)

/-- What stays the same around the next free cell of a list with a capacity: the elements and
the unused cells after the next one. -/
def vecRest (a cap : ℕ) (l : List ℕ) : Assn :=
  list (a + 1) l * block (a + 2 + l.length) (cap - l.length - 1)

/-- A fact that holds is `1`. -/
theorem pure_of_holds {φ : Prop} (h : φ) : ⌜φ⌝ = 1 := by
  rw [show φ = True from propext (iff_true_intro h), pure_true]

/-- An empty list with capacity `cap` from `cap + 1` free cells. -/
theorem free_le_vec_nil (a cap : ℕ) : free a (cap + 1) ≤ vec a cap [] := by
  rw [Nat.add_comm, free_add', free, List.replicate_one, list_singleton, vec, List.length_nil,
    pure_of_holds (Nat.zero_le cap), one_mul, seq_nil, Nat.sub_zero, add_zero]
  exact mul_le_mul_of_le le_rfl (free_le_block _ _)

/-- **Push, first step.** With room, the next cell is owned, with some contents. -/
theorem vec_eq_iSup {a cap : ℕ} {l : List ℕ} (hl : l.length < cap) :
    vec a cap l = ⨆ y, (a ↦ l.length) * (a + 1 + l.length ↦ y) * vecRest a cap l := by
  rw [vec, show cap - l.length = (cap - l.length - 1) + 1 by omega, block_succ, mul_iSup]
  congr 1; funext y
  rw [pure_of_holds hl.le, one_mul,
    seq, vecRest, show a + 1 + l.length + 1 = a + 2 + l.length by omega]
  simp only [mul_assoc, mul_left_comm]

/-- **Push, second step; and pop.** The list with one more element, in the parts that change
(the length cell and the new cell) and the rest. -/
theorem vec_concat {a cap : ℕ} {l : List ℕ} (hl : l.length < cap) (x : ℕ) :
    vec a cap (l ++ [x]) = (a ↦ l.length + 1) * (a + 1 + l.length ↦ x) * vecRest a cap l := by
  rw [vec, seq_concat, vecRest, List.length_append, List.length_singleton,
    pure_of_holds (show l.length + 1 ≤ cap by omega), one_mul, show a + 1 + (l.length + 1) = a + 2 + l.length by omega,
    show cap - (l.length + 1) = cap - l.length - 1 by omega]
  simp only [mul_assoc, mul_left_comm]

/-- **Pop, last step.** After the length is written back, the shorter list. -/
theorem vec_le_of_parts {a cap : ℕ} {l : List ℕ} (hl : l.length < cap) (y : ℕ) :
    (a ↦ l.length) * (a + 1 + l.length ↦ y) * vecRest a cap l ≤ vec a cap l := by
  rw [vec_eq_iSup hl]; exact le_iSup_of y le_rfl

theorem noDebt_vec (a cap : ℕ) (l : List ℕ) : NoDebt (vec a cap l) :=
  ((noDebt_pure _).mul (noDebt_seq _ _)).mul (noDebt_block _ _)

theorem noDebt_vecRest (a cap : ℕ) (l : List ℕ) : NoDebt (vecRest a cap l) :=
  (noDebt_list _ _).mul (noDebt_block _ _)

end Assn

/-- A list with a capacity: its length is at most the capacity, all its cells are below `2 ^ w`,
and its elements are words. -/
theorem WordFact.vec {w : ℕ} (a cap : ℕ) (l : List ℕ) :
    WordFact w (Assn.vec a cap l)
      (l.length ≤ cap ∧ a + 1 + cap ≤ 2 ^ w ∧ ∀ x ∈ l, x < 2 ^ w) := by
  refine (((WordFact.pure _).mul (WordFact.seq a l)).mul
    (WordFact.block (a + 1 + l.length) (cap - l.length))).mono ?_
  rintro ⟨⟨hcap, -, hend, hall⟩, hblock⟩
  refine ⟨hcap, ?_, hall⟩
  by_cases h : l.length < cap
  · have := hblock (by omega); omega
  · omega

end WordRAM
