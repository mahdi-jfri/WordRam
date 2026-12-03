module

public import WordRAM.Sep.Tactic
public import WordRAM.Sep.CostSpec
public import WordRAM.Sep.Layouts
public import WordRAM.Syntax
public import WordRAM.Module
public import WordRAM.Cost.Dominated

/-!
# Union-find

A partition of `0, …, n - 1` is given by a function `S : ℕ → ℕ` that sends each element to the
representative of its class; two elements are in the same class when `S x = S y`. Only the values
`S x` for `x < n` matter.

In memory the structure is one list `t` of `2 * n` cells: `t[x]` is the parent of `x`, and for a
root `r`, `t[n + r]` is the number of elements of its class. A union links the root of the
smaller class below the other root (union by size), and there is no path compression. Then the
depth of each element is at most `Nat.log 2 n`, since a class whose elements get one level deeper
at least doubles in size. So `find` and `union` take `O(log n)` steps.

* `UFInv n t S d`: the list `t` represents `S`, with depth function `d` (`d` is not in memory).
* `Assn.uf a n S`: the cells at `a` represent `S`.
* `ufInit`, `ufFind` and `ufUnion`, with their specifications.
-/

@[expose] public section

open WordRAM.Sep

namespace WordRAM.Std

/-! ### Partitions and the invariant -/

/-- The number of elements `z < n` whose representative is `r`. -/
def classSize (n : ℕ) (S : ℕ → ℕ) (r : ℕ) : ℕ := ((Finset.range n).filter (fun z => S z = r)).card

/-- The list `t` represents the partition `S` of `0, …, n - 1`, with depth function `d`. Each
root is its own parent, has depth `0`, and holds the size of its class at `n + r`. Each other
element has a parent in the same class, one level higher. Each class has at least `2 ^ d x`
elements. -/
structure UFInv (n : ℕ) (t : List ℕ) (S d : ℕ → ℕ) : Prop where
  length : t.length = 2 * n
  rep_lt : ∀ x < n, S x < n
  rep_rep : ∀ x < n, S (S x) = S x
  root : ∀ x < n, S x = x → t.getD x 0 = x ∧ d x = 0 ∧ t.getD (n + x) 0 = classSize n S x
  step : ∀ x < n, S x ≠ x → t.getD x 0 ≠ x ∧ t.getD x 0 < n ∧ S (t.getD x 0) = S x ∧
    d x = d (t.getD x 0) + 1
  depth : ∀ x < n, 2 ^ d x ≤ classSize n S (S x)

theorem classSize_le (n : ℕ) (S : ℕ → ℕ) (r : ℕ) : classSize n S r ≤ n := by
  unfold classSize
  exact (Finset.card_filter_le _ _).trans (Finset.card_range n).le

/-- Two different classes have at most `n` elements together. -/
theorem classSize_add_le (n : ℕ) (S : ℕ → ℕ) {r₁ r₂ : ℕ} (hne : r₁ ≠ r₂) :
    classSize n S r₁ + classSize n S r₂ ≤ n := by
  unfold classSize
  rw [← Finset.card_union_of_disjoint
    (Finset.disjoint_filter.2 fun z _ h₁ h₂ => hne (h₁.symm.trans h₂))]
  exact (Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
    (Finset.filter_subset _ _))).trans (Finset.card_range n).le

/-- The depth is at most `Nat.log 2 n`. -/
theorem UFInv.depth_le_log {n : ℕ} {t : List ℕ} {S d : ℕ → ℕ} (hI : UFInv n t S d) {x : ℕ}
    (hx : x < n) : d x ≤ Nat.log 2 n :=
  Nat.le_log_of_pow_le (by norm_num) ((hI.depth x hx).trans (classSize_le n S _))

/-- Reading a list after a write. -/
theorem getD_set (l : List ℕ) (i j v : ℕ) :
    (l.set j v).getD i 0 = if i = j ∧ j < l.length then v else l.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : i = j
  · subst h
    by_cases hj : i < l.length
    · simp [hj]
    · simp [hj]
  · simp [Ne.symm h, h]

/-- The size of the merged class, and of the classes that do not change. -/
theorem classSize_link {n : ℕ} {S : ℕ → ℕ} {rx ry : ℕ} (hne : rx ≠ ry) (r : ℕ) :
    classSize n (fun z => if S z = ry then rx else S z) r =
      if r = rx then classSize n S rx + classSize n S ry
      else if r = ry then 0 else classSize n S r := by
  unfold classSize
  split_ifs with h₁ h₂
  · subst h₁
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext z; simp only [Finset.mem_filter, Finset.mem_union]; split_ifs <;> tauto
    · exact Finset.disjoint_filter.2 fun z _ h₁ h₂ => hne (h₁.symm.trans h₂)
  · subst h₂
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro z _; beta_reduce; split_ifs <;> wr_omega
  · congr 1; ext z; simp only [Finset.mem_filter, Finset.mem_range]; split_ifs <;> wr_omega

/-- **Union by size keeps the invariant.** The root `ry` of the smaller class is linked below the
root `rx`, and `rx` holds the new size. -/
theorem UFInv.link {n : ℕ} {t : List ℕ} {S d : ℕ → ℕ} (hI : UFInv n t S d) {rx ry : ℕ}
    (hrx : rx < n) (hry : ry < n) (hSx : S rx = rx) (hSy : S ry = ry) (hne : rx ≠ ry)
    (hsz : classSize n S ry ≤ classSize n S rx) :
    UFInv n ((t.set ry rx).set (n + rx) (classSize n S rx + classSize n S ry))
      (fun z => if S z = ry then rx else S z) (fun z => if S z = ry then d z + 1 else d z) := by
  have hlen := hI.length
  have hpar : ∀ i < n, ((t.set ry rx).set (n + rx) (classSize n S rx + classSize n S ry)).getD i 0 =
      if i = ry then rx else t.getD i 0 := by
    intro i hi
    rw [getD_set, getD_set]; simp only [List.length_set, hlen]
    split_ifs <;> wr_omega
  have hsize : ∀ i < n, ((t.set ry rx).set (n + rx) (classSize n S rx + classSize n S ry)).getD
      (n + i) 0 = if i = rx then classSize n S rx + classSize n S ry else t.getD (n + i) 0 := by
    intro i hi
    rw [getD_set, getD_set]; simp only [List.length_set, hlen]
    split_ifs <;> wr_omega
  have hdrx := (hI.root rx hrx hSx).2.1
  have hdry := (hI.root ry hry hSy).2.1
  refine ⟨by simp [hlen], fun x hx => ?_, fun x hx => ?_, fun x hx hroot => ?_,
    fun x hx hstep => ?_, fun x hx => ?_⟩
  · split_ifs; exacts [hrx, hI.rep_lt x hx]
  · by_cases h₁ : S x = ry
    · simp only [h₁, ↓reduceIte, hSx, hne]
    · simp only [h₁, ↓reduceIte, hI.rep_rep x hx]
  · by_cases h₁ : S x = ry
    · simp only [h₁, ↓reduceIte] at hroot
      subst hroot
      exact absurd (hSx.symm.trans h₁) hne
    · simp only [h₁, ↓reduceIte] at hroot ⊢
      obtain ⟨hp, hd, hs⟩ := hI.root x hx hroot
      have hxy : x ≠ ry := fun h => h₁ (hroot.trans h)
      refine ⟨by simp only [hpar x hx, hxy, ↓reduceIte, hp], hd, ?_⟩
      rw [hsize x hx, classSize_link hne]
      by_cases hxr : x = rx
      · simp only [hxr, ↓reduceIte]
      · simp only [hxr, hxy, ↓reduceIte, hs]
  · by_cases h₁ : S x = ry
    · simp only [h₁, ↓reduceIte] at hstep ⊢
      by_cases hxy : x = ry
      · subst hxy
        simp only [hpar x hx, ↓reduceIte, hSx, hne, hdrx, hdry]
        exact ⟨hne, hrx, trivial, trivial⟩
      · obtain ⟨hp, hpl, hpS, hpd⟩ := hI.step x hx (by rw [h₁]; exact Ne.symm hxy)
        simp only [hpar x hx, hxy, ↓reduceIte, hpS, h₁, hpd]
        exact ⟨hp, hpl, trivial, trivial⟩
    · simp only [h₁, ↓reduceIte] at hstep ⊢
      have hxy : x ≠ ry := fun h => h₁ (h ▸ hSy)
      obtain ⟨hp, hpl, hpS, hpd⟩ := hI.step x hx hstep
      simp only [hpar x hx, hxy, ↓reduceIte, hpS, h₁, hpd]
      exact ⟨hp, hpl, trivial, trivial⟩
  · rw [classSize_link hne]
    have := hI.depth x hx
    by_cases h₁ : S x = ry
    · simp only [h₁, ↓reduceIte] at this ⊢
      rw [pow_succ]; wr_omega
    · by_cases h₂ : S x = rx
      · simp only [h₂, hne, ↓reduceIte] at this ⊢; wr_omega
      · simp only [h₁, h₂, ↓reduceIte] at this ⊢; exact this

/-- Each element is its own class. -/
theorem ufInv_init (n : ℕ) :
    UFInv n (List.range n ++ List.replicate n 1) id (fun _ => 0) where
  length := by simp; wr_omega
  rep_lt x hx := hx
  rep_rep _ _ := rfl
  root x hx _ := by
    have hc : classSize n id x = 1 := by
      unfold classSize
      rw [Finset.card_eq_one]
      exact ⟨x, by ext z; simp only [Finset.mem_filter, Finset.mem_range, id_eq,
        Finset.mem_singleton]; wr_omega⟩
    refine ⟨?_, rfl, ?_⟩
    · rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_append_left (by simpa using hx)]
      simp
    · rw [hc, List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_append_right (by simp)]
      simp
  step _ _ h := absurd rfl h
  depth x hx := by
    unfold classSize
    rw [pow_zero]
    exact Finset.card_pos.2 ⟨x, by simp [hx]⟩

/-! ### The assertion -/

end WordRAM.Std

namespace WordRAM.Assn

/-- The cells at `a` represent the partition `S` of `0, …, n - 1`. -/
def uf (a n : ℕ) (S : ℕ → ℕ) : Assn :=
  ⨆ (t : List ℕ) (d : ℕ → ℕ), ⌜WordRAM.Std.UFInv n t S d⌝ * list a t

theorem uf_eq (a n : ℕ) (S : ℕ → ℕ) :
    uf a n S = ⨆ (t : List ℕ) (d : ℕ → ℕ), ⌜WordRAM.Std.UFInv n t S d⌝ * list a t := rfl

/-- Cells that satisfy the invariant represent the partition. -/
theorem uf_intro {a n : ℕ} {t : List ℕ} {S d : ℕ → ℕ} (hI : WordRAM.Std.UFInv n t S d) :
    list a t ≤ uf a n S * gc := by
  refine le_trans ?_ (le_mul_gc _)
  refine le_trans ?_ (le_iSup_of t (le_iSup_of d le_rfl))
  rw [pure_of_holds hI, one_mul]

theorem noDebt_uf (a n : ℕ) (S : ℕ → ℕ) : NoDebt (uf a n S) :=
  noDebt_iSup fun _ => noDebt_iSup fun _ => (noDebt_pure _).mul (noDebt_list _ _)

end WordRAM.Assn

namespace WordRAM.Std

instance Affine.uf {a n : ℕ} {S : ℕ → ℕ} : Affine (Assn.uf a n S) := ⟨Assn.noDebt_uf a n S⟩

/-! ### Find -/

wram_def ufFind (a, x) {
  while (mem[a + x] == x) == 0 {
    x := mem[a + x]
  }
  return x
}

/-- The representative of `x`. -/
def ufFindSpec : Spec (ℕ × (ℕ → ℕ)) where
  pre := fun (n, S) args => ⨆ (a : ℕ) (x : ℕ), ⌜args = [a, x] ∧ x < n⌝ * Assn.uf a n S
  post := fun (n, S) args v => ⨆ (a : ℕ) (x : ℕ), ⌜args = [a, x] ∧ v = S x⌝ * Assn.uf a n S

/-- The cost of a find: `15` steps for each level. -/
def ufFindCost (n : ℕ) : ℕ := 15 * Nat.log 2 n + 12

theorem ufFind_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some ufFind) :
    Meets w p f (ufFindSpec.withCost fun x _ => ufFindCost x.1) := by
  sep_enter ⟨n, S⟩
  sep_apply Assn.uf_eq a n S
  have hlen := h_1.length
  sep_while (fun c => (⟨[a, c], c < n ∧ S c = S x, 15 * d c + 11, [Assn.list a t]⟩ : SInv))
    (fun c => d c) from x with c
  · -- not a root: go to the parent, one level up
    have hne : t[c] ≠ c := by simpa using hcond
    have hS : S c ≠ c := fun hr => hne (by
      have := (h_1.root c hinv hr).1; rwa [List.getD_eq_getElem _ _ (by wr_omega)] at this)
    obtain ⟨-, hpl, hpS, hpd⟩ := h_1.step c hinv hS
    rw [List.getD_eq_getElem _ _ (by wr_omega)] at hpl hpS hpd
    sep_run
  · -- a root: it is the representative
    have hroot : S c = c := by
      by_contra hS
      have := (h_1.step c hinv hS).1
      rw [List.getD_eq_getElem _ _ (by wr_omega)] at this
      simp [this] at hcond
    sep_apply Assn.uf_intro h_1
    sep_run
  · have := h_1.depth_le_log h
    simp only [ufFindCost]; push_cast; wr_omega

/-! ### Initialization -/

/-- The cells of `ufInit` after `i` turns: parents `0, …, i - 1` and sizes `1` for the first `i`
elements, the old contents `xs` elsewhere. -/
def ufInitList (n i : ℕ) (xs : List ℕ) : List ℕ :=
  (List.range (2 * n)).map fun j => if j < n then (if j < i then j else xs.getD j 0)
    else (if j - n < i then 1 else xs.getD j 0)

theorem length_ufInitList (n i : ℕ) (xs : List ℕ) : (ufInitList n i xs).length = 2 * n := by
  simp [ufInitList]

theorem ufInitList_zero {n : ℕ} {xs : List ℕ} (hxs : xs.length = 2 * n) : ufInitList n 0 xs = xs := by
  refine List.ext_getElem (by simp [ufInitList, hxs]) fun j h₁ h₂ => ?_
  simp only [ufInitList, List.getElem_map, List.getElem_range, Nat.not_lt_zero, ↓reduceIte,
    List.getD_eq_getElem _ _ h₂, ite_self]

theorem ufInitList_succ {n i : ℕ} {xs : List ℕ} (hi : i < n) :
    ((ufInitList n i xs).set i i).set (n + i) 1 = ufInitList n (i + 1) xs := by
  refine List.ext_getElem (by simp [ufInitList]) fun j h₁ h₂ => ?_
  simp only [ufInitList, List.length_set, List.length_map, List.length_range] at h₁ h₂
  simp only [ufInitList, List.getElem_set, List.getElem_map, List.getElem_range]
  split_ifs <;> wr_omega

theorem ufInitList_self (n : ℕ) (xs : List ℕ) :
    ufInitList n n xs = List.range n ++ List.replicate n 1 := by
  refine List.ext_getElem (by simp [ufInitList]; wr_omega) fun j h₁ h₂ => ?_
  simp only [ufInitList, List.length_map, List.length_range] at h₁
  simp only [ufInitList, List.getElem_map, List.getElem_range]
  by_cases hj : j < n
  · rw [List.getElem_append_left (by simpa using hj)]; simp [hj]
  · rw [List.getElem_append_right (by simpa using hj)]; simp [hj]; wr_omega

wram_def ufInit (a, n) {
  for i in 0 .. n {
    mem[a + i] := i
    mem[a + n + i] := 1
  }
  return 0
}

/-- Make each of `0, …, n - 1` its own class, in the `2 * n` cells at `a`. -/
def ufInitSpec : Spec (ℕ × List ℕ) where
  pre := fun (n, xs) args => ⨆ (a : ℕ), ⌜args = [a, n] ∧ xs.length = 2 * n⌝ * Assn.list a xs
  post := fun (n, _) args v => ⨆ (a : ℕ), ⌜args = [a, n] ∧ v = 0⌝ * Assn.uf a n id

theorem ufInit_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some ufInit) :
    Meets w p f (ufInitSpec.withCost fun x _ => 25 * x.1 + 20) := by
  sep_enter ⟨n, xs⟩
  sep_apply (congrArg (Assn.list a) (ufInitList_zero h)).symm
  sep_for fun i => ⟨[a, n, i], i ≤ n ∧ (ufInitList n i xs).length = 2 * n, 15 * (n - i) + 5,
    [Assn.list a (ufInitList n i xs)]⟩
  · sep_run
    · exact ufInitList_succ hhi
    · exact length_ufInitList n (i + 1) xs
  · rw [ufInitList_self]
    sep_apply Assn.uf_intro (ufInv_init n)
    sep_run
  · exact length_ufInitList n 0 xs

/-! ### Union -/

/-- `S'` is the partition `S` with the classes of `x` and `y` merged, with representative `r`,
one of the two old representatives. -/
def IsUnion (n : ℕ) (S : ℕ → ℕ) (x y r : ℕ) (S' : ℕ → ℕ) : Prop :=
  (r = S x ∨ r = S y) ∧ ∀ z < n, S' z = if S z = S x ∨ S z = S y then r else S z

/-- Linking one of the two roots below the other merges the two classes. -/
theorem isUnion_link {n : ℕ} {S : ℕ → ℕ} {x y rx ry : ℕ}
    (h : (rx = S x ∧ ry = S y) ∨ (rx = S y ∧ ry = S x)) :
    IsUnion n S x y rx (fun z => if S z = ry then rx else S z) := by
  refine ⟨by rcases h with h | h <;> wr_omega, fun z _ => ?_⟩
  beta_reduce
  split_ifs with h₁ h₂ h₂ <;> rcases h with h | h <;> wr_omega

wram_def ufUnion (find : ℕ) (a, n, x, y) {
  rx := find(a, x)
  ry := find(a, y)
  if rx == ry {
    return rx
  }
  sx := mem[a + n + rx]
  sy := mem[a + n + ry]
  if sx < sy {
    s := rx
    rx := ry
    ry := s
  }
  mem[a + ry] := rx
  mem[a + n + rx] := sx + sy
  return rx
}

/-- Merge the classes of `x` and `y`; the new representative is returned. -/
def ufUnionSpec : Spec (ℕ × (ℕ → ℕ)) where
  pre := fun (n, S) args => ⨆ (a : ℕ) (x : ℕ) (y : ℕ), ⌜args = [a, n, x, y] ∧ x < n ∧ y < n⌝ *
    Assn.uf a n S
  post := fun (n, S) args v => ⨆ (a : ℕ) (x : ℕ) (y : ℕ) (S' : ℕ → ℕ),
    ⌜args = [a, n, x, y] ∧ IsUnion n S x y v S'⌝ * Assn.uf a n S'

/-- `ufUnion`, for a find procedure of any cost `F n`. -/
theorem ufUnion_meets {w : ℕ} {p : Program} {f find : ℕ} {F : ℕ → ℕ}
    (hp : p.procs[f]? = some (ufUnion find))
    (hfind : Meets w p find (ufFindSpec.withCost fun x _ => F x.1)) :
    Meets w p f (ufUnionSpec.withCost fun x _ => 2 * F x.1 + 67) := by
  sep_enter ⟨n, S⟩
  sep_step
  sep_step
  sep_apply Assn.uf_eq a n S
  have hlen := h_2.length
  have hrx := h_2.rep_lt x h
  have hry := h_2.rep_lt y h_1
  have hSx := h_2.rep_rep x h
  have hSy := h_2.rep_rep y h_1
  have hcx : t[n + S x] = classSize n S (S x) := by
    rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact (h_2.root _ hrx hSx).2.2
  have hcy : t[n + S y] = classSize n S (S y) := by
    rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact (h_2.root _ hry hSy).2.2
  sep_step
  · -- the same class: nothing changes
    sep_apply Assn.uf_intro h_2
    sep_run
  · sep_step
    sep_step
    sep_step
    obtain rfl : sx = classSize n S (S x) := hsx.trans hcx
    obtain rfl : sy = classSize n S (S y) := hsy.trans hcy
    have hsum := classSize_add_le n S hcond
    sep_step
    · -- the class of `x` is smaller: link `S x` below `S y`
      iterate 7 sep_step
      have hI := h_2.link hry hrx hSy hSx (Ne.symm hcond) hcond_1.le
      rw [Nat.add_comm (classSize n S (S y))] at hI
      sep_apply Assn.uf_intro hI
      sep_run
      exact isUnion_link (Or.inr ⟨rfl, rfl⟩)
    · -- link `S y` below `S x`
      iterate 3 sep_step
      sep_apply Assn.uf_intro (h_2.link hrx hry hSx hSy hcond hcond_1)
      sep_run
      exact isUnion_link (Or.inl ⟨rfl, rfl⟩)

/-! ### Costs up to a constant -/

section CostO

variable {w : ℕ} {p : Program} {f : ℕ}

theorem ufInit_meetsO (hw : 1 < 2 ^ w) (hp : p.procs[f]? = some ufInit) :
    MeetsO w p f ufInitSpec fun x _ => x.1 + 1 :=
  MeetsO.of_meets (ufInit_meets hw hp) ⟨45, fun _ => by dsimp only; wr_omega⟩

theorem ufFind_meetsO (hp : p.procs[f]? = some ufFind) :
    MeetsO w p f ufFindSpec fun x _ => Nat.log 2 x.1 + 1 :=
  MeetsO.of_meets (ufFind_meets hp) ⟨27, fun _ => by simp only [ufFindCost]; wr_omega⟩

theorem ufUnion_meetsO {find : ℕ} (hp : p.procs[f]? = some (ufUnion find))
    (hfind : MeetsO w p find ufFindSpec fun x _ => Nat.log 2 x.1 + 1) :
    MeetsO w p f ufUnionSpec fun x _ => Nat.log 2 x.1 + 1 :=
  MeetsO.of_callee hfind fun K hK => ⟨_, ufUnion_meets (F := fun n => K * (Nat.log 2 n + 1)) hp hK,
    ⟨2 * K + 67, fun _ => by
    dsimp only; wr_nlinarith⟩⟩

end CostO

/-! ### The module -/

/-- The union-find procedures, by name. `ufUnion` calls `ufFind`. -/
def ufMod : Module String := ⟨[("ufInit", fun _ => ufInit), ("ufFind", fun _ => ufFind),
  ("ufUnion", fun idx => ufUnion (idx "ufFind"))]⟩

/-- Every procedure of `ufMod` meets its specification, in every program that places the
module, with `O(n)` steps for the initialization and `O(log n)` steps for a find or a union. -/
theorem ufMod_meets {w : ℕ} {p : Program} {idx : String → ℕ} (hw : 1 < 2 ^ w)
    (hp : ufMod.Placed p idx) :
    MeetsO w p (idx "ufInit") ufInitSpec (fun x _ => x.1 + 1) ∧
    MeetsO w p (idx "ufFind") ufFindSpec (fun x _ => Nat.log 2 x.1 + 1) ∧
    MeetsO w p (idx "ufUnion") ufUnionSpec (fun x _ => Nat.log 2 x.1 + 1) := by
  have hfind := ufFind_meetsO (w := w) (hp.get (n := "ufFind") (b := fun _ => ufFind) (by simp [ufMod]))
  exact ⟨ufInit_meetsO hw (hp.get (n := "ufInit") (b := fun _ => ufInit) (by simp [ufMod])), hfind,
    ufUnion_meetsO (hp.get (n := "ufUnion") (b := fun idx => ufUnion (idx "ufFind"))
      (by simp [ufMod])) hfind⟩

end WordRAM.Std
