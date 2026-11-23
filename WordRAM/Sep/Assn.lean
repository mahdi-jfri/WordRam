module

public import WordRAM.Sep.Heap
public import Mathlib.Order.CompleteLattice.Basic
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Algebra.Group.Defs

/-!
# Assertions with time credits

An assertion describes what a piece of a program owns: some memory cells (a heap) and some time
credits (an integer). One credit pays for one step of the machine. A negative number of credits is
a debt; with integers, paying `k` steps is the rewrite of `$ c` to `$ (c - k)`, and a single
inequality at the end of a proof shows that no debt is left.

* `Assn` is a complete lattice, as a function type. Entailment is `≤`, and `⨆ x, P x` says that
  some `x` has `P x`.
* The separating conjunction `P * Q` splits the cells into two disjoint parts and the credits into
  two summands. It is the multiplication of a `CommMonoid` with `emp` as `1`, so the lemmas of
  Mathlib on commutative monoids apply, and it is monotone (`IsOrderedMonoid`), so `gcongr` and
  `mul_le_mul'` work.
* The logic is *affine*: what may be thrown away is `gc`, any cells with no debt. The entailment
  that throws things away is `P ≤ Q * gc`.

The notations `a ↦ v`, `$ z` and `⌜φ⌝` are scoped: `open WordRAM.Sep` to use them. The arrow `↦`
then also parses as an infix, so in such a file write `fun x => e`, not `fun x : T ↦ e`. The
arrow binds less tightly than `+` and `*`, so `a + i ↦ v` is a cell, and a cell in a product
needs parentheses: `(a ↦ v) * P`.
-/

@[expose] public section

namespace WordRAM

/-- An assertion: a property of the owned cells and of the credits held. -/
def Assn : Type := Heap → ℤ → Prop

namespace Assn

instance : CompleteLattice Assn := inferInstanceAs (CompleteLattice (Heap → ℤ → Prop))

theorem le_def {P Q : Assn} : P ≤ Q ↔ ∀ h c, P h c → Q h c := Iff.rfl

@[ext] theorem ext {P Q : Assn} (H : ∀ h c, P h c ↔ Q h c) : P = Q :=
  funext fun h => funext fun c => propext (H h c)

/-- Move along equal assertions and equal numbers of credits. -/
theorem apply_congr {P Q : Assn} {h : Heap} {c c' : ℤ} (hPQ : P = Q) (hc : c = c') (hP : P h c) :
    Q h c' := hPQ ▸ hc ▸ hP

theorem le_antisymm' {P Q : Assn} (h₁ : P ≤ Q) (h₂ : Q ≤ P) : P = Q := le_antisymm h₁ h₂

@[simp] theorem iSup_apply {ι : Sort*} (P : ι → Assn) (h : Heap) (c : ℤ) :
    (⨆ i, P i) h c ↔ ∃ i, P i h c :=
  ⟨fun hx => (iSup_le (a := fun h c => ∃ i, P i h c) fun i _ _ hi => ⟨i, hi⟩) h c hx,
    fun ⟨i, hi⟩ => le_iSup P i h c hi⟩

@[simp] theorem iInf_apply {ι : Sort*} (P : ι → Assn) (h : Heap) (c : ℤ) :
    (⨅ i, P i) h c ↔ ∀ i, P i h c :=
  ⟨fun hx i => iInf_le P i h c hx,
    fun hx => (le_iInf (a := fun h c => ∀ i, P i h c) fun i _ _ hi => hi i) h c hx⟩

@[simp] theorem top_apply (h : Heap) (c : ℤ) : (⊤ : Assn) h c := trivial

@[simp] theorem bot_apply (h : Heap) (c : ℤ) : ¬ (⊥ : Assn) h c := id

@[simp] theorem sup_apply (P Q : Assn) (h : Heap) (c : ℤ) : (P ⊔ Q) h c ↔ P h c ∨ Q h c :=
  Iff.rfl

@[simp] theorem inf_apply (P Q : Assn) (h : Heap) (c : ℤ) : (P ⊓ Q) h c ↔ P h c ∧ Q h c :=
  Iff.rfl

theorem iSup_le_iff' {ι : Sort*} {P : ι → Assn} {Q : Assn} : (⨆ i, P i) ≤ Q ↔ ∀ i, P i ≤ Q :=
  iSup_le_iff

theorem le_iSup_of {ι : Sort*} {P : Assn} {Q : ι → Assn} (i : ι) (h : P ≤ Q i) :
    P ≤ ⨆ i, Q i :=
  le_trans h (le_iSup Q i)

/-! ### The basic assertions -/

/-- Owns nothing and holds no credits. -/
def emp : Assn := fun h c => h = Heap.empty ∧ c = 0

/-- The separating conjunction: the cells split into two disjoint parts, and the credits into
two summands, one for each side. -/
def star (P Q : Assn) : Assn := fun h c =>
  ∃ h₁ h₂ c₁ c₂, h₁.Disjoint h₂ ∧ h = h₁.union h₂ ∧ c = c₁ + c₂ ∧ P h₁ c₁ ∧ Q h₂ c₂

/-- The fact `φ` holds; owns nothing and holds no credits. -/
def pure (φ : Prop) : Assn := fun h c => φ ∧ h = Heap.empty ∧ c = 0

/-- Holds `z` credits (a debt if `z < 0`), and owns no cell. -/
def credits (z : ℤ) : Assn := fun h c => h = Heap.empty ∧ c = z

/-- Owns exactly the cell `a`, which holds `v`. -/
def pointsTo (a v : ℕ) : Assn := fun h c => h = Heap.single a v ∧ c = 0

/-- What may be thrown away: any cells, and credits that are not a debt. -/
def gc : Assn := fun _ c => 0 ≤ c

/-- The assertion never holds with a debt. -/
def NoDebt (P : Assn) : Prop := ∀ h c, P h c → 0 ≤ c

/-! ### The commutative monoid -/

theorem star_comm (P Q : Assn) : star P Q = star Q P := by
  ext h c
  constructor <;>
  · rintro ⟨h₁, h₂, c₁, c₂, hd, rfl, rfl, hP, hQ⟩
    exact ⟨h₂, h₁, c₂, c₁, hd.symm, Heap.union_comm hd, add_comm _ _, hQ, hP⟩

theorem star_assoc (P Q R : Assn) : star (star P Q) R = star P (star Q R) := by
  ext h c
  constructor
  · rintro ⟨h₁₂, h₃, c₁₂, c₃, hd, rfl, rfl, ⟨h₁, h₂, c₁, c₂, hd₁₂, rfl, rfl, hP, hQ⟩, hR⟩
    rw [Heap.disjoint_union_left] at hd
    refine ⟨h₁, h₂.union h₃, c₁, c₂ + c₃, ?_, Heap.union_assoc _ _ _, by ring,
      hP, h₂, h₃, c₂, c₃, hd.2, rfl, rfl, hQ, hR⟩
    exact Heap.disjoint_union_right.mpr ⟨hd₁₂, hd.1⟩
  · rintro ⟨h₁, h₂₃, c₁, c₂₃, hd, rfl, rfl, hP, ⟨h₂, h₃, c₂, c₃, hd₂₃, rfl, rfl, hQ, hR⟩⟩
    rw [Heap.disjoint_union_right] at hd
    refine ⟨h₁.union h₂, h₃, c₁ + c₂, c₃, ?_, (Heap.union_assoc _ _ _).symm, by omega,
      ⟨h₁, h₂, c₁, c₂, hd.1, rfl, rfl, hP, hQ⟩, hR⟩
    exact Heap.disjoint_union_left.mpr ⟨hd.2, hd₂₃⟩

theorem emp_star (P : Assn) : star emp P = P := by
  ext h c
  constructor
  · rintro ⟨h₁, h₂, c₁, c₂, -, rfl, rfl, ⟨rfl, rfl⟩, hP⟩
    simpa using hP
  · intro hP
    exact ⟨Heap.empty, h, 0, c, Heap.disjoint_empty_left h, by simp, by simp, ⟨rfl, rfl⟩, hP⟩

instance : CommMonoid Assn where
  mul := star
  one := emp
  mul_assoc := star_assoc
  one_mul := emp_star
  mul_one P := by change star P emp = P; rw [star_comm]; exact emp_star P
  mul_comm := star_comm

theorem one_def : (1 : Assn) = emp := rfl

theorem mul_def (P Q : Assn) : P * Q = star P Q := rfl

/-- Unfold the separating conjunction at a heap and a number of credits. -/
theorem mul_apply {P Q : Assn} {h : Heap} {c : ℤ} :
    (P * Q) h c ↔
      ∃ h₁ h₂ c₁ c₂, h₁.Disjoint h₂ ∧ h = h₁.union h₂ ∧ c = c₁ + c₂ ∧ P h₁ c₁ ∧ Q h₂ c₂ :=
  Iff.rfl

theorem one_apply {h : Heap} {c : ℤ} : (1 : Assn) h c ↔ h = Heap.empty ∧ c = 0 := Iff.rfl

/-- Build a separating conjunction from its two parts. -/
theorem mul_intro {P Q : Assn} {h₁ h₂ : Heap} {c₁ c₂ : ℤ} (hd : h₁.Disjoint h₂)
    (hP : P h₁ c₁) (hQ : Q h₂ c₂) : (P * Q) (h₁.union h₂) (c₁ + c₂) :=
  ⟨h₁, h₂, c₁, c₂, hd, rfl, rfl, hP, hQ⟩

theorem mul_le_mul_of_le {P P' Q Q' : Assn} (hP : P ≤ P') (hQ : Q ≤ Q') : P * Q ≤ P' * Q' := by
  rintro h c ⟨h₁, h₂, c₁, c₂, hd, rfl, rfl, hp, hq⟩
  exact ⟨h₁, h₂, c₁, c₂, hd, rfl, rfl, hP _ _ hp, hQ _ _ hq⟩

instance : IsOrderedMonoid Assn where
  mul_le_mul_left _ _ h _ := mul_le_mul_of_le h le_rfl

/-! ### `⨆` and `⊥` with `*` -/

theorem iSup_mul {ι : Sort*} (P : ι → Assn) (Q : Assn) : (⨆ i, P i) * Q = ⨆ i, P i * Q := by
  ext h c
  simp only [mul_apply, iSup_apply]
  constructor
  · rintro ⟨h₁, h₂, c₁, c₂, hd, rfl, rfl, ⟨i, hP⟩, hQ⟩
    exact ⟨i, h₁, h₂, c₁, c₂, hd, rfl, rfl, hP, hQ⟩
  · rintro ⟨i, h₁, h₂, c₁, c₂, hd, rfl, rfl, hP, hQ⟩
    exact ⟨h₁, h₂, c₁, c₂, hd, rfl, rfl, ⟨i, hP⟩, hQ⟩

theorem mul_iSup {ι : Sort*} (P : Assn) (Q : ι → Assn) : P * (⨆ i, Q i) = ⨆ i, P * Q i := by
  rw [mul_comm, iSup_mul]; simp only [mul_comm]

@[simp] theorem bot_mul (P : Assn) : ⊥ * P = ⊥ := by
  ext h c; simp [mul_apply]

@[simp] theorem mul_bot (P : Assn) : P * ⊥ = ⊥ := by rw [mul_comm, bot_mul]

/-! ### Pure facts -/

@[simp] theorem pure_apply {φ : Prop} {h : Heap} {c : ℤ} :
    pure φ h c ↔ φ ∧ h = Heap.empty ∧ c = 0 := Iff.rfl

theorem pure_mul_apply {φ : Prop} {P : Assn} {h : Heap} {c : ℤ} :
    (pure φ * P) h c ↔ φ ∧ P h c := by
  constructor
  · rintro ⟨h₁, h₂, c₁, c₂, -, rfl, rfl, ⟨hφ, rfl, rfl⟩, hP⟩
    exact ⟨hφ, by simpa using hP⟩
  · rintro ⟨hφ, hP⟩
    exact ⟨Heap.empty, h, 0, c, Heap.disjoint_empty_left h, by simp, by simp, ⟨hφ, rfl, rfl⟩, hP⟩

theorem mul_pure_apply {φ : Prop} {P : Assn} {h : Heap} {c : ℤ} :
    (P * pure φ) h c ↔ P h c ∧ φ := by
  rw [mul_comm, pure_mul_apply, and_comm]

@[simp] theorem pure_true : pure True = 1 := by
  ext h c; simp [one_apply]

theorem pure_and (φ ψ : Prop) : pure (φ ∧ ψ) = pure φ * pure ψ := by
  ext h c; rw [pure_mul_apply]; simp only [pure_apply]; tauto

theorem pure_false_mul (P : Assn) : pure False * P = ⊥ := by
  ext h c; simp [pure_mul_apply]

/-- To prove an entailment from `⌜φ⌝ * P`, one may assume `φ`. -/
theorem pure_mul_le {φ : Prop} {P Q : Assn} : pure φ * P ≤ Q ↔ (φ → P ≤ Q) := by
  constructor
  · intro H hφ h c hP; exact H h c (pure_mul_apply.mpr ⟨hφ, hP⟩)
  · intro H h c hP; obtain ⟨hφ, hP⟩ := pure_mul_apply.mp hP; exact H hφ h c hP

/-- To prove `⌜φ⌝ * Q` from `P`, prove `φ` and `Q`. -/
theorem le_pure_mul {φ : Prop} {P Q : Assn} (hφ : φ) (h : P ≤ Q) : P ≤ pure φ * Q :=
  fun _ _ hP => pure_mul_apply.mpr ⟨hφ, h _ _ hP⟩

theorem pure_le_one (φ : Prop) : pure φ ≤ 1 := fun _ _ h => ⟨h.2.1, h.2.2⟩

/-! ### Credits -/

@[simp] theorem credits_apply {z : ℤ} {h : Heap} {c : ℤ} :
    credits z h c ↔ h = Heap.empty ∧ c = z := Iff.rfl

theorem credits_mul_apply {z : ℤ} {P : Assn} {h : Heap} {c : ℤ} :
    (credits z * P) h c ↔ P h (c - z) := by
  constructor
  · rintro ⟨h₁, h₂, c₁, c₂, -, rfl, rfl, ⟨rfl, rfl⟩, hP⟩
    simpa using hP
  · intro hP
    exact ⟨Heap.empty, h, z, c - z, Heap.disjoint_empty_left h, by simp, by ring, ⟨rfl, rfl⟩, hP⟩

theorem mul_credits_apply {z : ℤ} {P : Assn} {h : Heap} {c : ℤ} :
    (P * credits z) h c ↔ P h (c - z) := by
  rw [mul_comm, credits_mul_apply]

theorem credits_add (a b : ℤ) : credits (a + b) = credits a * credits b := by
  ext h c
  rw [credits_mul_apply]; simp only [credits_apply]; constructor <;> rintro ⟨h, hc⟩ <;>
    exact ⟨h, by omega⟩

@[simp] theorem credits_zero : credits 0 = 1 := by
  ext h c; simp [one_apply]

theorem credits_mul_credits (a b : ℤ) : credits a * credits b = credits (a + b) :=
  (credits_add a b).symm

/-- Credits and the same debt cancel. -/
theorem credits_mul_credits_neg (a : ℤ) : credits a * credits (-a) = 1 := by
  rw [credits_mul_credits, add_neg_cancel, credits_zero]

/-- Spend `a` of the credits `c`. -/
theorem credits_sub (c a : ℤ) : credits c = credits a * credits (c - a) := by
  rw [credits_mul_credits]; ring_nf

/-! ### Points-to -/

@[simp] theorem pointsTo_apply {a v : ℕ} {h : Heap} {c : ℤ} :
    pointsTo a v h c ↔ h = Heap.single a v ∧ c = 0 := Iff.rfl

/-- One cell is not owned twice. -/
theorem pointsTo_mul_pointsTo_same (a v u : ℕ) : pointsTo a v * pointsTo a u = ⊥ := by
  ext h c
  simp only [mul_apply, pointsTo_apply, bot_apply, iff_false]
  rintro ⟨h₁, h₂, c₁, c₂, hd, -, -, ⟨rfl, -⟩, ⟨rfl, -⟩⟩
  rcases hd a with h | h <;> simp at h

/-- Two cells that are both owned have different addresses. -/
theorem pointsTo_mul_pointsTo_ne {a b v u : ℕ} {P : Assn} (hab : a = b → P ≤ ⊥)
    (H : a ≠ b → pointsTo a v * pointsTo b u ≤ P) : pointsTo a v * pointsTo b u ≤ P := by
  by_cases h : a = b
  · subst h; rw [pointsTo_mul_pointsTo_same]; exact bot_le
  · exact H h

/-! ### Garbage -/

@[simp] theorem gc_apply {h : Heap} {c : ℤ} : gc h c ↔ 0 ≤ c := Iff.rfl

theorem le_gc_iff {P : Assn} : P ≤ gc ↔ NoDebt P := Iff.rfl

theorem gc_mul_gc : gc * gc = gc := by
  ext h c
  constructor
  · rintro ⟨h₁, h₂, c₁, c₂, -, -, rfl, h₁', h₂'⟩
    exact add_nonneg h₁' h₂'
  · intro hc
    exact ⟨h, Heap.empty, c, 0, Heap.disjoint_empty_right h, by simp, by simp, hc, le_rfl⟩

theorem one_le_gc : (1 : Assn) ≤ gc := fun _ _ h => le_of_eq h.2.symm

theorem le_mul_gc (P : Assn) : P ≤ P * gc :=
  le_of_eq_of_le (mul_one P).symm (mul_le_mul_of_le le_rfl one_le_gc)

theorem mul_gc_mul_gc (P : Assn) : P * gc * gc = P * gc := by rw [mul_assoc, gc_mul_gc]

/-- Throw away a part with no debt. -/
theorem mul_le_mul_gc {P R : Assn} (hR : NoDebt R) : P * R ≤ P * gc :=
  mul_le_mul_of_le le_rfl hR

theorem credits_le_gc {z : ℤ} (hz : 0 ≤ z) : credits z ≤ gc := fun _ _ h => h.2 ▸ hz

theorem top_mul_gc : ⊤ * gc = ⊤ :=
  top_le_iff.mp (le_trans (le_mul_gc ⊤) le_rfl)

theorem le_mul_top (P : Assn) : P ≤ P * ⊤ :=
  le_of_eq_of_le (mul_one P).symm (mul_le_mul_of_le le_rfl le_top)

theorem top_mul_top : (⊤ : Assn) * ⊤ = ⊤ := top_le_iff.mp (le_mul_top ⊤)

theorem pure_credits_le_mul_top (φ : Prop) (z : ℤ) (P : Assn) : pure φ * credits z * P ≤ P * ⊤ := by
  rw [mul_comm P]; exact mul_le_mul_of_le le_top le_rfl

/-- Add garbage cells and nonnegative credits to an assertion that already has garbage. -/
theorem mul_gc_union {P : Assn} {h g : Heap} {c d : ℤ} (hP : (P * gc) h c) (hd : h.Disjoint g)
    (hdc : 0 ≤ d) : (P * gc) (h.union g) (c + d) := by
  rw [← mul_gc_mul_gc]; exact mul_intro hd hP hdc

/-- A fact, credits and an assertion, at a heap and a number of credits. -/
theorem pure_credits_apply {φ : Prop} {z : ℤ} {P : Assn} {h : Heap} {c : ℤ} :
    (pure φ * credits z * P) h c ↔ φ ∧ P h (c - z) := by
  rw [mul_assoc, pure_mul_apply, credits_mul_apply]

/-- Compare two assertions in the form `⌜φ⌝ * $ z * H`. -/
theorem pure_credits_mono {φ φ' : Prop} {z z' : ℤ} {H H' : Assn} (hφ : φ → φ') (hz : z = z')
    (hH : φ → H ≤ H') : pure φ * credits z * H ≤ pure φ' * credits z' * H' := by
  intro h c hx
  rw [pure_credits_apply] at hx ⊢
  exact ⟨hφ hx.1, hz ▸ hH hx.1 _ _ hx.2⟩

/-- Put a fact and credits in front of an assertion that has garbage. -/
theorem pure_credits_mul_gc_apply {φ : Prop} {z : ℤ} {P : Assn} {h : Heap} {c : ℤ} (hφ : φ)
    (hP : (P * gc) h c) : (pure φ * credits z * P * gc) h (c + z) := by
  rw [mul_assoc, pure_credits_apply]; exact ⟨hφ, by simpa using hP⟩

/-! ### No debt -/

theorem NoDebt.of_le {P Q : Assn} (h : P ≤ Q) (hQ : NoDebt Q) : NoDebt P :=
  fun h' c hP => hQ h' c (h _ _ hP)

theorem noDebt_one : NoDebt 1 := fun _ _ h => le_of_eq h.2.symm

theorem noDebt_emp : NoDebt emp := noDebt_one

theorem noDebt_pure (φ : Prop) : NoDebt (pure φ) := fun _ _ h => le_of_eq h.2.2.symm

theorem noDebt_credits {z : ℤ} (hz : 0 ≤ z) : NoDebt (credits z) := credits_le_gc hz

theorem noDebt_pointsTo (a v : ℕ) : NoDebt (pointsTo a v) := fun _ _ h => le_of_eq h.2.symm

theorem noDebt_gc : NoDebt gc := fun _ _ h => h

theorem noDebt_bot : NoDebt ⊥ := fun _ _ h => h.elim

theorem NoDebt.mul {P Q : Assn} (hP : NoDebt P) (hQ : NoDebt Q) : NoDebt (P * Q) := by
  rintro h c ⟨h₁, h₂, c₁, c₂, -, -, rfl, hp, hq⟩
  exact add_nonneg (hP _ _ hp) (hQ _ _ hq)

theorem noDebt_iSup {ι : Sort*} {P : ι → Assn} (hP : ∀ i, NoDebt (P i)) : NoDebt (⨆ i, P i) := by
  intro h c hc
  obtain ⟨i, hi⟩ := (iSup_apply P h c).mp hc
  exact hP i h c hi

theorem NoDebt.sup {P Q : Assn} (hP : NoDebt P) (hQ : NoDebt Q) : NoDebt (P ⊔ Q) := by
  rintro h c (hp | hq)
  · exact hP h c hp
  · exact hQ h c hq

theorem noDebt_prod {ι : Type*} (s : Finset ι) {P : ι → Assn} (hP : ∀ i ∈ s, NoDebt (P i)) :
    NoDebt (∏ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using noDebt_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hP a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hP i (Finset.mem_insert_of_mem hi))

/-- With no debt in `P`, the whole of `P` may be thrown away. -/
theorem NoDebt.le_gc {P : Assn} (hP : NoDebt P) : P ≤ gc := hP

/-! ### Owning a heap -/

/-- The cells that `P * Q` owns split into cells for `P` and cells for `Q`, both inside the
memory. -/
theorem mul_in {P Q : Assn} {h : Heap} {c : ℤ} {mem : ℕ → ℕ} (hPQ : (P * Q) h c)
    (hin : h.In mem) :
    ∃ h₁ h₂ c₁ c₂, h₁.Disjoint h₂ ∧ h = h₁.union h₂ ∧ c = c₁ + c₂ ∧ P h₁ c₁ ∧ Q h₂ c₂ ∧
      h₁.In mem ∧ h₂.In mem := by
  obtain ⟨h₁, h₂, c₁, c₂, hd, rfl, rfl, hp, hq⟩ := hPQ
  obtain ⟨hin₁, hin₂⟩ := (Heap.in_union hd).mp hin
  exact ⟨h₁, h₂, c₁, c₂, hd, rfl, rfl, hp, hq, hin₁, hin₂⟩

end Assn

/-! ### Notation -/

namespace Sep

/-- `a ↦ v`: owns the cell `a`, which holds `v`. -/
scoped infix:60 " ↦ " => Assn.pointsTo

/-- `$ z`: holds `z` credits. -/
scoped prefix:max "$ " => Assn.credits

/-- `⌜φ⌝`: the fact `φ`, owning nothing. -/
scoped notation "⌜" φ "⌝" => Assn.pure φ

end Sep

end WordRAM
