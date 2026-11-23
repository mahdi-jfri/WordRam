module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr
public import Mathlib.Data.Nat.Log

/-!
# Bounds up to a constant

A cost proof gives a sum with explicit constants, such as `14 * n + 12`. A statement wants
only the shape of the bound, such as `n + 1`. This file gives the bridge.

* `Dominated f g`: there is a constant `K` with `f x ≤ K * g x` at every point. The bound
  holds for every input, not only for large ones, since a program must meet its bound on every
  input.
* `DominatedOn P f g`: the same, at the points where `P` holds.
* Closure lemmas: `of_le`, `refl`, `trans`, `mono_right`, `mono_left`, `weaken`, `add`,
  `const_mul`, `mul_const`, `const`, `mul`, `pow`, `mul_right`, `mul_left`, `of_sq`,
  `of_pow_succ`, `comp`, `sum_range`.
* The tactic `wram_dominated` proves `Dominated f g` or `DominatedOn P f g` for `f` built from
  `+`, `*`, constants, sums over ranges, and atoms. It leaves the goals `f x ≤ g x` that it
  cannot close.

A specification with a cost up to a constant has the form
`∃ K, Meets w p f { pre := fun x args => P x args * $ (K * g x args), post := … }`, which is
`MeetsO w p f S g` of `WordRAM/Sep/CostSpec.lean`. A caller gets `K` from each callee, proves its
own body with an explicit sum, and closes its own constant with `wram_dominated`, so no constant
appears in a statement.
-/

@[expose] public section

namespace WordRAM

variable {α β : Type*}

/-- `f` is at most a constant times `g`, at every point. -/
def Dominated (f g : α → ℕ) : Prop := ∃ K, ∀ x, f x ≤ K * g x

/-- `f` is at most a constant times `g`, at every point where `P` holds. -/
def DominatedOn (P : α → Prop) (f g : α → ℕ) : Prop := ∃ K, ∀ x, P x → f x ≤ K * g x

theorem dominated_iff_on {f g : α → ℕ} : Dominated f g ↔ DominatedOn (fun _ => True) f g := by
  simp [Dominated, DominatedOn]

theorem Dominated.of_on {f g : α → ℕ} (h : DominatedOn (fun _ => True) f g) : Dominated f g :=
  dominated_iff_on.mpr h

theorem Dominated.on {f g : α → ℕ} (h : Dominated f g) (P : α → Prop) : DominatedOn P f g := by
  obtain ⟨K, hK⟩ := h
  exact ⟨K, fun x _ => hK x⟩

namespace DominatedOn

variable {P Q : α → Prop} {f f₁ f₂ g g₁ g₂ : α → ℕ}

/-- A pointwise bound. -/
theorem of_le (h : ∀ x, P x → f x ≤ g x) : DominatedOn P f g :=
  ⟨1, fun x hx => by simpa using h x hx⟩

theorem refl : DominatedOn P g g := of_le fun _ _ => le_rfl

theorem trans {h : α → ℕ} (h₁ : DominatedOn P f g) (h₂ : DominatedOn P g h) :
    DominatedOn P f h := by
  obtain ⟨K₁, hK₁⟩ := h₁
  obtain ⟨K₂, hK₂⟩ := h₂
  refine ⟨K₁ * K₂, fun x hx => ?_⟩
  calc f x ≤ K₁ * g x := hK₁ x hx
    _ ≤ K₁ * (K₂ * h x) := Nat.mul_le_mul_left _ (hK₂ x hx)
    _ = K₁ * K₂ * h x := (Nat.mul_assoc _ _ _).symm

/-- A larger `g`. -/
theorem mono_right {g' : α → ℕ} (h : DominatedOn P f g) (hg : ∀ x, P x → g x ≤ g' x) :
    DominatedOn P f g' :=
  h.trans (of_le hg)

/-- A smaller `f`. -/
theorem mono_left {f' : α → ℕ} (hf : ∀ x, P x → f' x ≤ f x) (h : DominatedOn P f g) :
    DominatedOn P f' g :=
  (of_le hf).trans h

/-- A smaller set of points. -/
theorem weaken (hQP : ∀ x, Q x → P x) (h : DominatedOn P f g) : DominatedOn Q f g := by
  obtain ⟨K, hK⟩ := h
  exact ⟨K, fun x hx => hK x (hQP x hx)⟩

theorem add (h₁ : DominatedOn P f₁ g) (h₂ : DominatedOn P f₂ g) :
    DominatedOn P (fun x => f₁ x + f₂ x) g := by
  obtain ⟨K₁, hK₁⟩ := h₁
  obtain ⟨K₂, hK₂⟩ := h₂
  refine ⟨K₁ + K₂, fun x hx => ?_⟩
  rw [Nat.add_mul]
  exact Nat.add_le_add (hK₁ x hx) (hK₂ x hx)

theorem const_mul (c : ℕ) (h : DominatedOn P f g) : DominatedOn P (fun x => c * f x) g := by
  obtain ⟨K, hK⟩ := h
  refine ⟨c * K, fun x hx => ?_⟩
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (hK x hx)

theorem mul_const (c : ℕ) (h : DominatedOn P f g) : DominatedOn P (fun x => f x * c) g := by
  simpa only [Nat.mul_comm _ c] using h.const_mul c

/-- A constant is dominated by every `g` that is at least one. -/
theorem const (c : ℕ) (hg : ∀ x, P x → 1 ≤ g x) : DominatedOn P (fun _ => c) g :=
  ⟨c, fun x hx => by simpa using Nat.mul_le_mul_left c (hg x hx)⟩

theorem mul (h₁ : DominatedOn P f₁ g₁) (h₂ : DominatedOn P f₂ g₂) :
    DominatedOn P (fun x => f₁ x * f₂ x) (fun x => g₁ x * g₂ x) := by
  obtain ⟨K₁, hK₁⟩ := h₁
  obtain ⟨K₂, hK₂⟩ := h₂
  refine ⟨K₁ * K₂, fun x hx => ?_⟩
  calc f₁ x * f₂ x ≤ (K₁ * g₁ x) * (K₂ * g₂ x) := Nat.mul_le_mul (hK₁ x hx) (hK₂ x hx)
    _ = K₁ * K₂ * (g₁ x * g₂ x) := by ring

theorem pow (k : ℕ) (h : DominatedOn P f g) :
    DominatedOn P (fun x => f x ^ k) (fun x => g x ^ k) := by
  obtain ⟨K, hK⟩ := h
  refine ⟨K ^ k, fun x hx => ?_⟩
  rw [← Nat.mul_pow]
  exact Nat.pow_le_pow_left (hK x hx) k

/-- A factor of `g` that is at least one may be added on the right. -/
theorem mul_right (h : DominatedOn P f g₁) (hg : ∀ x, P x → 1 ≤ g₂ x) :
    DominatedOn P f (fun x => g₁ x * g₂ x) :=
  h.mono_right fun x hx => Nat.le_mul_of_pos_right _ (hg x hx)

/-- A factor of `g` that is at least one may be added on the left. -/
theorem mul_left (hg : ∀ x, P x → 1 ≤ g₁ x) (h : DominatedOn P f g₂) :
    DominatedOn P f (fun x => g₁ x * g₂ x) :=
  h.mono_right fun x hx => Nat.le_mul_of_pos_left _ (hg x hx)

theorem of_sq (h : DominatedOn P f (fun x => g x * g x)) : DominatedOn P f (fun x => g x ^ 2) := by
  simpa only [sq] using h

theorem of_pow_succ {k : ℕ} (h : DominatedOn P f (fun x => g x ^ k * g x)) :
    DominatedOn P f (fun x => g x ^ (k + 1)) := by
  simpa only [pow_succ] using h

/-- A change of variables. -/
theorem comp (h : DominatedOn P f g) (φ : β → α) :
    DominatedOn (fun y => P (φ y)) (fun y => f (φ y)) (fun y => g (φ y)) := by
  obtain ⟨K, hK⟩ := h
  exact ⟨K, fun y hy => hK (φ y) hy⟩

/-- A sum of `m x` terms, each dominated by `g₂ x`, is dominated by `g₁ x * g₂ x` when `m` is
dominated by `g₁`. -/
theorem sum_range {m : α → ℕ} {h : α → ℕ → ℕ} (hm : DominatedOn P m g₁)
    (hh : DominatedOn (fun q : α × ℕ => P q.1 ∧ q.2 < m q.1) (fun q => h q.1 q.2)
      (fun q => g₂ q.1)) :
    DominatedOn P (fun x => ∑ i ∈ Finset.range (m x), h x i) (fun x => g₁ x * g₂ x) := by
  obtain ⟨K₁, hK₁⟩ := hm
  obtain ⟨K₂, hK₂⟩ := hh
  refine ⟨K₁ * K₂, fun x hx => ?_⟩
  calc ∑ i ∈ Finset.range (m x), h x i ≤ ∑ _i ∈ Finset.range (m x), K₂ * g₂ x :=
        Finset.sum_le_sum fun i hi => hK₂ (x, i) ⟨hx, Finset.mem_range.mp hi⟩
    _ = m x * (K₂ * g₂ x) := by simp
    _ ≤ (K₁ * g₁ x) * (K₂ * g₂ x) := Nat.mul_le_mul_right _ (hK₁ x hx)
    _ = K₁ * K₂ * (g₁ x * g₂ x) := by ring

end DominatedOn

namespace Dominated

variable {f f₁ f₂ g g₁ g₂ : α → ℕ}

theorem of_le (h : ∀ x, f x ≤ g x) : Dominated f g :=
  of_on (DominatedOn.of_le fun x _ => h x)

theorem refl : Dominated g g := of_le fun _ => le_rfl

theorem trans {h : α → ℕ} (h₁ : Dominated f g) (h₂ : Dominated g h) : Dominated f h :=
  of_on ((h₁.on _).trans (h₂.on _))

theorem add (h₁ : Dominated f₁ g) (h₂ : Dominated f₂ g) : Dominated (fun x => f₁ x + f₂ x) g :=
  of_on ((h₁.on _).add (h₂.on _))

theorem mul (h₁ : Dominated f₁ g₁) (h₂ : Dominated f₂ g₂) :
    Dominated (fun x => f₁ x * f₂ x) (fun x => g₁ x * g₂ x) :=
  of_on ((h₁.on _).mul (h₂.on _))

theorem const_mul (c : ℕ) (h : Dominated f g) : Dominated (fun x => c * f x) g :=
  of_on ((h.on _).const_mul c)

theorem comp (h : Dominated f g) (φ : β → α) :
    Dominated (fun y => f (φ y)) (fun y => g (φ y)) := by
  obtain ⟨K, hK⟩ := h
  exact ⟨K, fun y => hK (φ y)⟩

/-- The constant of a bound. -/
theorem exists_le (h : Dominated f g) : ∃ K, ∀ x, f x ≤ K * g x := h

end Dominated

/-! ### The tactic -/

/-- Prove `1 ≤ g x` for a `g` that is at least one. -/
syntax "wram_dom_pos" : tactic
macro_rules
  | `(tactic| wram_dom_pos) =>
    `(tactic| (intro x hx
               try dsimp only at hx ⊢
               first
                 | omega
                 | exact Nat.one_le_iff_ne_zero.mpr (by positivity)))

/-- Prove a pointwise bound `f x ≤ g x` under `P x`. -/
syntax "wram_dom_le" : tactic
macro_rules
  | `(tactic| wram_dom_le) =>
    `(tactic| (intro x hx
               try dsimp only at hx ⊢
               try simp only [true_and, and_true, pow_one, pow_zero] at hx ⊢
               first
                 | omega
                 | (gcongr <;> omega)))

/-- One step of `wram_dominated` that closes the goal, or fails. -/
syntax "wram_dom_core" : tactic
macro_rules
  | `(tactic| wram_dom_core) =>
    `(tactic| first
      | with_reducible exact DominatedOn.refl
      | (with_reducible refine DominatedOn.of_le ?_); wram_dom_le
      | (with_reducible refine DominatedOn.add ?_ ?_) <;> wram_dom_core
      | (with_reducible refine DominatedOn.const_mul _ ?_); wram_dom_core
      | (with_reducible refine DominatedOn.mul_const _ ?_); wram_dom_core
      | (with_reducible refine DominatedOn.const _ ?_); wram_dom_pos
      | (with_reducible refine DominatedOn.of_sq ?_); wram_dom_core
      | (with_reducible refine DominatedOn.of_pow_succ ?_); wram_dom_core
      | (with_reducible refine DominatedOn.mul ?_ ?_) <;> wram_dom_core
      | (with_reducible refine DominatedOn.sum_range ?_ ?_) <;> wram_dom_core
      | (with_reducible refine DominatedOn.pow _ ?_); wram_dom_core
      | ((with_reducible refine DominatedOn.mul_right ?_ ?_); (focus wram_dom_core); wram_dom_pos)
      | ((with_reducible refine DominatedOn.mul_left ?_ ?_); (focus wram_dom_pos); wram_dom_core))

/-- One step of `wram_dominated` that may leave pointwise goals. -/
syntax "wram_dom_open" : tactic
macro_rules
  | `(tactic| wram_dom_open) =>
    `(tactic| first
      | wram_dom_core
      | (with_reducible refine DominatedOn.add ?_ ?_) <;> wram_dom_open
      | (with_reducible refine DominatedOn.const_mul _ ?_); wram_dom_open
      | (with_reducible refine DominatedOn.mul_const _ ?_); wram_dom_open
      | (with_reducible refine DominatedOn.sum_range ?_ ?_) <;> wram_dom_open
      | (with_reducible refine DominatedOn.mul ?_ ?_) <;> wram_dom_open
      | ((with_reducible refine DominatedOn.of_le ?_);
         intro $(Lean.mkIdent `x):ident $(Lean.mkIdent `hx):ident;
         (try dsimp only at $(Lean.mkIdent `hx):ident ⊢)))

/-- Prove `Dominated f g` or `DominatedOn P f g`, for `f` built from `+`, `*`, constants, sums
over `Finset.range`, and atoms. Constants are terms without the variable. The goals `f x ≤ g x`
that remain, for atoms `f`, are left to the user. -/
syntax "wram_dominated" : tactic
macro_rules
  | `(tactic| wram_dominated) =>
    `(tactic| ((try with_reducible refine Dominated.of_on ?_); wram_dom_open))

/-! ### Tests -/

example : Dominated (fun n => 14 * n + 12) (fun n => n + 1) := by wram_dominated

example (K₁ K₂ : ℕ) :
    Dominated (fun n => K₁ * (n + 1) + K₂ * n * (Nat.log 2 n + 1) + 37)
      (fun n => (n + 1) * (Nat.log 2 n + 1)) := by
  wram_dominated

example (K : ℕ) :
    Dominated (fun n => ∑ i ∈ Finset.range n, K * (i + 1)) (fun n => (n + 1) ^ 2) := by
  wram_dominated

/-- A bound that the tactic cannot finish: it leaves the atom. -/
example : DominatedOn (fun n => 4 ≤ n) (fun n => 3 * n + 2 ^ n) (fun n => 2 ^ n) := by
  wram_dominated
  have : x < 2 ^ x := Nat.lt_two_pow_self
  omega

end WordRAM
