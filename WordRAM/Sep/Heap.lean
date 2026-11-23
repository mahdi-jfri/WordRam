module

public import WordRAM.Model

/-!
# Heaps: the memory cells an assertion owns

A separation logic splits memory into parts that different pieces of a program own. A *heap*
is such a part: a partial map from addresses to contents. Two heaps are *disjoint* when no address
is in both, and then their union is a heap again. A heap *is in* a memory when the memory agrees
with it at each of its addresses.

The facts here are the algebra that the separating conjunction (`WordRAM/Sep/Assn.lean`) needs:
union is associative, commutative on disjoint heaps, and has the empty heap as unit.
-/

@[expose] public section

namespace WordRAM

/-- A heap: the owned cells and their contents. `h a = none` means that `a` is not owned. -/
abbrev Heap := ℕ → Option ℕ

namespace Heap

/-- No address is owned by both heaps. -/
def Disjoint (h₁ h₂ : Heap) : Prop := ∀ a, h₁ a = none ∨ h₂ a = none

/-- The cells of both heaps. On disjoint heaps it is the usual union. -/
def union (h₁ h₂ : Heap) : Heap := fun a => (h₁ a).or (h₂ a)

/-- The heap that owns no cell. -/
def empty : Heap := fun _ => none

/-- The heap that owns only the cell `a`, with contents `v`. -/
def single (a v : ℕ) : Heap := fun x => if x = a then some v else none

/-- The memory `mem` agrees with the heap at each owned address. -/
def In (h : Heap) (mem : ℕ → ℕ) : Prop := ∀ a v, h a = some v → mem a = v

/-- Every owned address is a word at word size `w`. -/
def AddrOk (w : ℕ) (h : Heap) : Prop := ∀ a v, h a = some v → a < 2 ^ w

/-! ### Union and the empty heap -/

@[simp] theorem empty_apply (a : ℕ) : empty a = none := rfl

theorem union_apply (h₁ h₂ : Heap) (a : ℕ) : (h₁.union h₂) a = (h₁ a).or (h₂ a) := rfl

theorem union_apply_of_some {h₁ h₂ : Heap} {a v : ℕ} (h : h₁ a = some v) :
    (h₁.union h₂) a = some v := by
  simp [union_apply, h]

theorem union_apply_of_none {h₁ h₂ : Heap} {a : ℕ} (h : h₁ a = none) :
    (h₁.union h₂) a = h₂ a := by
  simp [union_apply, h]

@[simp] theorem empty_union (h : Heap) : empty.union h = h := by
  funext a; simp [union_apply]

@[simp] theorem union_empty (h : Heap) : h.union empty = h := by
  funext a; simp [union_apply]

theorem union_assoc (h₁ h₂ h₃ : Heap) :
    (h₁.union h₂).union h₃ = h₁.union (h₂.union h₃) := by
  funext a; simp only [union_apply]; cases h₁ a <;> rfl

theorem union_comm {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂) : h₁.union h₂ = h₂.union h₁ := by
  funext a
  simp only [union_apply]
  rcases hd a with h | h <;> simp [h]

theorem union_eq_none {h₁ h₂ : Heap} {a : ℕ} :
    (h₁.union h₂) a = none ↔ h₁ a = none ∧ h₂ a = none := by
  simp only [union_apply]; cases h₁ a <;> simp

/-! ### Disjointness -/

theorem Disjoint.symm {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂) : h₂.Disjoint h₁ :=
  fun a => (hd a).symm

theorem disjoint_comm {h₁ h₂ : Heap} : h₁.Disjoint h₂ ↔ h₂.Disjoint h₁ :=
  ⟨Disjoint.symm, Disjoint.symm⟩

@[simp] theorem disjoint_empty_left (h : Heap) : empty.Disjoint h := fun _ => Or.inl rfl

@[simp] theorem disjoint_empty_right (h : Heap) : h.Disjoint empty := fun _ => Or.inr rfl

theorem disjoint_union_left {h₁ h₂ h₃ : Heap} :
    (h₁.union h₂).Disjoint h₃ ↔ h₁.Disjoint h₃ ∧ h₂.Disjoint h₃ := by
  constructor
  · intro hd
    refine ⟨fun a => ?_, fun a => ?_⟩ <;> rcases hd a with h | h <;>
      simp_all [union_eq_none]
  · rintro ⟨hd₁, hd₂⟩ a
    rcases hd₁ a with h | h
    · rcases hd₂ a with h' | h'
      · exact Or.inl (union_eq_none.mpr ⟨h, h'⟩)
      · exact Or.inr h'
    · exact Or.inr h

theorem disjoint_union_right {h₁ h₂ h₃ : Heap} :
    h₁.Disjoint (h₂.union h₃) ↔ h₁.Disjoint h₂ ∧ h₁.Disjoint h₃ := by
  rw [disjoint_comm, disjoint_union_left, disjoint_comm (h₁ := h₂), disjoint_comm (h₁ := h₃)]

theorem disjoint_single_left {a v : ℕ} {h : Heap} : (single a v).Disjoint h ↔ h a = none := by
  constructor
  · intro hd
    rcases hd a with h' | h'
    · simp [single] at h'
    · exact h'
  · intro ha x
    by_cases hx : x = a
    · subst hx; exact Or.inr ha
    · exact Or.inl (by simp [single, hx])

/-! ### Agreement with a memory -/

@[simp] theorem in_empty (mem : ℕ → ℕ) : empty.In mem := fun _ _ h => by simp at h

theorem in_union {h₁ h₂ : Heap} {mem : ℕ → ℕ} (hd : h₁.Disjoint h₂) :
    (h₁.union h₂).In mem ↔ h₁.In mem ∧ h₂.In mem := by
  constructor
  · intro hin
    refine ⟨fun a v ha => hin a v (union_apply_of_some ha), fun a v ha => ?_⟩
    rcases hd a with h | h
    · exact hin a v (by rw [union_apply_of_none h, ha])
    · simp [h] at ha
  · rintro ⟨hin₁, hin₂⟩ a v ha
    cases h : h₁ a with
    | none => rw [union_apply_of_none h] at ha; exact hin₂ a v ha
    | some u => rw [union_apply_of_some h] at ha; cases ha; exact hin₁ a _ h

theorem In.of_union_left {h₁ h₂ : Heap} {mem : ℕ → ℕ} (hin : (h₁.union h₂).In mem) :
    h₁.In mem :=
  fun a v ha => hin a v (union_apply_of_some ha)

@[simp] theorem in_single {a v : ℕ} {mem : ℕ → ℕ} : (single a v).In mem ↔ mem a = v := by
  constructor
  · intro h; exact h a v (by simp [single])
  · intro h x u hx
    by_cases hxa : x = a
    · subst hxa; simp [single] at hx; rw [← hx, h]
    · simp [single, hxa] at hx

/-- Memory that is changed only outside a heap still agrees with the heap. -/
theorem In.congr {h : Heap} {mem mem' : ℕ → ℕ} (hin : h.In mem)
    (heq : ∀ a, h a ≠ none → mem' a = mem a) : h.In mem' := by
  intro a v ha
  rw [heq a (by simp [ha]), hin a v ha]

/-! ### Addresses -/

@[simp] theorem addrOk_empty (w : ℕ) : empty.AddrOk w := fun _ _ h => by simp at h

theorem addrOk_union {w : ℕ} {h₁ h₂ : Heap} :
    (h₁.union h₂).AddrOk w ↔ h₁.AddrOk w ∧ h₂.AddrOk w := by
  constructor
  · intro hok
    refine ⟨fun a v ha => hok a v (union_apply_of_some ha), fun a v ha => ?_⟩
    cases h : h₁ a with
    | none => exact hok a v (by rw [union_apply_of_none h, ha])
    | some u => exact hok a u (union_apply_of_some h)
  · rintro ⟨hok₁, hok₂⟩ a v ha
    cases h : h₁ a with
    | none => rw [union_apply_of_none h] at ha; exact hok₂ a v ha
    | some u => exact hok₁ a u h

@[simp] theorem addrOk_single {w a v : ℕ} : (single a v).AddrOk w ↔ a < 2 ^ w := by
  constructor
  · intro h; exact h a v (by simp [single])
  · intro h x u hx
    by_cases hxa : x = a
    · subst hxa; exact h
    · simp [single, hxa] at hx

/-! ### One cell -/

@[simp] theorem single_apply_self (a v : ℕ) : single a v a = some v := by simp [single]

theorem single_apply_of_ne {a v x : ℕ} (h : x ≠ a) : single a v x = none := by simp [single, h]

end Heap

end WordRAM
