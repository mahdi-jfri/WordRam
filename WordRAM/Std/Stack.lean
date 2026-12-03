module

public import WordRAM.Sep.Tactic
public import WordRAM.Sep.CostSpec
public import WordRAM.Sep.Layouts
public import WordRAM.Syntax
public import WordRAM.Module
public import WordRAM.Cost.Dominated

/-!
# Stacks and queues in arrays

A stack is a list with a capacity, `Assn.vec a cap l` (`WordRAM/Sep/Layouts.lean`): its length
at `a`, its elements from `a + 1` on, and the unused cells up to `a + cap`. A queue is a new
layout, `Assn.queue a cap hd l`: the head index at `a`, the tail index at `a + 1`, and a buffer
of `cap` cells from `a + 2` on, which holds the elements `l` from index `hd` on.

* Stacks: `stackNew (h, cap)` takes a new empty stack from the tank at the heap pointer `h` and
  returns the new pointer. Then `stackPush (a, x)` (when the stack is not full), `stackPop (a)`
  (when it is not empty) and `stackSize (a)`.
* Queues: `queueNew (h, cap)`, `enqueue (a, x)`, `dequeue (a)` and `queueSize (a)`, in the same
  way. The buffer is not circular: a queue takes at most `cap` elements in its whole life.

Each costs at most `24` steps. The module `stackMod` holds the bodies by name, and
`stackMod_meets` gives all specifications with the cost `O(1)`.
-/

@[expose] public section

open WordRAM.Sep

namespace WordRAM.Std

/-! ### Word facts of a stack -/

instance AtomWords.vec {w a cap : ℕ} {l : List ℕ} :
    AtomWords w (Assn.vec a cap l) (l.length ≤ cap ∧ a + 1 + cap ≤ 2 ^ w ∧ ∀ x ∈ l, x < 2 ^ w) :=
  ⟨WordFact.vec a cap l⟩

instance Affine.vec {a cap : ℕ} {l : List ℕ} : Affine (Assn.vec a cap l) := ⟨Assn.noDebt_vec a cap l⟩

instance Affine.vecRest {a cap : ℕ} {l : List ℕ} : Affine (Assn.vecRest a cap l) :=
  ⟨Assn.noDebt_vecRest a cap l⟩

/-- A stack in its parts: the length, the elements and the unused cells. -/
theorem vec_eq_parts (a cap : ℕ) (l : List ℕ) : Assn.vec a cap l = ⌜l.length ≤ cap⌝ *
    (a ↦ l.length) * Assn.list (a + 1) l * Assn.block (a + 1 + l.length) (cap - l.length) := by
  simp only [Assn.vec, Assn.seq, mul_assoc]

/-! ### Push -/

wram_def stackPush (a, x) {
  n := mem[a]
  mem[a + 1 + n] := x
  mem[a] := n + 1
  return 0
}

/-- Push `x` on the stack `l` of capacity `cap` at `a`, when there is room. -/
def stackPushSpec : Spec (ℕ × List ℕ) where
  pre := fun (cap, l) args => ⨆ (a : ℕ) (x : ℕ), ⌜args = [a, x] ∧ l.length < cap⌝ * Assn.vec a cap l
  post := fun (cap, l) args v => ⨆ (a : ℕ) (x : ℕ), ⌜args = [a, x] ∧ v = 0⌝ *
    Assn.vec a cap (l ++ [x])

theorem stackPush_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some stackPush) :
    Meets w p f (stackPushSpec.withCost fun _ _ => 20) := by
  sep_enter ⟨cap, l⟩
  sep_apply Assn.vec_eq_iSup h
  sep_run
  rw [Assn.vec_concat h x]
  sep_entail

/-! ### Pop -/

wram_def stackPop (a) {
  n := mem[a] - 1
  mem[a] := n
  return mem[a + 1 + n]
}

/-- Pop the top `x` of the stack `l ++ [x]` at `a`. -/
def stackPopSpec : Spec (ℕ × List ℕ × ℕ) where
  pre := fun (cap, l, x) args => ⨆ (a : ℕ), ⌜args = [a]⌝ * Assn.vec a cap (l ++ [x])
  post := fun (cap, l, x) args v => ⨆ (a : ℕ), ⌜args = [a] ∧ v = x⌝ * Assn.vec a cap l

theorem stackPop_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some stackPop) :
    Meets w p f (stackPopSpec.withCost fun _ _ => 17) := by
  sep_enter ⟨cap, l, x⟩
  sep_words
  have hl : l.length < cap := by simp at hwords; wr_omega
  sep_apply Assn.vec_concat hl x
  sep_run
  sep_apply Assn.vec_le_of_parts hl x
  sep_entail

/-! ### Size, and a new stack -/

wram_def stackSize (a) {
  return mem[a]
}

/-- The number of elements of the stack `l` at `a`. -/
def stackSizeSpec : Spec (ℕ × List ℕ) where
  pre := fun (cap, l) args => ⨆ (a : ℕ), ⌜args = [a]⌝ * Assn.vec a cap l
  post := fun (cap, l) args v => ⨆ (a : ℕ), ⌜args = [a] ∧ v = l.length⌝ * Assn.vec a cap l

theorem stackSize_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some stackSize) :
    Meets w p f (stackSizeSpec.withCost fun _ _ => 10) := by
  sep_enter ⟨cap, l⟩
  sep_apply vec_eq_parts a cap l
  sep_run
  rw [vec_eq_parts]
  sep_entail

/-- Fresh cells make an empty stack. -/
theorem list_replicate_le_vec_nil (a cap : ℕ) :
    Assn.list a (List.replicate (cap + 1) 0) ≤ Assn.vec a cap [] * Assn.gc :=
  le_trans (Assn.free_le_vec_nil a cap) (Assn.le_mul_gc _)

/-- A new stack is taken from fresh cells, so it costs no store: the length cell is `0`. -/
wram_def stackNew (h, cap) {
  return h + cap + 1
}

/-- A new empty stack of capacity `cap` from the tank at `h`; the new heap pointer is returned. -/
def stackNewSpec (w : ℕ) : Spec (ℕ × ℕ) where
  pre := fun (cap, r) args => ⨆ (h : ℕ), ⌜args = [h, cap] ∧ h + cap + 1 < 2 ^ w⌝ *
    Assn.tank h (cap + 1 + r)
  post := fun (cap, r) args v => ⨆ (h : ℕ), ⌜args = [h, cap] ∧ v = h + cap + 1⌝ *
    Assn.vec h cap [] * Assn.tank (h + (cap + 1)) r

theorem stackNew_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some stackNew) :
    Meets w p f ((stackNewSpec w).withCost fun _ _ => 10) := by
  sep_enter ⟨cap, r⟩
  sep_apply Assn.tank_take h (cap + 1) r
  sep_apply list_replicate_le_vec_nil h cap
  sep_run

/-! ### The queue layout -/

end WordRAM.Std

namespace WordRAM.Assn

/-- A queue at `a` with a buffer of `cap` cells: the head index `hd` at `a`, the tail index
`hd + l.length` at `a + 1`, and the buffer from `a + 2` on. The buffer holds the elements `l`
from index `hd` on; the cells before them (popped) and after them (free) have any contents. -/
def queue (a cap hd : ℕ) (l : List ℕ) : Assn :=
  ⌜hd + l.length ≤ cap⌝ * (a ↦ hd) * (a + 1 ↦ hd + l.length) * block (a + 2) hd *
    list (a + 2 + hd) l * block (a + 2 + hd + l.length) (cap - hd - l.length)

theorem queue_eq (a cap hd : ℕ) (l : List ℕ) : queue a cap hd l =
    ⌜hd + l.length ≤ cap⌝ * (a ↦ hd) * (a + 1 ↦ hd + l.length) * block (a + 2) hd *
      list (a + 2 + hd) l * block (a + 2 + hd + l.length) (cap - hd - l.length) := rfl

theorem noDebt_queue (a cap hd : ℕ) (l : List ℕ) : NoDebt (queue a cap hd l) :=
  ((((((noDebt_pure _).mul (noDebt_pointsTo _ _)).mul (noDebt_pointsTo _ _)).mul
    (noDebt_block _ _)).mul (noDebt_list _ _)).mul (noDebt_block _ _))

/-- A block that is not empty, with its first cell taken out. -/
theorem block_open {a n : ℕ} (hn : 0 < n) : block a n = ⨆ y, (a ↦ y) * block (a + 1) (n - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by wr_omega⟩
  simpa using block_succ a k

/-- One cell is a block of length one. -/
theorem pointsTo_le_block (a y : ℕ) : (a ↦ y) ≤ block a 1 := by
  simpa using list_le_block (a := a) (l := [y]) rfl

/-- **Enqueue, last step.** The parts after the write of the new element and of the tail. -/
theorem queue_close_tail {a cap hd : ℕ} {l : List ℕ} (h : hd + l.length < cap) (x : ℕ) :
    (a ↦ hd) * (a + 1 ↦ hd + l.length + 1) * block (a + 2) hd * list (a + 2 + hd) l *
      (a + 2 + hd + l.length ↦ x) * block (a + 2 + hd + l.length + 1) (cap - hd - l.length - 1) ≤
    queue a cap hd (l ++ [x]) := by
  rw [queue, list_concat, pure_of_holds (by simp; wr_omega), one_mul]
  simp only [List.length_append, List.length_singleton]
  rw [show a + 2 + hd + (l.length + 1) = a + 2 + hd + l.length + 1 by wr_omega,
    show cap - hd - (l.length + 1) = cap - hd - l.length - 1 by wr_omega,
    show hd + (l.length + 1) = hd + l.length + 1 by wr_omega]
  exact le_of_eq (by ac_rfl)

/-- **Dequeue, last step.** The parts after the write of the head. -/
theorem queue_close_head {a cap hd x : ℕ} {l : List ℕ} (h : hd + (x :: l).length ≤ cap) :
    (a ↦ hd + 1) * (a + 1 ↦ hd + (x :: l).length) * block (a + 2) hd *
      list (a + 2 + hd) (x :: l) * block (a + 2 + hd + (x :: l).length) (cap - hd - (x :: l).length) ≤
    queue a cap (hd + 1) l := by
  simp only [List.length_cons] at h ⊢
  rw [queue, pure_of_holds (by wr_omega), one_mul, list_cons, block_add (a + 2) hd 1]
  rw [show a + 2 + (hd + 1) = a + 2 + hd + 1 by wr_omega,
    show a + 2 + hd + 1 + l.length = a + 2 + hd + (l.length + 1) by wr_omega,
    show cap - (hd + 1) - l.length = cap - hd - (l.length + 1) by wr_omega,
    show hd + 1 + l.length = hd + (l.length + 1) by wr_omega]
  calc (a ↦ hd + 1) * (a + 1 ↦ hd + (l.length + 1)) * block (a + 2) hd *
        ((a + 2 + hd ↦ x) * list (a + 2 + hd + 1) l) *
        block (a + 2 + hd + (l.length + 1)) (cap - hd - (l.length + 1))
      = (a ↦ hd + 1) * (a + 1 ↦ hd + (l.length + 1)) * (block (a + 2) hd * (a + 2 + hd ↦ x)) *
        list (a + 2 + hd + 1) l * block (a + 2 + hd + (l.length + 1)) (cap - hd - (l.length + 1)) := by
        ac_rfl
    _ ≤ _ := by gcongr; exact pointsTo_le_block _ _

/-- Fresh cells make an empty queue. -/
theorem list_replicate_le_queue_nil (a cap : ℕ) :
    list a (List.replicate (cap + 2) 0) ≤ queue a cap 0 [] * gc := by
  refine le_trans ?_ (le_mul_gc _)
  rw [List.replicate_succ, List.replicate_succ, list_cons, list_cons, queue]
  simp only [List.length_nil, add_zero, block_zero, list_nil, mul_one,
    pure_of_holds (Nat.zero_le cap), one_mul, Nat.sub_zero, ← mul_assoc]
  rw [show a + 1 + 1 = a + 2 by wr_omega]
  exact mul_le_mul_of_le le_rfl (list_le_block (by simp))

end WordRAM.Assn

namespace WordRAM.Std

instance Affine.queue {a cap hd : ℕ} {l : List ℕ} : Affine (Assn.queue a cap hd l) :=
  ⟨Assn.noDebt_queue a cap hd l⟩

/-! ### Queue procedures -/

/-- A new queue is taken from fresh cells: both indices are `0`. -/
wram_def queueNew (h, cap) {
  return h + cap + 2
}

/-- A new empty queue with a buffer of `cap` cells from the tank at `h`. -/
def queueNewSpec (w : ℕ) : Spec (ℕ × ℕ) where
  pre := fun (cap, r) args => ⨆ (h : ℕ), ⌜args = [h, cap] ∧ h + cap + 2 < 2 ^ w⌝ *
    Assn.tank h (cap + 2 + r)
  post := fun (cap, r) args v => ⨆ (h : ℕ), ⌜args = [h, cap] ∧ v = h + cap + 2⌝ *
    Assn.queue h cap 0 [] * Assn.tank (h + (cap + 2)) r

theorem queueNew_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some queueNew) :
    Meets w p f ((queueNewSpec w).withCost fun _ _ => 10) := by
  sep_enter ⟨cap, r⟩
  sep_apply Assn.tank_take h (cap + 2) r
  sep_apply Assn.list_replicate_le_queue_nil h cap
  sep_run

wram_def enqueue (a, x) {
  t := mem[a + 1]
  mem[a + 2 + t] := x
  mem[a + 1] := t + 1
  return 0
}

/-- Add `x` at the end of the queue `l` (head index `hd`), when the buffer has room. -/
def enqueueSpec : Spec (ℕ × ℕ × List ℕ) where
  pre := fun (cap, hd, l) args => ⨆ (a : ℕ) (x : ℕ), ⌜args = [a, x] ∧ hd + l.length < cap⌝ *
    Assn.queue a cap hd l
  post := fun (cap, hd, l) args v => ⨆ (a : ℕ) (x : ℕ), ⌜args = [a, x] ∧ v = 0⌝ *
    Assn.queue a cap hd (l ++ [x])

theorem enqueue_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some enqueue) :
    Meets w p f (enqueueSpec.withCost fun _ _ => 24) := by
  sep_enter ⟨cap, hd, l⟩
  sep_apply Assn.queue_eq a cap hd l
  sep_apply Assn.block_open (a := a + 2 + hd + l.length) (n := cap - hd - l.length) (by wr_omega)
  sep_run
  sep_apply Assn.queue_close_tail h x
  sep_entail

wram_def dequeue (a) {
  k := mem[a]
  mem[a] := k + 1
  return mem[a + 2 + k]
}

/-- Take the first element `x` of the queue `x :: l` (head index `hd`). -/
def dequeueSpec : Spec (ℕ × ℕ × ℕ × List ℕ) where
  pre := fun (cap, hd, x, l) args => ⨆ (a : ℕ), ⌜args = [a]⌝ * Assn.queue a cap hd (x :: l)
  post := fun (cap, hd, x, l) args v => ⨆ (a : ℕ), ⌜args = [a] ∧ v = x⌝ *
    Assn.queue a cap (hd + 1) l

theorem dequeue_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some dequeue) :
    Meets w p f (dequeueSpec.withCost fun _ _ => 17) := by
  sep_enter ⟨cap, hd, x, l⟩
  sep_apply Assn.queue_eq a cap hd (x :: l)
  sep_run
  sep_apply Assn.queue_close_head h
  sep_entail

wram_def queueSize (a) {
  return mem[a + 1] - mem[a]
}

/-- The number of elements of the queue `l` at `a`. -/
def queueSizeSpec : Spec (ℕ × ℕ × List ℕ) where
  pre := fun (cap, hd, l) args => ⨆ (a : ℕ), ⌜args = [a]⌝ * Assn.queue a cap hd l
  post := fun (cap, hd, l) args v => ⨆ (a : ℕ), ⌜args = [a] ∧ v = l.length⌝ *
    Assn.queue a cap hd l

theorem queueSize_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some queueSize) :
    Meets w p f (queueSizeSpec.withCost fun _ _ => 8) := by
  sep_enter ⟨cap, hd, l⟩
  sep_apply Assn.queue_eq a cap hd l
  sep_run
  rw [Assn.queue_eq]
  sep_entail

/-! ### Costs up to a constant

Every operation costs a constant. -/

variable {w : ℕ} {p : Program} {f : ℕ}

theorem stackNew_meetsO (hp : p.procs[f]? = some stackNew) :
    MeetsO w p f (stackNewSpec w) fun _ _ => 1 :=
  MeetsO.of_meets (stackNew_meets hp) ⟨10, fun _ => by simp⟩

theorem stackPush_meetsO (hp : p.procs[f]? = some stackPush) :
    MeetsO w p f stackPushSpec fun _ _ => 1 :=
  MeetsO.of_meets (stackPush_meets hp) ⟨20, fun _ => by simp⟩

theorem stackPop_meetsO (hp : p.procs[f]? = some stackPop) :
    MeetsO w p f stackPopSpec fun _ _ => 1 :=
  MeetsO.of_meets (stackPop_meets hp) ⟨17, fun _ => by simp⟩

theorem stackSize_meetsO (hp : p.procs[f]? = some stackSize) :
    MeetsO w p f stackSizeSpec fun _ _ => 1 :=
  MeetsO.of_meets (stackSize_meets hp) ⟨10, fun _ => by simp⟩

theorem queueNew_meetsO (hp : p.procs[f]? = some queueNew) :
    MeetsO w p f (queueNewSpec w) fun _ _ => 1 :=
  MeetsO.of_meets (queueNew_meets hp) ⟨10, fun _ => by simp⟩

theorem enqueue_meetsO (hp : p.procs[f]? = some enqueue) :
    MeetsO w p f enqueueSpec fun _ _ => 1 :=
  MeetsO.of_meets (enqueue_meets hp) ⟨24, fun _ => by simp⟩

theorem dequeue_meetsO (hp : p.procs[f]? = some dequeue) :
    MeetsO w p f dequeueSpec fun _ _ => 1 :=
  MeetsO.of_meets (dequeue_meets hp) ⟨17, fun _ => by simp⟩

theorem queueSize_meetsO (hp : p.procs[f]? = some queueSize) :
    MeetsO w p f queueSizeSpec fun _ _ => 1 :=
  MeetsO.of_meets (queueSize_meets hp) ⟨8, fun _ => by simp⟩

/-! ### The module -/

/-- The stack and queue procedures, by name. None calls another procedure. -/
def stackMod : Module String := ⟨[("stackNew", fun _ => stackNew), ("stackPush", fun _ => stackPush),
  ("stackPop", fun _ => stackPop), ("stackSize", fun _ => stackSize),
  ("queueNew", fun _ => queueNew), ("enqueue", fun _ => enqueue), ("dequeue", fun _ => dequeue),
  ("queueSize", fun _ => queueSize)]⟩

/-- Every procedure of `stackMod` meets its specification, in every program that places the
module. -/
theorem stackMod_meets {idx : String → ℕ} (hp : stackMod.Placed p idx) :
    MeetsO w p (idx "stackNew") (stackNewSpec w) (fun _ _ => 1) ∧
    MeetsO w p (idx "stackPush") stackPushSpec (fun _ _ => 1) ∧
    MeetsO w p (idx "stackPop") stackPopSpec (fun _ _ => 1) ∧
    MeetsO w p (idx "stackSize") stackSizeSpec (fun _ _ => 1) ∧
    MeetsO w p (idx "queueNew") (queueNewSpec w) (fun _ _ => 1) ∧
    MeetsO w p (idx "enqueue") enqueueSpec (fun _ _ => 1) ∧
    MeetsO w p (idx "dequeue") dequeueSpec (fun _ _ => 1) ∧
    MeetsO w p (idx "queueSize") queueSizeSpec (fun _ _ => 1) :=
  ⟨stackNew_meetsO (hp.get (n := "stackNew") (b := fun _ => stackNew) (by simp [stackMod])), stackPush_meetsO (hp.get (n := "stackPush") (b := fun _ => stackPush) (by simp [stackMod])),
    stackPop_meetsO (hp.get (n := "stackPop") (b := fun _ => stackPop) (by simp [stackMod])), stackSize_meetsO (hp.get (n := "stackSize") (b := fun _ => stackSize) (by simp [stackMod])),
    queueNew_meetsO (hp.get (n := "queueNew") (b := fun _ => queueNew) (by simp [stackMod])), enqueue_meetsO (hp.get (n := "enqueue") (b := fun _ => enqueue) (by simp [stackMod])),
    dequeue_meetsO (hp.get (n := "dequeue") (b := fun _ => dequeue) (by simp [stackMod])), queueSize_meetsO (hp.get (n := "queueSize") (b := fun _ => queueSize) (by simp [stackMod]))⟩

end WordRAM.Std
