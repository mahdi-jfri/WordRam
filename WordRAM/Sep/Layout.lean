module

public import WordRAM.Sep.Rules
public import WordRAM.Memory
public import WordRAM.Logic

/-!
# Layouts: lists, free cells, and the tank

Most data in memory is a list stored at consecutive addresses. This file gives the assertion
for it and the two assertions built on it that a procedure uses to allocate memory.

* `Assn.list a l`: the list `l` at `a, a + 1, …`. It splits at an index (`list_append`), one
  element can be read and written (`list_eq_mid`, `list_set_eq_mid`, `list_le_pointsTo`), its
  word facts are `WordFact.list`, and it gives the first layer's `ListAt` (`listAt_of_list`).
  Cells that hold a list in memory can be owned (`exists_list_of_listAt`).
* `Assn.free h r`: `r` owned cells at `h`, all zero. Allocation is not a statement of the
  machine: it is the equation `free_add`. A procedure that allocates takes the heap pointer `h`
  as an argument and `free h r` in its pre, and gives back the new pointer and the rest.
* `Assn.tank h n`: `n` free cells together with one credit for each. Taking cells drops credits
  (`tank_take`), and paying steps drops cells (`tank_pay`), so a procedure whose pre holds
  `tank h T` needs no space bound: its space is at most its time.
* `Tri.forUp`, `Tri.forRange`: derived rules for the counter loops of `WordRAM/Logic.lean`. The
  steps of the loop itself (tests, increments) are paid by explicit credits `forUpCost`; the
  invariant pays only for the body. In `Tri.forUp_words` and `Tri.forRange_words` the value of
  the bound may rest on word facts (`EvalsToW`).
-/

@[expose] public section

open WordRAM.Sep

namespace WordRAM

namespace Assn

/-- The list `l` at the addresses `a, a + 1, …, a + l.length - 1`. -/
def list (a : ℕ) : List ℕ → Assn
  | [] => 1
  | x :: xs => (a ↦ x) * list (a + 1) xs

/-- `r` owned cells at `h, …, h + r - 1`, all zero. -/
def free (h r : ℕ) : Assn := list h (List.replicate r 0)

/-- `n` free cells at `h` and `n` credits. -/
def tank (h n : ℕ) : Assn := free h n * $ (n : ℤ)

/-! ### Lists -/

@[simp] theorem list_nil (a : ℕ) : list a [] = 1 := rfl

@[simp] theorem list_cons (a x : ℕ) (xs : List ℕ) :
    list a (x :: xs) = (a ↦ x) * list (a + 1) xs := rfl

@[simp] theorem list_singleton (a x : ℕ) : list a [x] = (a ↦ x) := by simp

/-- Split a list at an index. -/
theorem list_append (a : ℕ) (l₁ l₂ : List ℕ) :
    list a (l₁ ++ l₂) = list a l₁ * list (a + l₁.length) l₂ := by
  induction l₁ generalizing a with
  | nil => simp
  | cons x xs ih =>
    rw [List.cons_append, list_cons, list_cons, ih, mul_assoc, List.length_cons,
      show a + 1 + xs.length = a + (xs.length + 1) by omega]

/-- Add one element at the end. -/
theorem list_concat (a : ℕ) (l : List ℕ) (x : ℕ) :
    list a (l ++ [x]) = list a l * (a + l.length ↦ x) := by
  rw [list_append, list_singleton]

/-- The element at index `i` and the rest of the list. -/
theorem list_eq_mid {a i : ℕ} {l : List ℕ} (hi : i < l.length) :
    list a l = (a + i ↦ l[i]) * (list a (l.take i) * list (a + i + 1) (l.drop (i + 1))) := by
  have e : l = l.take i ++ l[i] :: l.drop (i + 1) := by
    rw [List.getElem_cons_drop, List.take_append_drop]
  conv_lhs => rw [e]
  rw [list_append, list_cons, List.length_take, Nat.min_eq_left hi.le, mul_left_comm]

/-- The list with the element at index `i` replaced, and the same rest. -/
theorem list_set_eq_mid {a i : ℕ} {l : List ℕ} (hi : i < l.length) (v : ℕ) :
    list a (l.set i v) = (a + i ↦ v) * (list a (l.take i) * list (a + i + 1) (l.drop (i + 1))) := by
  rw [list_eq_mid (l := l.set i v) (by simpa using hi), List.getElem_set_self,
    List.take_set_of_le le_rfl, List.drop_set_of_lt (Nat.lt_succ_self i)]

/-- A list owns the cell at each of its indices. -/
theorem list_le_pointsTo {a i : ℕ} {l : List ℕ} (hi : i < l.length) :
    list a l ≤ (a + i ↦ l[i]) * ⊤ := by
  rw [list_eq_mid hi]; exact mul_le_mul_of_le le_rfl le_top

theorem noDebt_list (a : ℕ) (l : List ℕ) : NoDebt (list a l) := by
  induction l generalizing a with
  | nil => exact noDebt_one
  | cons x xs ih => exact (noDebt_pointsTo a x).mul (ih (a + 1))

/-- A list holds no credits. -/
theorem list_credits {a : ℕ} {l : List ℕ} {h : Heap} {c : ℤ} (hl : list a l h c) : c = 0 := by
  induction l generalizing a h c with
  | nil => exact hl.2
  | cons x xs ih =>
    obtain ⟨h₁, h₂, c₁, c₂, -, -, rfl, ⟨-, rfl⟩, h₂'⟩ := hl
    rw [ih h₂']; rfl

/-- A list owns only the addresses `a, …, a + l.length - 1`. -/
theorem list_dom {a : ℕ} {l : List ℕ} {h : Heap} {c : ℤ} (hl : list a l h c) {b : ℕ}
    (hb : h b ≠ none) : a ≤ b ∧ b < a + l.length := by
  induction l generalizing a h c with
  | nil => obtain ⟨rfl, -⟩ := hl; simp at hb
  | cons x xs ih =>
    obtain ⟨h₁, h₂, c₁, c₂, -, rfl, -, ⟨rfl, -⟩, h₂'⟩ := hl
    by_cases hba : b = a
    · subst hba; simp
    · rw [Heap.union_apply_of_none (Heap.single_apply_of_ne hba)] at hb
      have := ih h₂' hb
      simp only [List.length_cons]; omega

/-- The cells of a list give the first layer's `ListAt`. -/
theorem listAt_of_list {a : ℕ} {l : List ℕ} {h : Heap} {c : ℤ} {mem : ℕ → ℕ}
    (hl : list a l h c) (hin : h.In mem) : ListAt mem a l := by
  induction l generalizing a h c with
  | nil => exact listAt_nil mem a
  | cons x xs ih =>
    obtain ⟨h₁, h₂, c₁, c₂, hd, rfl, -, ⟨rfl, -⟩, h₂'⟩ := hl
    obtain ⟨hin₁, hin₂⟩ := (Heap.in_union hd).mp hin
    exact listAt_cons.mpr ⟨Heap.in_single.mp hin₁, ih h₂' hin₂⟩

/-- Cells that hold a list in memory, at word addresses, can be owned. -/
theorem exists_list_of_listAt {w a : ℕ} {l : List ℕ} {mem : ℕ → ℕ} (hl : ListAt mem a l)
    (hlen : a + l.length ≤ 2 ^ w) : ∃ h, list a l h 0 ∧ h.In mem ∧ h.AddrOk w := by
  induction l generalizing a with
  | nil => exact ⟨Heap.empty, ⟨rfl, rfl⟩, Heap.in_empty mem, Heap.addrOk_empty w⟩
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := listAt_cons.mp hl
    simp only [List.length_cons] at hlen
    obtain ⟨h₂, hl₂, hin₂, hok₂⟩ := ih hxs (by omega)
    have hd : (Heap.single a x).Disjoint h₂ := by
      refine Heap.disjoint_single_left.mpr ?_
      by_contra hne
      have := list_dom hl₂ hne
      omega
    refine ⟨(Heap.single a x).union h₂, ⟨_, _, 0, 0, hd, rfl, rfl, ⟨rfl, rfl⟩, hl₂⟩,
      (Heap.in_union hd).mpr ⟨Heap.in_single.mpr hx, hin₂⟩,
      Heap.addrOk_union.mpr ⟨Heap.addrOk_single.mpr (by omega), hok₂⟩⟩

/-! ### Free cells -/

@[simp] theorem free_zero (h : ℕ) : free h 0 = 1 := rfl

theorem free_succ (h r : ℕ) : free h (r + 1) = (h ↦ 0) * free (h + 1) r := rfl

/-- **Allocation**: take `n` of the free cells. -/
theorem free_add (h n r : ℕ) : free h (n + r) = list h (List.replicate n 0) * free (h + n) r := by
  rw [free, List.replicate_add, list_append, List.length_replicate]; rfl

theorem free_add' (h n r : ℕ) : free h (n + r) = free h n * free (h + n) r := free_add h n r

theorem noDebt_free (h r : ℕ) : NoDebt (free h r) := noDebt_list h _

/-! ### The tank -/

theorem noDebt_tank (h n : ℕ) : NoDebt (tank h n) :=
  (noDebt_free h n).mul (noDebt_credits (Int.natCast_nonneg n))

/-- Taking `n` cells from the tank drops `n` credits. -/
theorem tank_take (h n m : ℕ) :
    tank h (n + m) ≤ list h (List.replicate n 0) * tank (h + n) m * gc := by
  rw [tank, free_add, tank, Nat.cast_add, credits_add]
  calc list h (List.replicate n 0) * free (h + n) m * ($ (n : ℤ) * $ (m : ℤ))
      = list h (List.replicate n 0) * (free (h + n) m * $ (m : ℤ)) * $ (n : ℤ) := by
        simp only [mul_assoc, mul_comm]
    _ ≤ _ := mul_le_mul_of_le le_rfl (credits_le_gc (Int.natCast_nonneg n))

/-- Paying `k` steps from the tank drops `k` cells (the last ones). -/
theorem tank_pay (h k m : ℕ) : tank h (k + m) ≤ $ (k : ℤ) * tank h m * gc := by
  rw [tank, Nat.add_comm k m, free_add', tank, Nat.cast_add, credits_add]
  calc free h m * free (h + m) k * ($ (m : ℤ) * $ (k : ℤ))
      = $ (k : ℤ) * (free h m * $ (m : ℤ)) * free (h + m) k := by
        simp only [mul_assoc, mul_comm]
    _ ≤ _ := mul_le_mul_of_le le_rfl (noDebt_free _ _)

end Assn

/-! ### Word facts of a list -/

theorem WordFact.mul {w : ℕ} {P Q : Assn} {φ ψ : Prop} (hP : WordFact w P φ)
    (hQ : WordFact w Q ψ) : WordFact w (P * Q) (φ ∧ ψ) :=
  (hP.mul_right Q).and (hQ.mul_left P)

/-- A list at word addresses: if it is not empty, it ends at most at `2 ^ w`; and each of its
elements is a word. -/
theorem WordFact.list {w : ℕ} (a : ℕ) (l : List ℕ) :
    WordFact w (Assn.list a l) ((l ≠ [] → a + l.length ≤ 2 ^ w) ∧ ∀ x ∈ l, x < 2 ^ w) := by
  induction l generalizing a with
  | nil => exact WordFact.of_true ⟨fun h => absurd rfl h, fun _ h => by simp at h⟩
  | cons x xs ih =>
    refine ((WordFact.pointsTo a x).mul (ih (a + 1))).mono ?_
    rintro ⟨⟨ha, hx⟩, hxs, hall⟩
    refine ⟨fun _ => ?_, fun y hy => ?_⟩
    · rcases xs with _ | ⟨z, zs⟩
      · simp; omega
      · have := hxs (by simp); simp at this ⊢; omega
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact hx
      · exact hall y hy

/-! ### Counter loops -/

/-- The steps of `forUp r hi body` other than those of the body, when the counter goes from `i`
to `n`: `hi.size + 8` for each turn (the test, the sequence and the increment), and
`hi.size + 3` for the last test. -/
def forUpCost (hi : Expr) (i n : ℕ) : ℕ := (n - i) * (hi.size + 8) + (hi.size + 3)

theorem forUpCost_succ {hi : Expr} {i n : ℕ} (h : i < n) :
    forUpCost hi i n = forUpCost hi (i + 1) n + (hi.size + 8) := by
  unfold forUpCost
  rw [show n - i = (n - (i + 1)) + 1 by omega]
  ring

@[simp] theorem forUpCost_self (hi : Expr) (n : ℕ) : forUpCost hi n n = hi.size + 3 := by
  simp [forUpCost]

namespace Tri

variable {w : ℕ} {p : Program}

/-- **Counter loop** `while r < hi { body; r := r + 1 }`, with the counter going from `i₀` to
`n`, the value of `hi`. The invariant `J i` holds at counter `i`; the body keeps the counter and
gives `J (i + 1)` at the registers after the increment, or returns with `R`. The steps of the
loop itself are paid by `forUpCost hi i₀ n` credits. The bound is evaluated in the states of
the triple (`EvalsToW`). -/
theorem forUp_words {r : ℕ} {hi : Expr} {body : Stmt} {i₀ n : ℕ} (J : ℕ → Regs → Assn)
    {R : ℕ → Regs → Assn} (hw : 1 < 2 ^ w) (hn : n < 2 ^ w)
    (hhi : ∀ i ρ, i₀ ≤ i → i ≤ n → ρ r = i → EvalsToW w ρ (J i ρ) hi n)
    (hbody : ∀ i, i₀ ≤ i → i < n →
      Tri w p (fun ρ => ⌜ρ r = i⌝ * J i ρ) body
        (outcomePost (fun ρ => ⌜ρ r = i⌝ * J (i + 1) (Function.update ρ r (i + 1))) R)) :
    Tri w p (fun ρ => ⌜ρ r = i₀ ∧ i₀ ≤ n⌝ * $ (forUpCost hi i₀ n : ℤ) * J i₀ ρ)
      (forUp r hi body) (outcomePost (fun ρ => ⌜ρ r = n⌝ * J n ρ) R) := by
  let I : ℕ → Regs → Assn := fun i ρ =>
    ⌜i₀ ≤ i ∧ i ≤ n ∧ ρ r = i⌝ * $ (forUpCost hi i n : ℤ) * J i ρ
  have hsize : (Expr.bin .lt (.reg r) hi).size + 1 = hi.size + 3 := by
    simp only [Expr.size]; omega
  refine (Tri.loop_words (fun i => n - i) I fun i ρ => ?_).mono_pre fun ρ => ?_
  rotate_left
  · intro h c hx
    simp only [Assn.pure_credits_apply] at hx
    exact (Assn.iSup_apply _ _ _).mpr
      ⟨i₀, Assn.pure_credits_apply.mpr ⟨⟨le_rfl, hx.1.2, hx.1.1⟩, hx.2⟩⟩
  by_cases hf : i₀ ≤ i ∧ i ≤ n ∧ ρ r = i
  swap
  · -- The invariant does not hold: every condition is empty.
    refine ⟨0, fun st h c _ _ hx _ _ => ?_, fun _ h c hx => ?_, fun h => absurd rfl h⟩
    · obtain ⟨h₁, -, c₁, -, -, -, -, hI, -⟩ := hx
      exact absurd (Assn.pure_credits_apply.mp hI).1 hf
    · simp only [I, Assn.credits_mul_apply, Assn.pure_credits_apply] at hx
      exact absurd hx.1 hf
  obtain ⟨h₁, h₂, h₃⟩ := hf
  have hJ : I i ρ ≤ J i ρ * ⊤ := Assn.pure_credits_le_mul_top _ _ _
  have htest : EvalsToW w ρ (I i ρ) (.bin .lt (.reg r) hi) (if i < n then 1 else 0) := by
    have := (EvalsTo.reg (w := w) (ρ := ρ) (H := I i ρ) r).words.lt ((hhi i ρ h₁ h₂ h₃).of_le hJ) hw
    rwa [h₃] at this
  refine ⟨if i < n then 1 else 0, htest, fun hv => ?_, fun hv => ?_⟩
  · -- The last test: the counter is `n`.
    have hin : i = n := by split_ifs at hv with h; omega
    subst hin
    intro h c hx
    simp only [I, Assn.credits_mul_apply, Assn.pure_credits_apply] at hx
    refine Assn.le_mul_gc _ _ _ (Assn.pure_mul_apply.mpr ⟨hx.1.2.2, ?_⟩)
    convert hx.2 using 1
    rw [forUpCost_self]; simp only [Expr.size]; push_cast; ring
  · -- One turn: the body, then the increment.
    have hlt : i < n := by split_ifs at hv with h <;> omega
    have hK := forUpCost_succ (hi := hi) hlt
    set K : ℕ := forUpCost hi (i + 1) n + 4 with hKdef
    have hpre : ∀ ρ', (⌜ρ' = ρ⌝ * $ (-((Expr.bin .lt (.reg r) hi).size + 1 : ℤ)) * I i ρ) ≤
        $ 1 * (⌜ρ' r = i⌝ * J i ρ' * $ (K : ℤ)) := by
      intro ρ' h c hx
      simp only [I, Assn.pure_credits_apply] at hx
      obtain ⟨rfl, -, hJi⟩ := hx
      rw [Assn.credits_mul_apply, Assn.mul_credits_apply, Assn.pure_mul_apply]
      refine ⟨h₃, ?_⟩
      convert hJi using 1
      rw [hK, hKdef]; simp only [Expr.size]; push_cast; ring
    refine (Tri.seq ((hbody i h₁ hlt).frame ($ (K : ℤ))) ?_ fun u ρ' => ?_).mono_pre hpre
    · -- The increment.
      refine Tri.of_regs fun ρ₀ _ => ?_
      have hpre₂ : ∀ ρ', ⌜ρ' = ρ₀⌝ * (outcomePost (fun ρ => ⌜ρ r = i⌝ *
          J (i + 1) (Function.update ρ r (i + 1))) R .normal ρ' * $ (K : ℤ)) ≤
          ⌜ρ₀ r = i⌝ * (⌜ρ' = ρ₀⌝ * $ (K : ℤ) * J (i + 1) (Function.update ρ₀ r (i + 1))) := by
        intro ρ' h c hx
        rw [outcomePost_normal, Assn.pure_mul_apply, Assn.mul_credits_apply,
          Assn.pure_mul_apply] at hx
        obtain ⟨rfl, hr, hJ'⟩ := hx
        exact Assn.pure_mul_apply.mpr ⟨hr, Assn.pure_credits_apply.mpr ⟨rfl, hJ'⟩⟩
      refine Tri.mono_pre (Tri.pure_pre fun hr => ?_) hpre₂
      have hinc : EvalsTo w ρ₀ (J (i + 1) (Function.update ρ₀ r (i + 1)))
          (.bin .add (.reg r) (.const 1)) (i + 1) :=
        ((EvalsTo.reg r).add (EvalsTo.const hw) (by omega)).congr_val (by rw [hr])
      refine (Tri.assign hinc).mono_post fun o ρ' h c hx => ?_
      simp only [Assn.pure_credits_apply] at hx
      obtain ⟨⟨rfl, rfl⟩, hJ'⟩ := hx
      refine (Assn.iSup_apply _ _ _).mpr ⟨i + 1, Assn.pure_mul_apply.mpr ⟨by omega, ?_⟩⟩
      refine Assn.pure_credits_apply.mpr ⟨⟨by omega, by omega, by simp⟩, ?_⟩
      convert hJ' using 1
      rw [hKdef]; simp only [Expr.size]; push_cast; ring
    · -- A return from the body.
      simp only [outcomePost_returned]
      exact Assn.mul_le_mul_gc (Assn.noDebt_credits (by positivity))

/-- `Tri.forUp_words` with a bound that has its value in every state. -/
theorem forUp {r : ℕ} {hi : Expr} {body : Stmt} {i₀ n : ℕ} (J : ℕ → Regs → Assn)
    {R : ℕ → Regs → Assn} (hw : 1 < 2 ^ w) (hn : n < 2 ^ w)
    (hhi : ∀ i ρ, i₀ ≤ i → i ≤ n → ρ r = i → EvalsTo w ρ (J i ρ) hi n)
    (hbody : ∀ i, i₀ ≤ i → i < n →
      Tri w p (fun ρ => ⌜ρ r = i⌝ * J i ρ) body
        (outcomePost (fun ρ => ⌜ρ r = i⌝ * J (i + 1) (Function.update ρ r (i + 1))) R)) :
    Tri w p (fun ρ => ⌜ρ r = i₀ ∧ i₀ ≤ n⌝ * $ (forUpCost hi i₀ n : ℤ) * J i₀ ρ)
      (forUp r hi body) (outcomePost (fun ρ => ⌜ρ r = n⌝ * J n ρ) R) :=
  forUp_words J hw hn (fun i ρ h₁ h₂ h₃ => (hhi i ρ h₁ h₂ h₃).words) hbody

/-- **Counter loop** `r := lo; while r < hi { body; r := r + 1 }`, from registers `ρ` and owned
cells `H` that give the invariant `J i₀` once the counter is set. Besides `forUpCost`, it pays
`lo.size + 2` for the first assignment and the sequence. The bound is evaluated in the states of
the triple (`EvalsToW`). -/
theorem forRange_words {r : ℕ} {lo hi : Expr} {body : Stmt} {ρ : Regs} {H : Assn} {i₀ n : ℕ}
    (J : ℕ → Regs → Assn) {R : ℕ → Regs → Assn} (hw : 1 < 2 ^ w) (hn : n < 2 ^ w)
    (hi₀ : i₀ ≤ n) (hlo : EvalsTo w ρ H lo i₀) (hstart : H ≤ J i₀ (Function.update ρ r i₀))
    (hhi : ∀ i ρ, i₀ ≤ i → i ≤ n → ρ r = i → EvalsToW w ρ (J i ρ) hi n)
    (hbody : ∀ i, i₀ ≤ i → i < n →
      Tri w p (fun ρ => ⌜ρ r = i⌝ * J i ρ) body
        (outcomePost (fun ρ => ⌜ρ r = i⌝ * J (i + 1) (Function.update ρ r (i + 1))) R)) :
    Tri w p (fun ρ' => ⌜ρ' = ρ⌝ * $ ((forUpCost hi i₀ n + lo.size + 2 : ℕ) : ℤ) * H)
      (forRange r lo hi body) (outcomePost (fun ρ => ⌜ρ r = n⌝ * J n ρ) R) := by
  have hpre : ∀ ρ', ⌜ρ' = ρ⌝ * $ ((forUpCost hi i₀ n + lo.size + 2 : ℕ) : ℤ) * H ≤
      $ 1 * (⌜ρ' = ρ⌝ * $ ((forUpCost hi i₀ n + lo.size + 1 : ℕ) : ℤ) * H) := by
    intro ρ' h c hx
    rw [Assn.credits_mul_apply, Assn.pure_credits_apply]
    rw [Assn.pure_credits_apply] at hx
    exact ⟨hx.1, by convert hx.2 using 1; push_cast; ring⟩
  refine (Tri.seq (Tri.assign hlo) ?_ fun v ρ' => ?_).mono_pre hpre
  · refine (forUp_words J hw hn hhi hbody).mono_pre fun ρ' h c hx => ?_
    rw [Assn.pure_credits_apply] at hx ⊢
    obtain ⟨⟨-, rfl⟩, hH⟩ := hx
    refine ⟨⟨by simp, hi₀⟩, hstart _ _ ?_⟩
    convert hH using 1; push_cast; ring
  · intro h c hx
    rw [Assn.pure_credits_apply] at hx
    exact absurd hx.1.1 (by simp)

/-- `Tri.forRange_words` with a bound that has its value in every state. -/
theorem forRange {r : ℕ} {lo hi : Expr} {body : Stmt} {ρ : Regs} {H : Assn} {i₀ n : ℕ}
    (J : ℕ → Regs → Assn) {R : ℕ → Regs → Assn} (hw : 1 < 2 ^ w) (hn : n < 2 ^ w)
    (hi₀ : i₀ ≤ n) (hlo : EvalsTo w ρ H lo i₀) (hstart : H ≤ J i₀ (Function.update ρ r i₀))
    (hhi : ∀ i ρ, i₀ ≤ i → i ≤ n → ρ r = i → EvalsTo w ρ (J i ρ) hi n)
    (hbody : ∀ i, i₀ ≤ i → i < n →
      Tri w p (fun ρ => ⌜ρ r = i⌝ * J i ρ) body
        (outcomePost (fun ρ => ⌜ρ r = i⌝ * J (i + 1) (Function.update ρ r (i + 1))) R)) :
    Tri w p (fun ρ' => ⌜ρ' = ρ⌝ * $ ((forUpCost hi i₀ n + lo.size + 2 : ℕ) : ℤ) * H)
      (forRange r lo hi body) (outcomePost (fun ρ => ⌜ρ r = n⌝ * J n ρ) R) :=
  forRange_words J hw hn hi₀ hlo hstart (fun i ρ h₁ h₂ h₃ => (hhi i ρ h₁ h₂ h₃).words) hbody

end Tri

end WordRAM
