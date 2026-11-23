module

public import WordRAM.Sep.Layout
public import WordRAM.Sep.Spec
public import WordRAM.CopyWords

/-!
# Two examples of the logic

Two small procedures, each with a `Spec` and a proof of `Meets` that uses only the rules of the
logic. They test that the rules fit together.

* `fillZero [a, len]` writes `len` zeros from `a` on, and returns `a + len`. Its specification
  names the address and the old contents.
* `copyWords [src, dst, len]` copies the list at `src` to `dst`. Its specification owns both
  lists, so they do not overlap, and no separate hypothesis says so.

`copyWords` is the procedure of `WordRAM/CopyWords.lean`. The new definitions are in the namespace
`WordRAM.Sep.Examples`.
-/

@[expose] public section

open WordRAM.Sep

namespace WordRAM.Sep.Examples

open WordRAM

/-! ### `fillZero` -/

/-- Fill `len` (`reg 1`) cells from `a` (`reg 0`) with zeros, then return `a + len`. -/
def fillZero : Stmt :=
  forRange 2 (.const 0) (.reg 1) (.store (.bin .add (.reg 0) (.reg 2)) (.const 0)) ;;
  .ret (.bin .add (.reg 0) (.reg 1))

/-- The specification of `fillZero`. It names the address `a` and the old contents `l`. -/
def fillZeroSpec (w : ℕ) : Spec (ℕ × List ℕ) where
  pre x args := ⌜args = [x.1, x.2.length] ∧ 1 < 2 ^ w ∧ x.1 + x.2.length < 2 ^ w⌝ *
    $ ((14 * x.2.length + 12 : ℕ) : ℤ) * Assn.list x.1 x.2
  post x _ v := ⌜v = x.1 + x.2.length⌝ * Assn.list x.1 (List.replicate x.2.length 0)

/-- The invariant of the loop of `fillZero` at counter `i`: the first `i` cells are zero, the
others are as before, and there are credits for the remaining turns of the body. -/
def fillZeroInv (a : ℕ) (l : List ℕ) (i : ℕ) (ρ : Regs) : Assn :=
  ⌜ρ 0 = a ∧ ρ 1 = l.length⌝ * $ ((5 * (l.length - i) : ℕ) : ℤ) *
    (Assn.list a (List.replicate i 0) * Assn.list (a + i) (l.drop i))

theorem fillZero_meets {w : ℕ} {p : Program} {b : ℕ} (hp : p.procs[b]? = some fillZero) :
    Meets w p b (fillZeroSpec w) := by
  refine ⟨fillZero, hp, fun ⟨a, l⟩ args => ?_⟩
  set len := l.length with hlen
  -- Bring the pre to the form with fixed registers.
  refine Tri.mono_pre (P := fun ρ => ⌜args = [a, len] ∧ 1 < 2 ^ w ∧ a + len < 2 ^ w⌝ *
      (⌜ρ = argRegs args⌝ * $ ((14 * len + 12 : ℕ) : ℤ) * Assn.list a l)) ?_ fun ρ h c hx => by
    simp only [fillZeroSpec, Assn.pure_mul_apply, Assn.pure_credits_apply] at hx ⊢
    tauto
  refine Tri.pure_pre fun ⟨hargs, hw, hfit⟩ => ?_
  subst hargs
  have hρ0 : argRegs [a, len] 0 = a := rfl
  have hρ1 : argRegs [a, len] 1 = len := rfl
  have hn : len < 2 ^ w := by omega
  -- The loop.
  have hloop := Tri.forRange (w := w) (p := p) (r := 2) (lo := .const 0) (hi := .reg 1)
    (body := .store (.bin .add (.reg 0) (.reg 2)) (.const 0)) (ρ := argRegs [a, len])
    (H := $ ((5 * len : ℕ) : ℤ) * Assn.list a l) (i₀ := 0) (n := len) (fillZeroInv a l)
    (R := fun _ _ => ⊥) hw hn (Nat.zero_le _) (EvalsTo.const (Nat.two_pow_pos w))
    (fun h c hx => by
      rw [Assn.credits_mul_apply] at hx
      rw [fillZeroInv, Assn.pure_credits_apply]
      exact ⟨⟨rfl, rfl⟩, by simpa using hx⟩)
    (fun i ρ _ _ _ => EvalsTo.pure_credits fun hφ => (EvalsTo.reg 1).congr_val hφ.2)
    (fun i _ hi => by
      refine Tri.of_regs fun ρ₀ _ => ?_
      have hdrop := List.drop_eq_getElem_cons (show i < l.length from hi)
      refine Tri.mono_pre (P := fun ρ => ⌜ρ₀ 2 = i ∧ ρ₀ 0 = a ∧ ρ₀ 1 = len⌝ *
          (⌜ρ = ρ₀⌝ * $ ((5 * (len - i) : ℕ) : ℤ) * ((a + i ↦ l[i]) *
            (Assn.list a (List.replicate i 0) * Assn.list (a + i + 1) (l.drop (i + 1))))))
        ?_ fun ρ h c hx => ?_
      · refine Tri.pure_pre fun ⟨h2, h0, h1⟩ => ?_
        have haddr : EvalsTo w ρ₀ ((a + i ↦ l[i]) * (Assn.list a (List.replicate i 0) *
            Assn.list (a + i + 1) (l.drop (i + 1)))) (.bin .add (.reg 0) (.reg 2)) (a + i) :=
          ((EvalsTo.reg 0).add (EvalsTo.reg 2) (by rw [h0, h2]; omega)).congr_val
            (by rw [h0, h2])
        refine (Tri.store haddr (EvalsTo.const (Nat.two_pow_pos w))).mono_post
          fun o ρ' h c hx => ?_
        rw [Assn.pure_credits_apply] at hx
        obtain ⟨⟨rfl, rfl⟩, hL⟩ := hx
        rw [outcomePost_normal, Assn.pure_mul_apply, fillZeroInv, Assn.pure_credits_apply]
        refine ⟨h2, ⟨by simp [h0], by simpa [hlen] using h1⟩, Assn.apply_congr ?_ ?_ hL⟩
        · rw [List.replicate_succ', Assn.list_concat, List.length_replicate,
            show a + (i + 1) = a + i + 1 by omega]
          simp only [mul_assoc, mul_comm, mul_left_comm]
        · simp only [Expr.size]; omega
      · simp only [fillZeroInv, Assn.pure_mul_apply, Assn.pure_credits_apply] at hx
        obtain ⟨rfl, h2, ⟨h0, h1⟩, hL⟩ := hx
        rw [Assn.pure_mul_apply, Assn.pure_credits_apply]
        refine ⟨⟨h2, h0, h1⟩, rfl, Assn.apply_congr ?_ rfl hL⟩
        rw [hdrop, Assn.list_cons]
        simp only [mul_assoc, mul_comm])
  -- The loop, then the return.
  refine (Tri.seq (hloop.frame ($ 4)) ?_ fun v ρ => ?_).mono_pre fun ρ h c hx => ?_
  · refine Tri.of_regs fun ρ₀ _ => ?_
    refine Tri.mono_pre (P := fun ρ => ⌜ρ₀ 0 = a ∧ ρ₀ 1 = len⌝ *
        (⌜ρ = ρ₀⌝ * $ 4 * Assn.list a (List.replicate len 0))) ?_ fun ρ h c hx => ?_
    · refine Tri.pure_pre fun ⟨h0, h1⟩ => ?_
      have hsum : EvalsTo w ρ₀ (Assn.list a (List.replicate len 0))
          (.bin .add (.reg 0) (.reg 1)) (a + len) :=
        ((EvalsTo.reg 0).add (EvalsTo.reg 1) (by rw [h0, h1]; omega)).congr_val
          (by rw [h0, h1])
      refine (Tri.ret hsum).mono_post fun o ρ' h c hx => ?_
      rw [Assn.pure_credits_apply] at hx
      obtain ⟨⟨rfl, rfl⟩, hL⟩ := hx
      exact Assn.pure_mul_apply.mpr ⟨rfl, Assn.apply_congr rfl (by simp [Expr.size]) hL⟩
    · simp only [outcomePost_normal, Assn.pure_mul_apply, Assn.mul_credits_apply, fillZeroInv,
        Assn.pure_credits_apply] at hx
      obtain ⟨rfl, -, ⟨h0, h1⟩, hL⟩ := hx
      rw [Assn.pure_mul_apply, Assn.pure_credits_apply]
      refine ⟨⟨h0, h1⟩, rfl, Assn.apply_congr ?_ (by simp [hlen]) hL⟩
      rw [hlen, List.drop_length, Assn.list_nil, mul_one]
  · simp
  · rw [Assn.pure_credits_apply] at hx
    obtain ⟨rfl, hL⟩ := hx
    rw [Assn.credits_mul_apply, Assn.mul_credits_apply, Assn.pure_credits_apply,
      Assn.credits_mul_apply]
    refine ⟨rfl, Assn.apply_congr rfl ?_ hL⟩
    simp only [forUpCost, Expr.size, Nat.sub_zero]
    push_cast
    ring

/-! ### `copyWords` -/

/-- The specification of `copyWords` (of `WordRAM/CopyWords.lean`). It names the two addresses,
the list `l` at `src` and the old contents `d` at `dst`. Owning both lists means that they do not
overlap. -/
def copyWordsSpec (w : ℕ) : Spec (ℕ × ℕ × List ℕ × List ℕ) where
  pre x args := ⌜args = [x.1, x.2.1, x.2.2.1.length] ∧ x.2.2.2.length = x.2.2.1.length ∧
      1 < 2 ^ w⌝ * $ ((17 * x.2.2.1.length + 10 : ℕ) : ℤ) *
    (Assn.list x.1 x.2.2.1 * Assn.list x.2.1 x.2.2.2)
  post x _ v := ⌜v = 0⌝ * (Assn.list x.1 x.2.2.1 * Assn.list x.2.1 x.2.2.1)

/-- The invariant of the loop of `copyWords` at counter `i`: the first `i` cells at `dst` hold
the first `i` elements of `l`, the others are as before, and there are credits for the remaining
turns of the body. -/
def copyWordsInv (src dst : ℕ) (l d : List ℕ) (i : ℕ) (ρ : Regs) : Assn :=
  ⌜ρ 0 = src ∧ ρ 1 = dst ∧ ρ 2 = l.length⌝ * $ ((8 * (l.length - i) : ℕ) : ℤ) *
    (Assn.list src l * (Assn.list dst (l.take i) * Assn.list (dst + i) (d.drop i)))

theorem copyWords_meets {w : ℕ} {p : Program} {b : ℕ} (hp : p.procs[b]? = some copyWords) :
    Meets w p b (copyWordsSpec w) := by
  refine ⟨copyWords, hp, fun ⟨src, dst, l, d⟩ args => ?_⟩
  set len := l.length with hlen
  refine Tri.mono_pre (P := fun ρ => ⌜args = [src, dst, len] ∧ d.length = len ∧ 1 < 2 ^ w⌝ *
      (⌜ρ = argRegs args⌝ * $ ((17 * len + 10 : ℕ) : ℤ) *
        (Assn.list src l * Assn.list dst d))) ?_ fun ρ h c hx => by
    simp only [copyWordsSpec, Assn.pure_mul_apply, Assn.pure_credits_apply] at hx ⊢
    tauto
  refine Tri.pure_pre fun ⟨hargs, hdlen, hw⟩ => ?_
  subst hargs
  -- The length is a register, so it is a word.
  refine Tri.of_regs fun ρ₀ hρ₀ => ?_
  refine Tri.mono_pre (P := fun ρ => ⌜ρ₀ = argRegs [src, dst, len]⌝ *
      (⌜ρ = argRegs [src, dst, len]⌝ * $ ((17 * len + 10 : ℕ) : ℤ) *
        (Assn.list src l * Assn.list dst d))) (Tri.pure_pre fun hρ => ?_) fun ρ h c hx => by
    rw [Assn.pure_mul_apply] at hx
    obtain ⟨rfl, hx⟩ := hx
    rw [Assn.pure_credits_apply] at hx
    exact Assn.pure_mul_apply.mpr ⟨hx.1, Assn.pure_credits_apply.mpr hx⟩
  have hn : len < 2 ^ w := by have := hρ₀ 2; rwa [hρ] at this
  -- The loop.
  have hloop := Tri.forRange (w := w) (p := p) (r := 3) (lo := .const 0) (hi := .reg 2)
    (body := .store (.bin .add (.reg 1) (.reg 3)) (.load (.bin .add (.reg 0) (.reg 3))))
    (ρ := argRegs [src, dst, len])
    (H := $ ((8 * len : ℕ) : ℤ) * (Assn.list src l * Assn.list dst d)) (i₀ := 0) (n := len)
    (copyWordsInv src dst l d) (R := fun _ _ => ⊥) hw hn (Nat.zero_le _)
    (EvalsTo.const (Nat.two_pow_pos w))
    (fun h c hx => by
      rw [Assn.credits_mul_apply] at hx
      rw [copyWordsInv, Assn.pure_credits_apply]
      exact ⟨⟨rfl, rfl, rfl⟩, by simpa using hx⟩)
    (fun i ρ _ _ _ => EvalsTo.pure_credits fun hφ => (EvalsTo.reg 2).congr_val hφ.2.2)
    (fun i _ hi => by
      refine Tri.of_regs fun ρ₀ _ => ?_
      have hid : i < d.length := by omega
      have hsrc := Assn.list_eq_mid (a := src) (show i < l.length from hi)
      have hdrop := List.drop_eq_getElem_cons hid
      -- The cells read and written, and the rest.
      set rest := Assn.list src l * (Assn.list dst (l.take i) *
        Assn.list (dst + i + 1) (d.drop (i + 1))) with hrest
      refine Tri.mono_pre (P := fun ρ => ⌜ρ₀ 3 = i ∧ ρ₀ 0 = src ∧ ρ₀ 1 = dst ∧ ρ₀ 2 = len⌝ *
          (⌜ρ = ρ₀⌝ * $ ((8 * (len - i) : ℕ) : ℤ) * ((dst + i ↦ d[i]) * rest)))
        ?_ fun ρ h c hx => ?_
      · refine Tri.pure_pre fun ⟨h3, h0, h1, h2⟩ => ?_
        -- Both addresses are words, since both cells are owned.
        have hdst_own : ∀ ρ, ⌜ρ = ρ₀⌝ * $ ((8 * (len - i) : ℕ) : ℤ) * ((dst + i ↦ d[i]) * rest) ≤
            (dst + i ↦ d[i]) * ⊤ := fun ρ =>
          le_trans (Assn.pure_credits_le_mul_top _ _ _)
            (by rw [mul_assoc]; exact Assn.mul_le_mul_of_le le_rfl le_top)
        have hsrc_rest : rest ≤ (src + i ↦ l[i]) * ⊤ := by
          rw [hrest, hsrc, mul_assoc]; exact Assn.mul_le_mul_of_le le_rfl le_top
        have hsrc_own : (dst + i ↦ d[i]) * rest ≤ (src + i ↦ l[i]) * ⊤ := by
          refine le_trans (Assn.mul_le_mul_of_le le_rfl hsrc_rest) ?_
          rw [mul_left_comm]; exact Assn.mul_le_mul_of_le le_rfl le_top
        refine Tri.of_pointsTo_words hdst_own fun hdst_w _ => ?_
        refine Tri.of_pointsTo_words (fun ρ => le_trans (Assn.pure_credits_le_mul_top _ _ _)
          (by
            refine le_trans (Assn.mul_le_mul_of_le hsrc_own le_rfl) ?_
            rw [mul_assoc, Assn.top_mul_top])) fun hsrc_w _ => ?_
        have haddr : EvalsTo w ρ₀ ((dst + i ↦ d[i]) * rest) (.bin .add (.reg 1) (.reg 3))
            (dst + i) :=
          ((EvalsTo.reg 1).add (EvalsTo.reg 3) (by rw [h1, h3]; omega)).congr_val
            (by rw [h1, h3])
        have hval : EvalsTo w ρ₀ ((dst + i ↦ d[i]) * rest)
            (.load (.bin .add (.reg 0) (.reg 3))) l[i] :=
          (((EvalsTo.reg 0).add (EvalsTo.reg 3) (by rw [h0, h3]; omega)).congr_val
            (by rw [h0, h3])).load hsrc_own
        refine (Tri.store haddr hval).mono_post fun o ρ' h c hx => ?_
        rw [Assn.pure_credits_apply] at hx
        obtain ⟨⟨rfl, rfl⟩, hL⟩ := hx
        rw [outcomePost_normal, Assn.pure_mul_apply, copyWordsInv, Assn.pure_credits_apply]
        refine ⟨h3, ⟨by simp [h0], by simp [h1], by simpa [hlen] using h2⟩,
          Assn.apply_congr ?_ ?_ hL⟩
        · rw [hrest, List.take_succ_eq_append_getElem (show i < l.length from hi),
            Assn.list_concat, List.length_take, Nat.min_eq_left (show i ≤ l.length by omega),
            show dst + (i + 1) = dst + i + 1 by omega]
          simp only [mul_assoc, mul_comm, mul_left_comm]
        · simp only [Expr.size]; omega
      · simp only [copyWordsInv, Assn.pure_mul_apply, Assn.pure_credits_apply] at hx
        obtain ⟨rfl, h3, ⟨h0, h1, h2⟩, hL⟩ := hx
        rw [Assn.pure_mul_apply, Assn.pure_credits_apply]
        refine ⟨⟨h3, h0, h1, h2⟩, rfl, Assn.apply_congr ?_ rfl hL⟩
        rw [hrest, hdrop, Assn.list_cons]
        simp only [mul_assoc, mul_comm])
  -- The loop, then the return.
  refine (Tri.seq (hloop.frame ($ 2)) ?_ fun v ρ => ?_).mono_pre fun ρ h c hx => ?_
  · refine Tri.of_regs fun ρ₀ _ => ?_
    refine Tri.mono_pre (P := fun ρ => ⌜ρ = ρ₀⌝ * $ 2 * (Assn.list src l * Assn.list dst l)) ?_
      fun ρ h c hx => ?_
    · refine (Tri.ret (EvalsTo.const (Nat.two_pow_pos w))).mono_post fun o ρ' h c hx => ?_
      rw [Assn.pure_credits_apply] at hx
      obtain ⟨⟨rfl, rfl⟩, hL⟩ := hx
      exact Assn.pure_mul_apply.mpr ⟨rfl, Assn.apply_congr rfl (by simp [Expr.size]) hL⟩
    · simp only [outcomePost_normal, Assn.pure_mul_apply, Assn.mul_credits_apply, copyWordsInv,
        Assn.pure_credits_apply] at hx
      obtain ⟨rfl, -, -, hL⟩ := hx
      rw [Assn.pure_credits_apply]
      refine ⟨rfl, Assn.apply_congr ?_ (by simp [hlen]) hL⟩
      rw [hlen, List.take_length, show d.drop l.length = [] by
        rw [← hlen, ← hdlen]; exact List.drop_length, Assn.list_nil, mul_one]
  · simp
  · rw [Assn.pure_credits_apply] at hx
    obtain ⟨rfl, hL⟩ := hx
    rw [Assn.credits_mul_apply, Assn.mul_credits_apply, Assn.pure_credits_apply,
      Assn.credits_mul_apply]
    refine ⟨rfl, Assn.apply_congr rfl ?_ hL⟩
    simp only [forUpCost, Expr.size, Nat.sub_zero]
    push_cast
    ring

end WordRAM.Sep.Examples
