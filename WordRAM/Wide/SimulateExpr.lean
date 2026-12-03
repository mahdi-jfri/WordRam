module

public import WordRAM.Wide.Compile

/-!
# The code of an expression computes its value

`expr_sim`: if the guest expression `e` has value `v` in the guest state `gst`, and the frame
holds the guest registers and the trie holds the guest memory, then the code `c.expr dst tmp e`
puts `v` into slot `dst`. It keeps the slots below `dst` and every host register but `3`, and
costs at most `KE * e.size` with `KE = A + 40 * D + 17 * L + 100`, where `A` bounds the cost of
the arithmetic.

The code of an expression reads no random bits and moves no host register but `3`, so it is
proved with `Tri`, in the form `TriR`: a triple whose registers are those of `ρ₀` except register
`3`, and which ends normally.

This file is a step of the proof of `wide_runsTo` (`WordRAM/Wide/Theorem.lean`). A user of the
main theorem does not need it.
-/

@[expose] public section

open WordRAM.Sep

namespace WordRAM.Wide

/-! ### Triples that change only register `3` -/

/-- From registers that agree with `ρ₀` away from register `3`, and cells `P`, the statement
ends normally with cells `Q`, and the registers still agree with `ρ₀` away from `3`. -/
def TriR (w : ℕ) (p : Program) (ρ₀ : Regs) (P : Assn) (s : Stmt) (Q : Assn) : Prop :=
  Tri w p (fun ρ => ⌜∀ r, r ≠ 3 → ρ r = ρ₀ r⌝ * P) s
    (fun o ρ => ⌜o = .normal ∧ ∀ r, r ≠ 3 → ρ r = ρ₀ r⌝ * Q)

namespace TriR

variable {w : ℕ} {p : Program} {ρ₀ : Regs} {s t : Stmt}

theorem conseq {P P' Q Q' : Assn} (ht : TriR w p ρ₀ P s Q) (hP : P' ≤ P * Assn.gc)
    (hQ : Q ≤ Q' * Assn.gc) : TriR w p ρ₀ P' s Q' := by
  refine Tri.conseq ht (fun ρ => ?_) fun o ρ => ?_
  · rw [mul_assoc]; exact Assn.mul_le_mul_of_le le_rfl hP
  · rw [mul_assoc]; exact Assn.mul_le_mul_of_le le_rfl hQ

theorem frame {P Q : Assn} (ht : TriR w p ρ₀ P s Q) (R : Assn) :
    TriR w p ρ₀ (P * R) s (Q * R) := by
  refine ((Tri.frame ht R).mono_pre fun ρ => le_of_eq ?_).mono_post fun o ρ => le_of_eq ?_
  · rw [mul_assoc]
  · rw [mul_assoc]

theorem exists_pre {α : Sort*} {P : α → Assn} {Q : Assn} (ht : ∀ a, TriR w p ρ₀ (P a) s Q) :
    TriR w p ρ₀ (⨆ a, P a) s Q := by
  refine (Tri.exists_pre (P := fun a ρ => ⌜∀ r, r ≠ 3 → ρ r = ρ₀ r⌝ * P a) ht).mono_pre
    fun ρ => ?_
  rw [Assn.mul_iSup]

theorem pure_pre {φ : Prop} {P Q : Assn} (ht : φ → TriR w p ρ₀ P s Q) :
    TriR w p ρ₀ (⌜φ⌝ * P) s Q := by
  refine (Tri.pure_pre (P := fun ρ => ⌜∀ r, r ≠ 3 → ρ r = ρ₀ r⌝ * P) ht).mono_pre
    fun ρ => le_of_eq ?_
  rw [mul_left_comm]

/-- A sequence pays one step. -/
theorem seq {P R Q : Assn} (h₁ : TriR w p ρ₀ P s R) (h₂ : TriR w p ρ₀ R t Q) :
    TriR w p ρ₀ ($ 1 * P) (.seq s t) Q := by
  refine (Tri.seq_normal (h₁.mono_post fun o ρ => le_of_eq ?_) h₂).mono_pre fun ρ => le_of_eq ?_
  · rw [Assn.pure_and, mul_assoc]
  · rw [mul_left_comm]

/-- A statement proved in the standard form of the rules, for every start that agrees with
`ρ₀` away from register `3`. -/
theorem of_std {c k : ℤ} {H H' : Assn}
    (ht : ∀ ρ₁ : Regs, (∀ r, r ≠ 3 → ρ₁ r = ρ₀ r) → Tri w p (fun ρ => ⌜ρ = ρ₁⌝ * $ c * H) s
      (fun o ρ => ⌜o = .normal ∧ ρ = ρ₁⌝ * $ (c - k) * H')) (hk : k ≤ c) :
    TriR w p ρ₀ ($ c * H) s H' := by
  refine Tri.of_regs fun ρ₁ _ => ?_
  refine (Tri.pure_pre (φ := ∀ r, r ≠ 3 → ρ₁ r = ρ₀ r) (P := fun ρ => ⌜ρ = ρ₁⌝ * $ c * H)
    fun hρ₁ => ?_).mono_pre fun ρ => ?_
  · refine (ht ρ₁ hρ₁).conseq (fun ρ => Assn.le_mul_gc _) fun o ρ => ?_
    sep_entail
  · sep_entail

/-- **A call** of a procedure that meets `S`, with arguments that do not read register `3`. The
caller pays `argsSize args + 1` for the call; the callee's credits are in its pre. -/
theorem call {α : Type*} {f : ℕ} {args : List Expr} {S : Spec α} (hf : Meets w p f S) {x : α}
    {vs : List ℕ} {H Fr Q : Assn}
    (hargs : ∀ ρ : Regs, (∀ r, r ≠ 3 → ρ r = ρ₀ r) → EvalsArgs w ρ (S.pre x vs * Fr) args vs)
    (hpre : H ≤ S.pre x vs * Fr * Assn.gc) (hpost : ∀ v, S.post x vs v * Fr ≤ Q * Assn.gc) :
    TriR w p ρ₀ ($ ((argsSize args + 1 : ℕ) : ℤ) * H) (.call 3 f args) Q := by
  refine Tri.of_regs fun ρ₁ _ => ?_
  refine (Tri.pure_pre (φ := ∀ r, r ≠ 3 → ρ₁ r = ρ₀ r)
    (P := fun ρ => ⌜ρ = ρ₁⌝ * $ ((argsSize args + 1 : ℕ) : ℤ) * H) fun hρ₁ => ?_).mono_pre
    fun ρ => ?_
  · refine (tri_call_of (r := 3) (c := ((argsSize args + 1 : ℕ) : ℤ)) (H := H)
      (Q := fun ρ => ⌜∀ r, r ≠ 3 → ρ r = ρ₀ r⌝ * Q) hf (hargs ρ₁ hρ₁) hpre fun v => ?_).mono_post
      fun o ρ => le_of_eq ?_
    · rw [show ((argsSize args + 1 : ℕ) : ℤ) - (argsSize args + 1) = 0 by push_cast; ring,
        Assn.credits_zero, one_mul, mul_assoc]
      exact Assn.le_pure_mul (fun r hr => by rw [Function.update_of_ne hr]; exact hρ₁ r hr)
        (hpost v)
    · rw [Assn.pure_and, mul_assoc]
  · sep_entail

end TriR

/-- A sequence whose first part ends with some value `a` and a fact `φ a`; credits `$ k` wait
for the second part. -/
theorem TriR.seq_ex {w : ℕ} {p : Program} {ρ₀ : Regs} {s t : Stmt} {α : Sort*} {P Q : Assn}
    {φ : α → Prop} {X : α → Assn} {k : ℤ} (h₁ : TriR w p ρ₀ P s (⨆ a, ⌜φ a⌝ * X a))
    (h₂ : ∀ a, φ a → TriR w p ρ₀ (X a * $ k) t Q) :
    TriR w p ρ₀ ($ 1 * (P * $ k)) (.seq s t) Q := by
  refine TriR.seq (h₁.frame ($ k)) ?_
  rw [Assn.iSup_mul]
  refine TriR.exists_pre fun a => ?_
  refine (TriR.pure_pre (h₂ a)).conseq ?_ le_mul_gc'
  · exact le_of_eq' (mul_assoc _ _ _)
where
  le_mul_gc' : Q ≤ Q * Assn.gc := Assn.le_mul_gc Q
  le_of_eq' {A B : Assn} (h : A = B) : A ≤ B * Assn.gc := le_trans (le_of_eq h) (Assn.le_mul_gc B)

/-! ### Credits -/

theorem credits_nat_add (a b : ℕ) : ($ ((a + b : ℕ) : ℤ) : Assn) = $ (a : ℤ) * $ (b : ℤ) := by
  rw [Assn.credits_mul_credits]; push_cast; rfl

/-- More credits than needed: the rest is garbage. -/
theorem credits_le_gc_mul {a b : ℕ} (hab : b ≤ a) {X Y : Assn} (hXY : X ≤ Y * Assn.gc) :
    $ (a : ℤ) * X ≤ $ (b : ℤ) * Y * Assn.gc := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [credits_nat_add, mul_assoc]
  calc $ (b : ℤ) * ($ (d : ℤ) * X) ≤ $ (b : ℤ) * (Assn.gc * (Y * Assn.gc)) :=
        Assn.mul_le_mul_of_le le_rfl
          (Assn.mul_le_mul_of_le (Assn.credits_le_gc (by positivity)) hXY)
    _ = $ (b : ℤ) * Y * Assn.gc := by
      rw [show $ (b : ℤ) * (Assn.gc * (Y * Assn.gc)) = $ (b : ℤ) * Y * (Assn.gc * Assn.gc) by
        ac_rfl, Assn.gc_mul_gc]

/-! ### Limbs and keys -/

theorem take_limbsOf {L h D : ℕ} (hD : D ≤ L) (x : ℕ) : (limbsOf L h x).take D = limbsOf D h x := by
  rw [limbsOf, ← List.map_take, List.take_range, Nat.min_eq_left hD]; rfl

theorem keyOf_limbsOf (h D x : ℕ) : keyOf h (limbsOf D h x) = x % 2 ^ (h * D) := by
  induction D with
  | zero => simp [keyOf, limbsOf, Nat.mod_one]
  | succ D ih =>
    have e : limbsOf (D + 1) h x = limbsOf D h x ++ [x / 2 ^ (h * D) % 2 ^ h] := by
      simp [limbsOf, List.range_succ]
    rw [e, keyOf, Nat.ofDigits_append, ← keyOf, ih, length_limbsOf, Nat.ofDigits_singleton,
      ← pow_mul, show h * (D + 1) = h * D + h by ring, pow_add, Nat.mod_mul]

/-- The key of a value below `2 ^ (h * D)` is the value. -/
theorem keyOf_take_limbsOf {L h D x : ℕ} (hD : D ≤ L) (hx : x < 2 ^ (h * D)) :
    keyOf h ((limbsOf L h x).take D) = x := by
  rw [take_limbsOf hD, keyOf_limbsOf, Nat.mod_eq_of_lt hx]

theorem slot_split {L h D : ℕ} (hD : D ≤ L) (a x : ℕ) :
    Assn.list a (limbsOf L h x) =
      Assn.list a ((limbsOf L h x).take D) * Assn.list (a + D) ((limbsOf L h x).drop D) := by
  have e := Assn.list_append a ((limbsOf L h x).take D) ((limbsOf L h x).drop D)
  rw [List.take_append_drop, List.length_take, length_limbsOf, Nat.min_eq_left hD] at e
  exact e

/-! ### The assumptions on the host program -/

/-- What the compiled code needs: the sizes, and the procedures it calls with their
specifications. Every arithmetic procedure costs at most `A`. -/
structure Cfg.Ok (c : Cfg) (w w' : ℕ) (p : Program) (A : ℕ) : Prop where
  one_le_h : 1 ≤ c.h
  h_lt : c.h < w
  one_le_D : 1 ≤ c.D
  D_le : c.D ≤ c.L
  w'_le : w' ≤ c.h * c.D
  R_N : c.R + 3 ≤ c.N
  hcp : Meets w p c.cp ((WordRAM.Std.copySpec w).withCost fun x _ => 17 * x.1.length + 10)
  hfl : Meets w p c.fl ((WordRAM.Std.fillSpec w).withCost fun x _ => 14 * x.1.length + 10)
  hrd : Meets w p c.rd ((trieReadSpec w c.L c.h).withCost fun x _ =>
    40 * x.1.length + 17 * c.L + 40)
  hwr : Meets w p c.wr ((trieWriteSpec w c.L c.h).withCost fun x _ =>
    50 * x.1.length + 17 * c.L + 40)
  hops : ∀ op, Meets w p (c.ops op) ((wideOpSpec c.L c.h op).withCost fun _ _ => A)
  htest : Meets w p c.test ((wideTestSpec c.L c.h).withCost fun _ _ => A)

/-- The cost of one node of an expression. -/
def KE (c : Cfg) (A : ℕ) : ℕ := A + 40 * c.D + 17 * c.L + 100

theorem evalsTo_slot {w : ℕ} {ρ ρ₀ : Regs} {H : Assn} (c : Cfg) {fr s : ℕ}
    (hfr : ρ fr = ρ₀ fr) (hs : s * c.L < 2 ^ w) (hb : ρ₀ fr + s * c.L < 2 ^ w) :
    EvalsTo w ρ H (c.slot fr s) (ρ₀ fr + s * c.L) :=
  (EvalsTo.add (EvalsTo.reg fr) (EvalsTo.const hs) (by rw [hfr]; exact hb)).congr_val
    (by rw [hfr])

theorem credits_three (a b : ℕ) (X : Assn) :
    ($ 1 * ($ (a : ℤ) * X * $ (b : ℤ)) : Assn) = $ ((1 + a + b : ℕ) : ℤ) * X := by
  rw [credits_nat_add, credits_nat_add, Nat.cast_one]; ac_rfl

theorem credits_le_gc_mul2 {a b d : ℕ} (hab : b + d ≤ a) {X Y : Assn} (hXY : X ≤ Y * Assn.gc) :
    $ (a : ℤ) * X ≤ $ (b : ℤ) * ($ (d : ℤ) * Y) * Assn.gc := by
  rw [← mul_assoc, ← credits_nat_add]
  exact credits_le_gc_mul hab hXY

theorem le_of_eq' {A B : Assn} (h : A = B) : A ≤ B * Assn.gc :=
  le_trans (le_of_eq h) (Assn.le_mul_gc B)

/-- The post of the code of an expression, from the new values `u` of the frame. -/
def exprPost (c : Cfg) (w' : ℕ) (F rt : ℕ) (g : ℕ → ℕ) (dst v : ℕ) (vals : ℕ → ℕ) : Assn :=
  ⨆ vals' : ℕ → ℕ, ⌜vals' dst = v ∧ (∀ i < dst, vals' i = vals i) ∧ ∀ i < c.N, vals' i < 2 ^ w'⌝ *
    (wides c.L c.h F c.N vals' * trie c.L c.h c.D rt g)

theorem exprPost_intro {c : Cfg} {w' F rt dst v : ℕ} {g vals : ℕ → ℕ} {Y : Assn} (u : ℕ → ℕ)
    (hu : u dst = v) (hlt : ∀ i < dst, u i = vals i) (hb : ∀ i < c.N, u i < 2 ^ w')
    (hY : Y ≤ wides c.L c.h F c.N u * trie c.L c.h c.D rt g * Assn.gc) :
    Y ≤ exprPost c w' F rt g dst v vals * Assn.gc :=
  le_trans hY (Assn.mul_le_mul_of_le (Assn.le_iSup_of u (Assn.le_pure_mul ⟨hu, hlt, hb⟩ le_rfl))
    le_rfl)

/-- **The code of an expression computes its value.** -/
theorem expr_sim {c : Cfg} {w w' : ℕ} {p : Program} {A : ℕ} (hc : c.Ok w w' p A)
    {gst : State} (hgw : WordsOk w' gst) {g : ℕ → ℕ} (hg : ∀ a < 2 ^ w', g a = gst.mem a)
    {ρ₀ : Regs} (hF : ρ₀ 0 + c.N * c.L < 2 ^ w) :
    ∀ (e : Expr) (v dst tmp : ℕ) (vals : ℕ → ℕ), e.eval w' gst = some v → e.regBound ≤ c.R →
      c.R ≤ dst → dst < tmp → tmp + exprDepth e ≤ c.N →
      (∀ i < c.R, vals i = gst.regs i) → (∀ i < c.N, vals i < 2 ^ w') →
      TriR w p ρ₀ ($ ((KE c A * e.size : ℕ) : ℤ) *
          (wides c.L c.h (ρ₀ 0) c.N vals * trie c.L c.h c.D (ρ₀ 2) g))
        (c.expr dst tmp e) (exprPost c w' (ρ₀ 0) (ρ₀ 2) g dst v vals) := by
  have hDL := hc.D_le
  have hh := hc.one_le_h
  have hhw : 2 ^ c.h < 2 ^ w := Nat.pow_lt_pow_right (by norm_num) hc.h_lt
  have hwD : 2 ^ w' ≤ 2 ^ (c.h * c.D) := Nat.pow_le_pow_right (by norm_num) hc.w'_le
  have hDLp : 2 ^ (c.h * c.D) ≤ 2 ^ (c.h * c.L) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hDL)
  have hw1 : 1 < 2 ^ w := Nat.one_lt_two_pow (by have := hc.h_lt; wr_omega)
  have hlimb : ∀ x l, l ∈ limbsOf c.L c.h x → l < 2 ^ w := fun x l hl =>
    lt_trans (lt_of_mem_limbsOf hl) hhw
  -- every slot address is a word
  have hslot : ∀ s, s < c.N → s * c.L < 2 ^ w ∧ ρ₀ 0 + s * c.L < 2 ^ w ∧
      ρ₀ 0 + s * c.L + c.L ≤ ρ₀ 0 + c.N * c.L := by
    intro s hs
    have : s * c.L + c.L ≤ c.N * c.L := by rw [← Nat.add_one_mul]; exact Nat.mul_le_mul_right _ hs
    wr_omega
  have hL : c.L < 2 ^ w := by
    have := hslot 0 (by have := hc.R_N; wr_omega)
    have : c.L ≤ c.N * c.L := Nat.le_mul_of_pos_left _ (by have := hc.R_N; wr_omega)
    wr_omega
  intro e
  induction e with
  | const k =>
    intro v dst tmp vals he _ hRd hdt hN hregs hb
    have hk : k < 2 ^ w' := by
      simp only [Expr.eval] at he; split at he
      · assumption
      · simp at he
    have hv : v = k := by
      simp only [Expr.eval, hk, ite_true, Option.some.injEq] at he; exact he.symm
    subst hv
    have hdN : dst < c.N := by simp only [exprDepth] at hN; wr_omega
    obtain ⟨hs1, hs2, hs3⟩ := hslot dst hdN
    refine TriR.conseq (P := $ ((6 * c.L + 1 : ℕ) : ℤ) *
        ((widesEx c.L c.h (ρ₀ 0) c.N vals {dst} * trie c.L c.h c.D (ρ₀ 2) g) *
          Assn.list (ρ₀ 0 + (dst * c.L + 0)) (limbsOf c.L c.h (vals dst))))
      (Q := (widesEx c.L c.h (ρ₀ 0) c.N vals {dst} * trie c.L c.h c.D (ρ₀ 2) g) *
          Assn.list (ρ₀ 0 + (dst * c.L + 0)) (limbsOf c.L c.h v)) ?_ ?_ ?_
    · refine TriR.of_std (k := ((6 * c.L + 1 : ℕ) : ℤ)) (fun ρ₁ hρ₁ => ?_) le_rfl
      have h0 : ρ₁ 0 = ρ₀ 0 := hρ₁ 0 (by decide)
      have hst := storesAt_tri (L := c.L) (w := w) (p := p) (s := dst) (ρ := ρ₁) (j := 0)
        (ls := limbsOf c.L c.h v) (zs := limbsOf c.L c.h (vals dst))
        (c := ((6 * c.L + 1 : ℕ) : ℤ)) (by simp) (hlimb v) (by simp; wr_omega) (by simp; wr_omega)
      rw [h0] at hst
      exact Tri.post_std (Tri.frame_std hst _) (by simp) rfl
    · rw [wides_one hdN, add_zero]
      simp only [Expr.size, KE]
      sep_entail
    · refine exprPost_intro (Function.update vals dst v) (by simp)
        (fun i hi => Function.update_of_ne (by wr_omega) _ _) (fun i hi => ?_) ?_
      · by_cases hid : i = dst
        · subst hid; simp [hk]
        · rw [Function.update_of_ne hid]; exact hb i hi
      · rw [← wides_put_one hdN, add_zero]
        sep_entail
  | reg r =>
    intro v dst tmp vals he hR hRd hdt hN hregs hb
    have hv : v = gst.regs r := by
      simp only [Expr.eval, Option.some.injEq] at he; exact he.symm
    subst hv
    have hr : r < c.R := by simp only [Expr.regBound] at hR; wr_omega
    have hdN : dst < c.N := by simp only [exprDepth] at hN; wr_omega
    have hrN : r < c.N := by wr_omega
    have hrd : r ≠ dst := by wr_omega
    obtain ⟨hs1, hs2, hs3⟩ := hslot dst hdN
    obtain ⟨hr1, hr2, hr3⟩ := hslot r hrN
    have hcall := TriR.call (ρ₀ := ρ₀) (args := [c.slot 0 r, c.slot 0 dst, .const c.L])
      (x := (limbsOf c.L c.h (vals r), limbsOf c.L c.h (vals dst)))
      (vs := [ρ₀ 0 + r * c.L, ρ₀ 0 + dst * c.L, c.L])
      (H := $ ((17 * (limbsOf c.L c.h (vals r)).length + 10 : ℕ) : ℤ) *
        (Assn.list (ρ₀ 0 + r * c.L) (limbsOf c.L c.h (vals r)) *
          Assn.list (ρ₀ 0 + dst * c.L) (limbsOf c.L c.h (vals dst)) *
          (widesEx c.L c.h (ρ₀ 0) c.N vals {r, dst} * trie c.L c.h c.D (ρ₀ 2) g)))
      (Fr := widesEx c.L c.h (ρ₀ 0) c.N vals {r, dst} * trie c.L c.h c.D (ρ₀ 2) g)
      (Q := exprPost c w' (ρ₀ 0) (ρ₀ 2) g dst (gst.regs r) vals) hc.hcp
      (fun ρ hρ => EvalsArgs.cons (evalsTo_slot c (hρ 0 (by decide)) hr1 hr2)
        (EvalsArgs.cons (evalsTo_slot c (hρ 0 (by decide)) hs1 hs2)
          (EvalsArgs.cons (EvalsTo.const hL) EvalsArgs.nil))) ?_ ?_
    · refine hcall.conseq ?_ (Assn.le_mul_gc _)
      rw [wides_two hrN hdN hrd]
      simp only [Expr.size, KE, argsSize, Cfg.slot, length_limbsOf]
      sep_entail
    · simp only [Spec.withCost, WordRAM.Std.copySpec]
      sep_entail
    · intro v'
      simp only [WordRAM.Std.copySpec]
      sep_entail
      refine exprPost_intro (Function.update vals dst (vals r)) (by simp [hregs r hr])
        (fun i hi => Function.update_of_ne (by wr_omega) _ _) (fun i hi => ?_) ?_
      · by_cases hid : i = dst
        · subst hid; simp [hb r hrN]
        · rw [Function.update_of_ne hid]; exact hb i hi
      · rw [← wides_put_two hrN hdN hrd]
        sep_entail
  | load a iha =>
    intro v dst tmp vals he hR hRd hdt hN hregs hb
    obtain ⟨x, hax, hv⟩ : ∃ x, a.eval w' gst = some x ∧ v = gst.mem x := by
      simp only [Expr.eval] at he
      cases hx : a.eval w' gst with
      | none => rw [hx] at he; simp at he
      | some x => rw [hx] at he; exact ⟨x, rfl, (Option.some.inj he).symm⟩
    subst hv
    have hxw : x < 2 ^ w' := Expr.eval_lt hgw.1 hgw.2 hax
    simp only [exprDepth] at hN
    have hdN : dst < c.N := by wr_omega
    have htN : tmp < c.N := by wr_omega
    have htd : tmp ≠ dst := by wr_omega
    obtain ⟨hs1, hs2, hs3⟩ := hslot dst hdN
    obtain ⟨ht1, ht2, ht3⟩ := hslot tmp htN
    have hA := iha x tmp (tmp + 1) vals hax (by simpa [Expr.regBound] using hR) (by wr_omega)
      (by wr_omega) (by wr_omega) hregs hb
    have hD : c.D < 2 ^ w := by wr_omega
    refine TriR.conseq (P := $ 1 * ($ ((KE c A * a.size : ℕ) : ℤ) *
        (wides c.L c.h (ρ₀ 0) c.N vals * trie c.L c.h c.D (ρ₀ 2) g) *
        $ ((9 + (40 * c.D + 17 * c.L + 40) : ℕ) : ℤ))) ?_ ?_ (Assn.le_mul_gc _)
    · refine TriR.seq_ex hA fun vals1 ⟨h1d, h1lt, h1b⟩ => ?_
      subst h1d
      have hks : ((limbsOf c.L c.h (vals1 tmp)).take c.D).length = c.D := by simp; wr_omega
      have hdig : ∀ k ∈ (limbsOf c.L c.h (vals1 tmp)).take c.D, k < 2 ^ c.h :=
        fun k hk => lt_of_mem_limbsOf (List.mem_of_mem_take hk)
      have hcall := TriR.call (ρ₀ := ρ₀)
        (args := [.reg 2, .const c.D, c.slot 0 tmp, c.slot 0 dst])
        (x := ((limbsOf c.L c.h (vals1 tmp)).take c.D, g, limbsOf c.L c.h (vals1 dst)))
        (vs := [ρ₀ 2, c.D, ρ₀ 0 + tmp * c.L, ρ₀ 0 + dst * c.L])
        (H := $ ((40 * ((limbsOf c.L c.h (vals1 tmp)).take c.D).length + 17 * c.L + 40 : ℕ) : ℤ) *
          (trie c.L c.h c.D (ρ₀ 2) g *
            Assn.list (ρ₀ 0 + tmp * c.L) ((limbsOf c.L c.h (vals1 tmp)).take c.D) *
            Assn.list (ρ₀ 0 + dst * c.L) (limbsOf c.L c.h (vals1 dst)) *
            (Assn.list (ρ₀ 0 + tmp * c.L + c.D) ((limbsOf c.L c.h (vals1 tmp)).drop c.D) *
              widesEx c.L c.h (ρ₀ 0) c.N vals1 {tmp, dst})))
        (Fr := Assn.list (ρ₀ 0 + tmp * c.L + c.D) ((limbsOf c.L c.h (vals1 tmp)).drop c.D) *
          widesEx c.L c.h (ρ₀ 0) c.N vals1 {tmp, dst})
        (Q := exprPost c w' (ρ₀ 0) (ρ₀ 2) g dst (gst.mem (vals1 tmp)) vals) hc.hrd
        (fun ρ hρ => EvalsArgs.cons ((EvalsTo.reg 2).congr_val (hρ 2 (by decide)))
          (EvalsArgs.cons (EvalsTo.const hD)
            (EvalsArgs.cons (evalsTo_slot c (hρ 0 (by decide)) ht1 ht2)
              (EvalsArgs.cons (evalsTo_slot c (hρ 0 (by decide)) hs1 hs2) EvalsArgs.nil)))) ?_ ?_
      · refine hcall.conseq ?_ (Assn.le_mul_gc _)
        rw [wides_two htN hdN htd, slot_split hDL (ρ₀ 0 + tmp * c.L) (vals1 tmp), hks]
        simp only [argsSize, Cfg.slot, Expr.size]
        sep_entail
      · simp only [Spec.withCost, trieReadSpec]
        sep_entail
      · intro v'
        simp only [trieReadSpec]
        sep_entail
        rw [keyOf_take_limbsOf hDL (lt_of_lt_of_le hxw hwD), hg _ hxw]
        refine exprPost_intro (Function.update vals1 dst (gst.mem (vals1 tmp))) (by simp)
          (fun i hi => by rw [Function.update_of_ne (by wr_omega)]; exact h1lt i (by wr_omega))
          (fun i hi => ?_) ?_
        · by_cases hid : i = dst
          · subst hid; simp [hgw.2]
          · rw [Function.update_of_ne hid]; exact h1b i hi
        · rw [← wides_put_two htN hdN htd, slot_split hDL (ρ₀ 0 + tmp * c.L) (vals1 tmp)]
          sep_entail
    · have hKE : 1 + (9 + (40 * c.D + 17 * c.L + 40)) ≤ KE c A := by simp only [KE]; wr_omega
      simp only [Expr.size, Nat.mul_add_one]
      sep_entail
  | bin op a b iha ihb =>
    intro v dst tmp vals he hR hRd hdt hN hregs hb
    obtain ⟨x, y, hax, hby, hfit, hv⟩ : ∃ x y, a.eval w' gst = some x ∧ b.eval w' gst = some y ∧
        op.eval x y < 2 ^ w' ∧ v = op.eval x y := by
      simp only [Expr.eval] at he
      cases hx : a.eval w' gst with
      | none => rw [hx] at he; simp at he
      | some x =>
        cases hy : b.eval w' gst with
        | none => rw [hx, hy] at he; simp at he
        | some y =>
          rw [hx, hy] at he
          simp only at he
          split_ifs at he with hfit
          exact ⟨x, y, rfl, rfl, hfit, (Option.some.inj he).symm⟩
    subst hv
    have hxw : x < 2 ^ w' := Expr.eval_lt hgw.1 hgw.2 hax
    have hyw : y < 2 ^ w' := Expr.eval_lt hgw.1 hgw.2 hby
    simp only [exprDepth] at hN
    simp only [Expr.regBound] at hR
    have hdN : dst < c.N := by wr_omega
    have htN : tmp < c.N := by wr_omega
    have ht1N : tmp + 1 < c.N := by wr_omega
    have ht2N : tmp + 2 < c.N := by wr_omega
    have ht3N : tmp + 3 < c.N := by wr_omega
    obtain ⟨hs1, hs2, hs3⟩ := hslot dst hdN
    obtain ⟨ht1, ht2, ht3⟩ := hslot tmp htN
    obtain ⟨hu1, hu2, hu3⟩ := hslot (tmp + 1) ht1N
    obtain ⟨hv1, hv2, hv3⟩ := hslot (tmp + 2) ht2N
    have e3 : (tmp + 3) * c.L = (tmp + 2) * c.L + c.L := by ring
    have hA := iha x tmp (tmp + 1) vals hax (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) hregs hb
    have hKE : 1 + 1 + (15 + A) ≤ KE c A := by simp only [KE]; wr_omega
    have hhw' : c.h < 2 ^ w := lt_trans (Nat.lt_two_pow_self) hhw
    refine TriR.conseq (P := $ 1 * ($ ((KE c A * a.size : ℕ) : ℤ) *
        (wides c.L c.h (ρ₀ 0) c.N vals * trie c.L c.h c.D (ρ₀ 2) g) *
        $ ((1 + KE c A * b.size + (15 + A) : ℕ) : ℤ))) ?_ ?_ (Assn.le_mul_gc _)
    · refine TriR.seq_ex hA fun vals1 ⟨h1d, h1lt, h1b⟩ => ?_
      have hB := ihb y (tmp + 1) (tmp + 2) vals1 hby (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega)
        (fun i hi => (h1lt i (by wr_omega)).trans (hregs i hi)) h1b
      refine TriR.conseq (P := $ 1 * ($ ((KE c A * b.size : ℕ) : ℤ) *
          (wides c.L c.h (ρ₀ 0) c.N vals1 * trie c.L c.h c.D (ρ₀ 2) g) *
          $ ((15 + A : ℕ) : ℤ))) ?_ ?_ (Assn.le_mul_gc _)
      · refine TriR.seq_ex hB fun vals2 ⟨h2d, h2lt, h2b⟩ => ?_
        have h2t : vals2 tmp = x := (h2lt tmp (by wr_omega)).trans h1d
        subst h2t h2d
        have hx' : vals2 tmp < 2 ^ (c.h * c.L) := by wr_omega
        have hy' : vals2 (tmp + 1) < 2 ^ (c.h * c.L) := by wr_omega
        have hz' : op.eval (vals2 tmp) (vals2 (tmp + 1)) < 2 ^ (c.h * c.L) := by wr_omega
        have hcall := TriR.call (ρ₀ := ρ₀)
          (args := [c.slot 0 tmp, c.slot 0 (tmp + 1), c.slot 0 dst, c.slot 0 (tmp + 2),
            .const c.L, .const c.h])
          (x := (vals2 tmp, vals2 (tmp + 1), vals2 dst, limbsOf c.L c.h (vals2 (tmp + 2)),
            limbsOf c.L c.h (vals2 (tmp + 3))))
          (vs := [ρ₀ 0 + tmp * c.L, ρ₀ 0 + (tmp + 1) * c.L, ρ₀ 0 + dst * c.L,
            ρ₀ 0 + (tmp + 2) * c.L, c.L, c.h])
          (H := $ ((A : ℕ) : ℤ) *
            (Assn.list (ρ₀ 0 + tmp * c.L) (limbsOf c.L c.h (vals2 tmp)) *
              Assn.list (ρ₀ 0 + (tmp + 1) * c.L) (limbsOf c.L c.h (vals2 (tmp + 1))) *
              Assn.list (ρ₀ 0 + dst * c.L) (limbsOf c.L c.h (vals2 dst)) *
              Assn.list (ρ₀ 0 + (tmp + 2) * c.L) (limbsOf c.L c.h (vals2 (tmp + 2))) *
              Assn.list (ρ₀ 0 + (tmp + 3) * c.L) (limbsOf c.L c.h (vals2 (tmp + 3))) *
              (widesEx c.L c.h (ρ₀ 0) c.N vals2
                (insert (tmp + 3) (insert (tmp + 2) {tmp, tmp + 1, dst})) *
                trie c.L c.h c.D (ρ₀ 2) g)))
          (Fr := widesEx c.L c.h (ρ₀ 0) c.N vals2
            (insert (tmp + 3) (insert (tmp + 2) {tmp, tmp + 1, dst})) * trie c.L c.h c.D (ρ₀ 2) g)
          (Q := exprPost c w' (ρ₀ 0) (ρ₀ 2) g dst (op.eval (vals2 tmp) (vals2 (tmp + 1))) vals)
          (hc.hops op)
          (fun ρ hρ => EvalsArgs.cons (evalsTo_slot c (hρ 0 (by decide)) ht1 ht2)
            (EvalsArgs.cons (evalsTo_slot c (hρ 0 (by decide)) hu1 hu2)
              (EvalsArgs.cons (evalsTo_slot c (hρ 0 (by decide)) hs1 hs2)
                (EvalsArgs.cons (evalsTo_slot c (hρ 0 (by decide)) hv1 hv2)
                  (EvalsArgs.cons (EvalsTo.const hL)
                    (EvalsArgs.cons (EvalsTo.const hhw') EvalsArgs.nil)))))) ?_ ?_
        · refine hcall.conseq ?_ (Assn.le_mul_gc _)
          simp only [argsSize, Cfg.slot, Expr.size]
          rw [wides_three htN ht1N hdN (by wr_omega) (by wr_omega) (by wr_omega),
            widesEx_out (i := tmp + 2) ht2N (by simp; wr_omega),
            widesEx_out (i := tmp + 3) ht3N (by simp; wr_omega)]
          sep_entail
        · simp only [Spec.withCost, wideOpSpec]
          sep_entail
        · intro v'
          simp only [wideOpSpec]
          sep_entail
          refine exprPost_intro (Function.update (Function.update (Function.update vals2 dst
              (op.eval (vals2 tmp) (vals2 (tmp + 1)))) (tmp + 2) 0) (tmp + 3) 0)
            (by simp [show dst ≠ tmp + 3 by wr_omega, show dst ≠ tmp + 2 by wr_omega])
            (fun i hi => by sep_update; rw [h2lt i (by wr_omega)]; exact h1lt i (by wr_omega))
            (fun i hi => ?_) ?_
          · by_cases hi3 : i = tmp + 3
            · subst hi3; simp
            by_cases hi2 : i = tmp + 2
            · subst hi2; simp
            rw [Function.update_of_ne hi3, Function.update_of_ne hi2]
            by_cases hid : i = dst
            · subst hid; simp [hfit]
            · rw [Function.update_of_ne hid]; exact h2b i hi
          · have hput : ∀ u : ℕ → ℕ, (∀ i, i ≠ tmp → i ≠ tmp + 1 → i ≠ dst → i ≠ tmp + 2 →
                i ≠ tmp + 3 → u i = vals2 i) →
                wides c.L c.h (ρ₀ 0) c.N u =
                  Assn.list (ρ₀ 0 + tmp * c.L) (limbsOf c.L c.h (u tmp)) *
                  Assn.list (ρ₀ 0 + (tmp + 1) * c.L) (limbsOf c.L c.h (u (tmp + 1))) *
                  Assn.list (ρ₀ 0 + dst * c.L) (limbsOf c.L c.h (u dst)) *
                  (Assn.list (ρ₀ 0 + (tmp + 2) * c.L) (limbsOf c.L c.h (u (tmp + 2))) *
                  (Assn.list (ρ₀ 0 + (tmp + 3) * c.L) (limbsOf c.L c.h (u (tmp + 3))) *
                  widesEx c.L c.h (ρ₀ 0) c.N vals2
                    (insert (tmp + 3) (insert (tmp + 2) {tmp, tmp + 1, dst})))) := by
              intro u hu
              rw [wides_three htN ht1N hdN (by wr_omega) (by wr_omega) (by wr_omega) u,
                widesEx_out (S := {tmp, tmp + 1, dst}) (i := tmp + 2) ht2N (by simp; wr_omega) u,
                widesEx_out (S := insert (tmp + 2) {tmp, tmp + 1, dst}) (i := tmp + 3) ht3N
                  (by simp; wr_omega) u,
                widesEx_congr (u := u) (vals := vals2) fun i hi => by
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
                  exact hu i hi.2.2.1 hi.2.2.2.1 hi.2.2.2.2 hi.2.1 hi.1]
            rw [hput _ fun i h1 h2 h3 h4 h5 => by
              rw [Function.update_of_ne h5, Function.update_of_ne h4, Function.update_of_ne h3]]
            sep_update
            simp only [limbsOf_zero]
            rw [e3]
            sep_entail
      · sep_entail
    · simp only [Expr.size, Nat.mul_add_one, Nat.mul_add]
      sep_entail

end WordRAM.Wide
