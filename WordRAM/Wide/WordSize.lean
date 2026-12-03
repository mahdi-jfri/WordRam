module

public import WordRAM.Wide.Prob

/-!
# The main theorem in the form of the model

In the model the word size of a run is `wordSize c input` for a constant `c`. This file states
the main theorem in that form. The user gives the guest program `Q`, its word size `w'`, the
limb size `h` and a time bound `a * (n + 2) ^ e` on the guest cost plus the output length, for
inputs of `n` words. The sizes of the simulation are chosen from these (`Par.ofGuest`): wide
values of `D = ⌈w' / h⌉` limbs. Then for every constant `c` at least `Par.wordConst`, the host
program runs at word size `wordSize c` of its input (`wide_wordSize`, and `wide_wordSize_prob`
for the form with probability).

The host steps per guest step are at most `(127 h + 600) * (D + 1) ^ 2` (`slowdown_le`).
-/

@[expose] public section

open MeasureTheory

namespace WordRAM.Wide

/-- The largest `regBound` of a procedure of `Q`. -/
def Program.regMax (Q : Program) : ℕ := Q.procs.foldr (fun s acc => max s.regBound acc) 0

theorem le_foldr_max {f : Stmt → ℕ} : ∀ {l : List Stmt} {s : Stmt}, s ∈ l →
    f s ≤ l.foldr (fun s acc => max (f s) acc) 0
  | _ :: _, _, .head _ => le_max_left _ _
  | _ :: _, _, .tail _ h => le_trans (le_foldr_max h) (le_max_right _ _)

/-- The number of limbs of `h` bits of a word of `w'` bits: `⌈w' / h⌉`. -/
def limbsFor (w' h : ℕ) : ℕ := (w' + h - 1) / h

theorem limbsFor_spec {w' h : ℕ} (hh : 1 ≤ h) (hw' : 1 ≤ w') :
    1 ≤ limbsFor w' h ∧ w' ≤ h * limbsFor w' h ∧ h * (limbsFor w' h - 1) < w' := by
  have hd := Nat.div_add_mod (w' + h - 1) h
  have hr := Nat.mod_lt (w' + h - 1) (by wr_omega : 0 < h)
  simp only [limbsFor]
  generalize (w' + h - 1) / h = D at hd ⊢
  generalize (w' + h - 1) % h = r at hd hr
  have hD : 1 ≤ D := by
    rcases D with _ | D
    · wr_omega
    · wr_omega
  refine ⟨hD, by wr_omega, ?_⟩
  rw [Nat.mul_sub_one]
  wr_omega

namespace Par

/-- **The sizes for a guest program.** For the guest program `Q` with words of `w'` bits, and
limbs of `h` bits: wide values and keys of `D = ⌈w' / h⌉` limbs, a top limb of the bits that are
left, the registers of `Q`, and frames large enough for every procedure of `Q`. -/
def ofGuest (Q : Program) (w' h : ℕ) : Par :=
  ⟨limbsFor w' h, h, limbsFor w' h, w' - (limbsFor w' h - 1) * h, Program.regMax Q,
    Program.regMax Q + 3 + Program.depth Q⟩

theorem ofGuest_fits (Q : Program) (w' h : ℕ) : (ofGuest Q w' h).GuestFits Q := by
  intro f body hf
  have hm := List.mem_of_getElem? hf
  have h1 : body.regBound ≤ Program.regMax Q := le_foldr_max (f := Stmt.regBound) hm
  have h2 : stmtDepth body ≤ Program.depth Q := le_foldr_max (f := stmtDepth) hm
  simp only [ofGuest]
  wr_omega

theorem ofGuest_wordOk (Q : Program) {w' h : ℕ} (hh : 1 ≤ h) (hw' : 1 ≤ w') :
    (ofGuest Q w' h).WordOk w' := by
  obtain ⟨h1, h2, h3⟩ := limbsFor_spec hh hw'
  obtain ⟨D, hD⟩ : ∃ D, limbsFor w' h = D + 1 := ⟨limbsFor w' h - 1, by wr_omega⟩
  rw [hD, Nat.add_sub_cancel] at h3
  rw [hD, Nat.mul_add_one] at h2
  have e : (limbsFor w' h - 1) * h = h * D := by rw [hD, Nat.add_sub_cancel, mul_comm]
  refine ⟨?_, ?_, ?_⟩ <;> simp only [ofGuest] <;> rw [e] <;> wr_omega

/-- The sizes of `ofGuest` that hold for word sizes `w` with `2 * h ≤ w` and `h * D < 2 ^ w`. -/
theorem ofGuest_sizeOk (Q : Program) {w w' h : ℕ} (hh : 1 ≤ h) (hw' : 1 ≤ w')
    (h2 : 2 * h ≤ w) (hL : h * limbsFor w' h < 2 ^ w) : (ofGuest Q w' h).SizeOk w w' := by
  obtain ⟨h1, h2', -⟩ := limbsFor_spec hh hw'
  exact ⟨hh, h2, h1, le_rfl, h2', by simp only [ofGuest]; wr_omega, hL⟩

/-- **The slowdown.** With `D = ⌈w' / h⌉` limbs, a guest step costs at most
`(127 h + 600) * (D + 1) ^ 2` host steps. -/
theorem slowdown_le (Q : Program) (w' h : ℕ) :
    (ofGuest Q w' h).A + 90 * (ofGuest Q w' h).D + 57 * (ofGuest Q w' h).L + 200 ≤
      (127 * h + 600) * (limbsFor w' h + 1) ^ 2 := by
  simp only [A, ofGuest, WordRAM.Std.limbsMulCost, WordRAM.Std.limbsDivModCost]
  generalize limbsFor w' h = D
  ring_nf
  wr_omega

variable (P : Par)

/-- The constant of the host memory: `P.need n l k ≤ P.bigM a * (n + 2) ^ (e + 1)` when
`k + l ≤ a * (n + 2) ^ e`. It also bounds `h * L`. -/
def bigM (a : ℕ) : ℕ :=
  P.lay.oH + 1 + P.L + P.D * (P.L + 2 ^ P.h) + (P.space + P.L) * a + P.h * P.L

/-- The constant `c` of the word size `wordSize c` that is enough for the time bound
`a * (n + 2) ^ e`. -/
def wordConst (a e : ℕ) : ℕ := 2 * P.h + (e + 1) + (Nat.log 2 (P.bigM a) + 1)

theorem need_le {n l k a e : ℕ} (hT : k + l ≤ a * (n + 2) ^ e) :
    P.need n l k ≤ P.bigM a * (n + 2) ^ (e + 1) := by
  have hX : 1 ≤ (n + 2) ^ e := Nat.one_le_pow _ _ (by wr_omega)
  have hY : (n + 2) ^ (e + 1) = (n + 2) ^ e * (n + 2) := pow_succ _ _
  generalize (n + 2) ^ e = X at hX hY hT
  rw [hY]
  have h1 : P.space * k + P.L * l ≤ (P.space + P.L) * (a * X) :=
    le_trans (by wr_nlinarith) (Nat.mul_le_mul_left _ hT)
  have h2 : (P.space + P.L) * (a * X) ≤ (P.space + P.L) * a * (X * (n + 2)) := by
    rw [mul_assoc]; exact Nat.mul_le_mul_left _ (by wr_nlinarith)
  have hYn : n + 2 ≤ X * (n + 2) := Nat.le_mul_of_pos_left _ hX
  generalize X * (n + 2) = Y at h2 hYn
  have e1 : P.lay.oH + 1 ≤ (P.lay.oH + 1) * Y := Nat.le_mul_of_pos_right _ (by wr_omega)
  have e2 : P.L * n + n * (P.D * (P.L + 2 ^ P.h)) ≤ (P.L + P.D * (P.L + 2 ^ P.h)) * Y :=
    calc _ = (P.L + P.D * (P.L + 2 ^ P.h)) * n := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by wr_omega)
  simp only [need, bigM]
  calc _ ≤ (P.lay.oH + 1) * Y + (P.L + P.D * (P.L + 2 ^ P.h)) * Y +
        (P.space + P.L) * a * Y + P.h * P.L * Y := by wr_omega
    _ = _ := by ring

/-- `2 ^ wordSize c input` is at least `(n + 2) ^ c` when the input has at least `n` words. -/
theorem pow_wordSize_ge {c n : ℕ} {input : List ℕ} (hn : n ≤ input.length) :
    (n + 2) ^ c ≤ 2 ^ wordSize c input := by
  simp only [wordSize]
  rw [mul_comm, pow_mul]
  refine Nat.pow_le_pow_left ?_ c
  have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num)
    (input.length + input.foldr max 0 + 2)
  wr_omega

/-- With `c ≥ P.wordConst a e`, the word size `wordSize c` of the host input is large enough:
`2 * h ≤ w`, `h * L < 2 ^ w`, and the memory of the host fits. -/
theorem wordSize_ok {a e c : ℕ} (hc : P.wordConst a e ≤ c) (hL1 : 1 ≤ P.L) {x : List ℕ}
    {l k : ℕ} (hT : k + l ≤ a * (x.length + 2) ^ e) :
    2 * P.h ≤ wordSize c (encode P.L P.h x) ∧ P.h * P.L < 2 ^ wordSize c (encode P.L P.h x) ∧
      P.need x.length l k < 2 ^ wordSize c (encode P.L P.h x) := by
  have hn : x.length ≤ (encode P.L P.h x).length := by
    rw [length_encode]; exact Nat.le_mul_of_pos_left _ hL1
  have hpow := pow_wordSize_ge (c := c) hn
  have hY : 1 ≤ (x.length + 2) ^ (e + 1) := Nat.one_le_pow _ _ (by wr_omega)
  have hM := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (P.bigM a)
  -- `M * (n + 2) ^ (e + 1) < 2 ^ (log M + 1) * (n + 2) ^ (e + 1) ≤ (n + 2) ^ c`
  have hlt : P.bigM a * (x.length + 2) ^ (e + 1) < (x.length + 2) ^ c := by
    calc P.bigM a * (x.length + 2) ^ (e + 1)
        < 2 ^ (Nat.log 2 (P.bigM a)).succ * (x.length + 2) ^ (e + 1) :=
          Nat.mul_lt_mul_of_pos_right hM hY
      _ ≤ (x.length + 2) ^ (Nat.log 2 (P.bigM a)).succ * (x.length + 2) ^ (e + 1) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by wr_omega) _)
      _ = (x.length + 2) ^ ((Nat.log 2 (P.bigM a)).succ + (e + 1)) := (pow_add _ _ _).symm
      _ ≤ (x.length + 2) ^ c := Nat.pow_le_pow_right (by wr_omega) (by simp only [wordConst] at hc; wr_omega)
  have hhL : P.h * P.L ≤ P.bigM a * (x.length + 2) ^ (e + 1) :=
    le_trans (by simp only [bigM]; wr_omega) (Nat.le_mul_of_pos_right _ hY)
  have hw : c ≤ wordSize c (encode P.L P.h x) := by
    simp only [wordSize]; exact Nat.le_mul_of_pos_right _ (by wr_omega)
  refine ⟨by simp only [wordConst] at hc; wr_omega, by wr_omega, ?_⟩
  exact lt_of_le_of_lt (P.need_le hT) (by wr_omega)

end Par

/-- **The main theorem in the form of the model.** Let `Q` be a guest program with words of
`w'` bits, `h` the limb size, and `P = Par.ofGuest Q w' h` (wide values of `D = ⌈w' / h⌉` limbs).
Let `c ≥ P.wordConst a e` and `w = wordSize c (encode P.L P.h x)`, the word size of the model for the
host input. If the guest, on input `x` with words below `2 ^ w'` and the random bits
`wideBits w w' h D ω`, runs to the output `y` with cost `k`, and `k + y.length` is at most
`a * (x.length + 2) ^ e`, then the host program `P.prog Q` runs at word size `w` on the encoded
input to the encoded output, with cost at most `P.cost x.length y.length k`. -/
theorem wide_wordSize (Q : Program) {w' h a e c : ℕ} (hh : 1 ≤ h) (hw' : 1 ≤ w')
    {P : Par} (hP : P = Par.ofGuest Q w' h) (hc : P.wordConst a e ≤ c) {ω : ℕ → Bool}
    {x y : List ℕ} {k : ℕ} (hx : ∀ v ∈ x, v < 2 ^ w')
    (hrun : RunsTo w' Q x (wideBits (wordSize c (encode P.L P.h x)) w' P.h P.D ω) y k)
    (hT : k + y.length ≤ a * (x.length + 2) ^ e) :
    ∃ cost, RunsTo (wordSize c (encode P.L P.h x)) (P.prog Q) (encode P.L P.h x) ω
      (encode P.L P.h y) cost ∧ cost ≤ P.cost x.length y.length k := by
  subst hP
  obtain ⟨hL1, -, -⟩ := limbsFor_spec hh hw'
  obtain ⟨h2, hhL, hsp⟩ := Par.wordSize_ok _ hc hL1 hT
  exact wide_main _ (Par.ofGuest_sizeOk Q hh hw' h2 hhL) (Par.ofGuest_wordOk Q hh hw')
    (Par.ofGuest_fits Q w' h) hrun hx hsp

/-- **The main theorem in the form of the model, in probability.** With the sizes of
`wide_wordSize`: if the guest, with fair random bits, ends with an output in `Good` within
cost `k` except with probability at most `δ`, and `k + y.length ≤ a * (x.length + 2) ^ e` for
every `y` in `Good`, then the host, at word size `wordSize c` of its input and with fair random
bits, ends with the encoded output of some `y` in `Good` within cost
`P.cost x.length y.length k`, except with probability at most `δ`. -/
theorem wide_wordSize_prob (Q : Program) {w' h a e c : ℕ} (hh : 1 ≤ h) (hw' : 1 ≤ w')
    {P : Par} (hP : P = Par.ofGuest Q w' h) (hc : P.wordConst a e ≤ c)
    {x : List ℕ} (hx : ∀ v ∈ x, v < 2 ^ w') {Good : List ℕ → Prop} {k : ℕ} {δ : ENNReal}
    (hT : ∀ y, Good y → k + y.length ≤ a * (x.length + 2) ^ e)
    (hδ : coins {ω | ¬ ∃ y k', RunsTo w' Q x ω y k' ∧ Good y ∧ k' ≤ k} ≤ δ) :
    coins {ω | ¬ ∃ y cost, RunsTo (wordSize c (encode P.L P.h x)) (P.prog Q)
      (encode P.L P.h x) ω (encode P.L P.h y) cost ∧ Good y ∧
      cost ≤ P.cost x.length y.length k} ≤ δ := by
  subst hP
  obtain ⟨hL1, -, -⟩ := limbsFor_spec hh hw'
  -- the sizes that do not depend on the run, from the bound with `k = l = 0`
  obtain ⟨h2, hhL, -⟩ := Par.wordSize_ok _ hc hL1 (x := x) (l := 0) (k := 0) (by wr_omega)
  exact wide_prob _ (Par.ofGuest_sizeOk Q hh hw' h2 hhL) (Par.ofGuest_wordOk Q hh hw')
    (Par.ofGuest_fits Q w' h) hx (fun y hy => (Par.wordSize_ok _ hc hL1 (hT y hy)).2.2) hδ

end WordRAM.Wide
