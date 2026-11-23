module

public import WordRAM.Sep.Exec

/-!
# Loops in the judgment of the symbolic executor

The loop rules of `WordRAM/Sep/Rules.lean` and `WordRAM/Sep/Layout.lean` in the form that the
tactics apply. An invariant is a function `I : α → SInv` from an index to a state (registers,
a fact, credits, owned atoms).

* `SE.while_seq`, `SE.while_`: a `while` loop with a measure `μ : α → ℕ` that decreases at each
  turn. The body at index `a` must end in `loopPost μ I a Q`: the invariant at some index of
  smaller measure, or a return.
* `SE.for_seq`, `SE.for_`: a counter loop `forRange`, with the counter as the index. The steps
  of the loop itself are paid at entry, so the invariant pays only for the bodies and the rest.

The tactics use the forms `…_words`, where the test of a `while` loop and the bound of a counter
loop are evaluated in the states of the triple (`EvalsToW`): there the registers and the atoms
of the invariant give their word facts (`EvalsToW.of_regs`), as for a statement. The forms
without `_words` follow from them.
-/

@[expose] public section

open WordRAM.Sep

namespace WordRAM

namespace SE

variable {w : ℕ} {p : Program} {names : List String} {l : List ℕ} {c : ℤ} {Hs : List Assn}
  {s : Stmt} {Q : Outcome → Regs → Assn}

/-! ### Loops -/

/-- The post of a loop body at index `a`: a normal end gives the invariant at an index of
smaller measure; a return gives the post `Q` of the procedure. -/
def loopPost {α : Type*} (μ : α → ℕ) (I : α → SInv) (a : α) (Q : Outcome → Regs → Assn) :
    Outcome → Regs → Assn :=
  outcomePost (fun ρ => ⨆ b, ⌜μ b < μ a⌝ * (I b).assn ρ) fun u => Q (.returned u)

theorem SInv.assn_le_own {I : SInv} {ρ : Regs} : I.assn ρ ≤ I.own.prod * ⊤ := by
  intro h c hx
  rw [SInv.assn_apply] at hx
  rw [mul_comm]
  exact (Assn.credits_mul_apply (z := I.credits)).mpr hx.2 |> fun h' =>
    Assn.mul_le_mul_of_le le_top le_rfl _ _ h'

/-- The loop rule for invariants of the form `SInv`: for each index, the test has a value; on a
nonzero value the body gives the invariant at a smaller measure; on zero what is left gives
`R .normal`. The test is evaluated with word facts (`EvalsToW`). -/
theorem while_core_words {α : Type*} (μ : α → ℕ) (I : α → SInv) {e : Expr} {body : Stmt}
    {R : Outcome → Regs → Assn}
    (hstep : ∀ a, (I a).fact → ∃ v, EvalsToW w (argRegs (I a).regs) (I a).own.prod e v ∧
      (v ≠ 0 → SE w p names (I a).regs ((I a).credits - ((e.size + 1 : ℕ) : ℤ)) (I a).own body
        (loopPost μ I a R)) ∧
      (v = 0 → $ ((I a).credits - ((e.size + 1 : ℕ) : ℤ)) * (I a).own.prod ≤
        R .normal (argRegs (I a).regs) * Assn.gc)) :
    Tri w p (fun ρ => ⨆ a, (I a).assn ρ) (.loop e body) R := by
  refine Tri.loop_words μ (fun a => (I a).assn) fun a ρ => ?_
  by_cases hρ : ρ = argRegs (I a).regs ∧ (I a).fact
  · obtain ⟨rfl, hfa⟩ := hρ
    obtain ⟨v, hev, hnz, hz⟩ := hstep a hfa
    refine ⟨v, hev.of_le SInv.assn_le_own, fun hv => ?_, fun hv => ?_⟩
    · intro h c hx
      rw [Assn.credits_mul_apply, SInv.assn_apply] at hx
      refine hz hv h c (Assn.credits_mul_apply.mpr ?_)
      convert hx.2 using 1; push_cast; ring
    · refine (hnz hv).tri.mono_pre fun ρ' h c hx => ?_
      rw [mul_assoc, Assn.pure_mul_apply, Assn.credits_mul_apply, SInv.assn_apply] at hx
      refine Assn.pre_apply.mpr ⟨hx.1, ?_⟩
      convert hx.2.2 using 1; push_cast; ring
  · refine ⟨0, ?_, fun _ h c hx => ?_, fun h => absurd rfl h⟩
    · intro st h c _ _ hx _ _
      obtain ⟨h₁, -, c₁, -, -, -, -, hI, -⟩ := hx
      exact absurd (SInv.assn_apply.mp hI).1 hρ
    · rw [Assn.credits_mul_apply, SInv.assn_apply] at hx
      exact absurd hx.1 hρ

/-- `SE.while_core_words` with a test that has its value in every state. -/
theorem while_core {α : Type*} (μ : α → ℕ) (I : α → SInv) {e : Expr} {body : Stmt}
    {R : Outcome → Regs → Assn}
    (hstep : ∀ a, (I a).fact → ∃ v, EvalsTo w (argRegs (I a).regs) (I a).own.prod e v ∧
      (v ≠ 0 → SE w p names (I a).regs ((I a).credits - ((e.size + 1 : ℕ) : ℤ)) (I a).own body
        (loopPost μ I a R)) ∧
      (v = 0 → $ ((I a).credits - ((e.size + 1 : ℕ) : ℤ)) * (I a).own.prod ≤
        R .normal (argRegs (I a).regs) * Assn.gc)) :
    Tri w p (fun ρ => ⨆ a, (I a).assn ρ) (.loop e body) R :=
  while_core_words μ I fun a hf => (hstep a hf).imp fun _ h => ⟨h.1.words, h.2⟩

/-- Entry into an invariant: the registers are those of index `a₀`, its fact holds, and the
atoms with the pool less `d` give its credits and atoms. -/
theorem entry_le {α : Type*} (I : α → SInv) (a₀ : α) (d : ℤ) (ρ : Regs)
    (hl : l = (I a₀).regs) (hf : (I a₀).fact)
    (hent : $ (c - d) * Hs.prod ≤ $ (I a₀).credits * (I a₀).own.prod * Assn.gc) :
    ⌜ρ = argRegs l⌝ * $ c * Hs.prod ≤ $ d * (⨆ a, (I a).assn ρ) * Assn.gc := by
  intro h c₀ hx
  obtain ⟨hρ, hH⟩ := Assn.pre_apply.mp hx
  have h₁ := hent h (c₀ - d) (Assn.credits_mul_apply.mpr (by convert hH using 1; ring))
  rw [mul_assoc, Assn.credits_mul_apply, Assn.iSup_mul, Assn.iSup_apply]
  refine ⟨a₀, ?_⟩
  simp only [SInv.assn]
  rw [mul_assoc, mul_assoc, Assn.pure_mul_apply]
  refine ⟨⟨hρ.trans (by rw [hl]), hf⟩, ?_⟩
  rwa [← mul_assoc]

/-- A `while` loop first in a sequence, with an invariant `I` indexed by `α` and a measure `μ`.
Entry: the state gives the invariant at some index `a₀`, with one credit for the sequence. Each
turn: the test has a value `v`; on `v ≠ 0` the body gives the invariant at a smaller measure
(`loopPost`); on `v = 0` the rest of the sequence runs from the invariant. The test is evaluated
with the word facts of the registers and of the atoms (`EvalsToW.of_regs`). -/
theorem while_seq_words {α : Type*} (μ : α → ℕ) (I : α → SInv) {e : Expr} {body t : Stmt} (a₀ : α)
    (hl : l = (I a₀).regs) (hf : (I a₀).fact)
    (hent : $ (c - 1) * Hs.prod ≤ $ (I a₀).credits * (I a₀).own.prod * Assn.gc)
    (hstep : ∀ a, (I a).fact → ∃ v, EvalsToW w (argRegs (I a).regs) (I a).own.prod e v ∧
      (v ≠ 0 → SE w p names (I a).regs ((I a).credits - ((e.size + 1 : ℕ) : ℤ)) (I a).own body
        (loopPost μ I a Q)) ∧
      (v = 0 → SE w p names (I a).regs ((I a).credits - ((e.size + 1 : ℕ) : ℤ)) (I a).own t Q)) :
    SE w p names l c Hs (.seq (.loop e body) t) Q := by
  set n : ℤ := ((e.size + 1 : ℕ) : ℤ)
  let N : Regs → Assn := fun ρ => ⨆ a, ⌜SE w p names (I a).regs ((I a).credits - n) (I a).own t Q⌝ *
    (⌜ρ = argRegs (I a).regs⌝ * $ ((I a).credits - n) * (I a).own.prod)
  have hloop : Tri w p (fun ρ => ⨆ a, (I a).assn ρ) (.loop e body)
      (outcomePost N fun u => Q (.returned u)) := by
    refine while_core_words (names := names) μ I fun a hfa => ?_
    obtain ⟨v, hev, hnz, hz⟩ := hstep a hfa
    refine ⟨v, hev, fun hv => ?_, fun hv => ?_⟩
    · exact hnz hv
    · refine le_trans ?_ (Assn.le_mul_gc _)
      exact Assn.le_iSup_of a (Assn.le_pure_mul (hz hv)
        (le_of_le_of_eq (Assn.le_pure_mul rfl le_rfl) (mul_assoc _ _ _).symm))
  have hexit : Tri w p N t Q :=
    Tri.exists_pre fun a => Tri.pure_pre fun hE => hE.tri
  refine (Tri.seq hloop hexit fun u ρ => Assn.le_mul_gc _).conseq (fun ρ => ?_)
    (fun _ _ => Assn.le_mul_gc _)
  exact entry_le I a₀ 1 ρ hl hf hent

/-- `SE.while_seq_words` with a test that has its value in every state. -/
theorem while_seq {α : Type*} (μ : α → ℕ) (I : α → SInv) {e : Expr} {body t : Stmt} (a₀ : α)
    (hl : l = (I a₀).regs) (hf : (I a₀).fact)
    (hent : $ (c - 1) * Hs.prod ≤ $ (I a₀).credits * (I a₀).own.prod * Assn.gc)
    (hstep : ∀ a, (I a).fact → ∃ v, EvalsTo w (argRegs (I a).regs) (I a).own.prod e v ∧
      (v ≠ 0 → SE w p names (I a).regs ((I a).credits - ((e.size + 1 : ℕ) : ℤ)) (I a).own body
        (loopPost μ I a Q)) ∧
      (v = 0 → SE w p names (I a).regs ((I a).credits - ((e.size + 1 : ℕ) : ℤ)) (I a).own t Q)) :
    SE w p names l c Hs (.seq (.loop e body) t) Q :=
  while_seq_words μ I a₀ hl hf hent fun a hf => (hstep a hf).imp fun _ h => ⟨h.1.words, h.2⟩

/-- A `while` loop alone, with word facts in the test. -/
theorem while_words {α : Type*} (μ : α → ℕ) (I : α → SInv) {e : Expr} {body : Stmt} (a₀ : α)
    (hl : l = (I a₀).regs) (hf : (I a₀).fact)
    (hent : $ c * Hs.prod ≤ $ (I a₀).credits * (I a₀).own.prod * Assn.gc)
    (hstep : ∀ a, (I a).fact → ∃ v, EvalsToW w (argRegs (I a).regs) (I a).own.prod e v ∧
      (v ≠ 0 → SE w p names (I a).regs ((I a).credits - ((e.size + 1 : ℕ) : ℤ)) (I a).own body
        (loopPost μ I a Q)) ∧
      (v = 0 → $ ((I a).credits - ((e.size + 1 : ℕ) : ℤ)) * (I a).own.prod ≤
        Q .normal (argRegs (I a).regs) * Assn.gc)) :
    SE w p names l c Hs (.loop e body) Q := by
  refine (while_core_words μ I hstep).conseq (fun ρ => ?_) (fun _ _ => Assn.le_mul_gc _)
  have := entry_le I a₀ 0 ρ hl hf (by rwa [sub_zero])
  rwa [Assn.credits_zero, one_mul] at this

/-- A `while` loop alone. -/
theorem while_ {α : Type*} (μ : α → ℕ) (I : α → SInv) {e : Expr} {body : Stmt} (a₀ : α)
    (hl : l = (I a₀).regs) (hf : (I a₀).fact)
    (hent : $ c * Hs.prod ≤ $ (I a₀).credits * (I a₀).own.prod * Assn.gc)
    (hstep : ∀ a, (I a).fact → ∃ v, EvalsTo w (argRegs (I a).regs) (I a).own.prod e v ∧
      (v ≠ 0 → SE w p names (I a).regs ((I a).credits - ((e.size + 1 : ℕ) : ℤ)) (I a).own body
        (loopPost μ I a Q)) ∧
      (v = 0 → $ ((I a).credits - ((e.size + 1 : ℕ) : ℤ)) * (I a).own.prod ≤
        Q .normal (argRegs (I a).regs) * Assn.gc)) :
    SE w p names l c Hs (.loop e body) Q :=
  while_words μ I a₀ hl hf hent fun a hf => (hstep a hf).imp fun _ h => ⟨h.1.words, h.2⟩


/-! ### Counter loops -/

theorem SInv.assn_self (I : SInv) (hf : I.fact) :
    $ I.credits * I.own.prod ≤ I.assn (argRegs I.regs) := by
  show _ ≤ ⌜argRegs I.regs = argRegs I.regs ∧ I.fact⌝ * $ I.credits * I.own.prod
  rw [mul_assoc]; exact Assn.le_pure_mul ⟨rfl, hf⟩ le_rfl

theorem SInv.assn_gc_le (I : SInv) (φ : Prop) (ρ : Regs) :
    ⌜φ⌝ * (I.assn ρ * Assn.gc) ≤
      ⌜I.fact⌝ * ((⌜ρ = argRegs I.regs⌝ * $ I.credits * I.own.prod) * Assn.gc) := by
  intro h c hx
  obtain ⟨-, hx⟩ := Assn.pure_mul_apply.mp hx
  obtain ⟨h₁, h₂, c₁, c₂, hd, rfl, rfl, hA, hg⟩ := hx
  rw [SInv.assn_apply] at hA
  exact Assn.pure_mul_apply.mpr ⟨hA.1.2, ⟨h₁, h₂, c₁, c₂, hd, rfl, rfl,
    Assn.pre_apply.mpr ⟨hA.1.1, hA.2⟩, hg⟩⟩

/-- The rule `Tri.forRange_words` for invariants of the form `SInv`. -/
theorem for_tri_words (J : ℕ → SInv) {r : ℕ} {lo hi : Expr} {body : Stmt} {i₀ n : ℕ}
    {R : ℕ → Regs → Assn} (hw : 1 < 2 ^ w) (hn : n < 2 ^ w) (hi₀ : i₀ ≤ n)
    (hlo : EvalsTo w (argRegs l) Hs.prod lo i₀)
    (hr : ∀ i, r < (J i).regs.length) (hJr : ∀ i, (J i).regs.set r i = (J i).regs)
    (hl : l.set r i₀ = (J i₀).regs) (hf : (J i₀).fact)
    (hent : $ c * Hs.prod ≤ $ (J i₀).credits * (J i₀).own.prod * Assn.gc)
    (hhi : ∀ i, i₀ ≤ i → i ≤ n → (J i).fact →
      EvalsToW w (argRegs (J i).regs) (J i).own.prod hi n)
    (hbody : ∀ i, i₀ ≤ i → i < n → (J i).fact →
      SE w p names (J i).regs (J i).credits (J i).own body
        (outcomePost ((J (i + 1)).setReg r i).assn R)) :
    Tri w p (fun ρ => ⌜ρ = argRegs l⌝ * $ ((forUpCost hi i₀ n + lo.size + 2 : ℕ) : ℤ) *
        ($ c * Hs.prod))
      (forRange r lo hi body) (outcomePost (fun ρ => ⌜ρ r = n⌝ * ((J n).assn ρ * Assn.gc)) R) := by
  have hrl : r < l.length := by
    have := hr i₀; rw [← hl, List.length_set] at this; exact this
  refine Tri.forRange_words (fun i ρ => (J i).assn ρ * Assn.gc) hw hn hi₀ ?_ ?_ ?_ ?_
  · exact hlo.of_le (le_of_le_of_eq (Assn.mul_le_mul_of_le le_top le_rfl) (mul_comm _ _))
  · rw [argRegs_set hrl, hl]
    exact le_trans hent (Assn.mul_le_mul_of_le (SInv.assn_self _ hf) le_rfl)
  · intro i ρ h₁ h₂ _
    by_cases hρ : ρ = argRegs (J i).regs ∧ (J i).fact
    · obtain ⟨rfl, hfa⟩ := hρ
      refine (hhi i h₁ h₂ hfa).of_le (le_trans (Assn.mul_le_mul_of_le SInv.assn_le_own le_rfl) ?_)
      rw [mul_assoc, Assn.top_mul_gc]
    · intro st h c _ _ hx _ _
      obtain ⟨h₁, -, c₁, -, -, -, -, hI, -⟩ := hx
      obtain ⟨h₂, -, c₂, -, -, -, -, hA, -⟩ := hI
      exact absurd (SInv.assn_apply.mp hA).1 hρ
  · intro i h₁ h₂
    refine Tri.mono_pre (Tri.pure_pre fun hfa => Tri.gc_pre ((hbody i h₁ h₂ hfa).tri.mono_post
      fun o ρ => ?_)) fun ρ => SInv.assn_gc_le _ _ ρ
    cases o with
    | returned u => exact le_rfl
    | normal =>
      intro h c hx
      simp only [outcomePost_normal, SInv.setReg, SInv.assn_apply] at hx ⊢
      obtain ⟨⟨rfl, hfa⟩, hH⟩ := hx
      have hr' := hr (i + 1)
      refine Assn.pure_mul_apply.mpr ⟨?_, Assn.le_mul_gc _ h c ?_⟩
      · simp [argRegs, List.getD_eq_getElem?_getD, hr']
      · rw [argRegs_set (by simpa using hr'), List.set_set, hJr, SInv.assn_apply]
        exact ⟨⟨rfl, hfa⟩, hH⟩

/-- `SE.for_tri_words` with a bound that has its value in every state. -/
theorem for_tri (J : ℕ → SInv) {r : ℕ} {lo hi : Expr} {body : Stmt} {i₀ n : ℕ}
    {R : ℕ → Regs → Assn} (hw : 1 < 2 ^ w) (hn : n < 2 ^ w) (hi₀ : i₀ ≤ n)
    (hlo : EvalsTo w (argRegs l) Hs.prod lo i₀)
    (hr : ∀ i, r < (J i).regs.length) (hJr : ∀ i, (J i).regs.set r i = (J i).regs)
    (hl : l.set r i₀ = (J i₀).regs) (hf : (J i₀).fact)
    (hent : $ c * Hs.prod ≤ $ (J i₀).credits * (J i₀).own.prod * Assn.gc)
    (hhi : ∀ i, i₀ ≤ i → i ≤ n → (J i).fact →
      EvalsTo w (argRegs (J i).regs) (J i).own.prod hi n)
    (hbody : ∀ i, i₀ ≤ i → i < n → (J i).fact →
      SE w p names (J i).regs (J i).credits (J i).own body
        (outcomePost ((J (i + 1)).setReg r i).assn R)) :
    Tri w p (fun ρ => ⌜ρ = argRegs l⌝ * $ ((forUpCost hi i₀ n + lo.size + 2 : ℕ) : ℤ) *
        ($ c * Hs.prod))
      (forRange r lo hi body) (outcomePost (fun ρ => ⌜ρ r = n⌝ * ((J n).assn ρ * Assn.gc)) R) :=
  for_tri_words J hw hn hi₀ hlo hr hJr hl hf hent (fun i h₁ h₂ hfa => (hhi i h₁ h₂ hfa).words) hbody

/-- A counter loop `for i in lo .. hi { body }` first in a sequence (the `forRange` of
`WordRAM/Logic.lean`), with the invariant `J i` at counter `i`. The counter goes from the value
`i₀` of `lo` to the value `n` of `hi`. The loop's own steps (tests, increments, the first
assignment) and the step of the sequence are `(n - i₀) * A + B` credits, taken at entry; the
invariant pays for the bodies and the rest. The body at `i` ends with the registers of `J (i + 1)`
except that the counter is still `i`. The bound is evaluated with the word facts of the registers
and of the atoms (`EvalsToW.of_regs`). -/
theorem for_seq_words (J : ℕ → SInv) {r : ℕ} {lo hi : Expr} {body t : Stmt} {i₀ n A B : ℕ}
    (hw : 1 < 2 ^ w) (hn : n < 2 ^ w) (hi₀ : i₀ ≤ n)
    (hlo : EvalsTo w (argRegs l) Hs.prod lo i₀)
    (hA : hi.size + 8 = A) (hB : hi.size + lo.size + 6 = B)
    (hr : ∀ i, r < (J i).regs.length) (hJr : ∀ i, (J i).regs.set r i = (J i).regs)
    (hl : l.set r i₀ = (J i₀).regs) (hf : (J i₀).fact)
    (hent : $ (c - (((n - i₀) * A + B : ℕ) : ℤ)) * Hs.prod ≤
      $ (J i₀).credits * (J i₀).own.prod * Assn.gc)
    (hhi : ∀ i, i₀ ≤ i → i ≤ n → (J i).fact →
      EvalsToW w (argRegs (J i).regs) (J i).own.prod hi n)
    (hbody : ∀ i, i₀ ≤ i → i < n → (J i).fact →
      SE w p names (J i).regs (J i).credits (J i).own body
        (outcomePost ((J (i + 1)).setReg r i).assn fun u => Q (.returned u)))
    (hexit : (J n).fact → SE w p names (J n).regs (J n).credits (J n).own t Q) :
    SE w p names l c Hs (.seq (forRange r lo hi body) t) Q := by
  have hK : forUpCost hi i₀ n + lo.size + 3 = (n - i₀) * A + B := by
    subst hA hB; unfold forUpCost; ring
  have h₁ := for_tri_words (names := names) (c := c - (((n - i₀) * A + B : ℕ) : ℤ)) J hw hn hi₀ hlo
    hr hJr hl hf hent hhi hbody
  refine (Tri.seq (Q := Q) h₁ ?_ fun u ρ => Assn.le_mul_gc _).mono_pre fun ρ => le_of_eq ?_
  · exact Tri.mono_pre (Tri.pure_pre fun hfa => Tri.gc_pre (hexit hfa)) fun ρ =>
      SInv.assn_gc_le _ _ ρ
  · rw [Assn.pre_credits, Assn.pre_pay _ _ c 1, ← hK,
      show ((forUpCost hi i₀ n + lo.size + 2 : ℕ) : ℤ) +
        (c - ((forUpCost hi i₀ n + lo.size + 3 : ℕ) : ℤ)) = c - 1 by push_cast; ring]

/-- `SE.for_seq_words` with a bound that has its value in every state. -/
theorem for_seq (J : ℕ → SInv) {r : ℕ} {lo hi : Expr} {body t : Stmt} {i₀ n A B : ℕ}
    (hw : 1 < 2 ^ w) (hn : n < 2 ^ w) (hi₀ : i₀ ≤ n)
    (hlo : EvalsTo w (argRegs l) Hs.prod lo i₀)
    (hA : hi.size + 8 = A) (hB : hi.size + lo.size + 6 = B)
    (hr : ∀ i, r < (J i).regs.length) (hJr : ∀ i, (J i).regs.set r i = (J i).regs)
    (hl : l.set r i₀ = (J i₀).regs) (hf : (J i₀).fact)
    (hent : $ (c - (((n - i₀) * A + B : ℕ) : ℤ)) * Hs.prod ≤
      $ (J i₀).credits * (J i₀).own.prod * Assn.gc)
    (hhi : ∀ i, i₀ ≤ i → i ≤ n → (J i).fact →
      EvalsTo w (argRegs (J i).regs) (J i).own.prod hi n)
    (hbody : ∀ i, i₀ ≤ i → i < n → (J i).fact →
      SE w p names (J i).regs (J i).credits (J i).own body
        (outcomePost ((J (i + 1)).setReg r i).assn fun u => Q (.returned u)))
    (hexit : (J n).fact → SE w p names (J n).regs (J n).credits (J n).own t Q) :
    SE w p names l c Hs (.seq (forRange r lo hi body) t) Q :=
  for_seq_words J hw hn hi₀ hlo hA hB hr hJr hl hf hent
    (fun i h₁ h₂ hfa => (hhi i h₁ h₂ hfa).words) hbody hexit

/-- A counter loop alone, with word facts in the bound. -/
theorem for_words (J : ℕ → SInv) {r : ℕ} {lo hi : Expr} {body : Stmt} {i₀ n A B : ℕ}
    (hw : 1 < 2 ^ w) (hn : n < 2 ^ w) (hi₀ : i₀ ≤ n)
    (hlo : EvalsTo w (argRegs l) Hs.prod lo i₀)
    (hA : hi.size + 8 = A) (hB : hi.size + lo.size + 5 = B)
    (hr : ∀ i, r < (J i).regs.length) (hJr : ∀ i, (J i).regs.set r i = (J i).regs)
    (hl : l.set r i₀ = (J i₀).regs) (hf : (J i₀).fact)
    (hent : $ (c - (((n - i₀) * A + B : ℕ) : ℤ)) * Hs.prod ≤
      $ (J i₀).credits * (J i₀).own.prod * Assn.gc)
    (hhi : ∀ i, i₀ ≤ i → i ≤ n → (J i).fact →
      EvalsToW w (argRegs (J i).regs) (J i).own.prod hi n)
    (hbody : ∀ i, i₀ ≤ i → i < n → (J i).fact →
      SE w p names (J i).regs (J i).credits (J i).own body
        (outcomePost ((J (i + 1)).setReg r i).assn fun u => Q (.returned u)))
    (hexit : (J n).fact → $ (J n).credits * (J n).own.prod ≤
      Q .normal (argRegs (J n).regs) * Assn.gc) :
    SE w p names l c Hs (forRange r lo hi body) Q := by
  have hK : forUpCost hi i₀ n + lo.size + 2 = (n - i₀) * A + B := by
    subst hA hB; unfold forUpCost; ring
  have h₁ := for_tri_words (names := names) (c := c - (((n - i₀) * A + B : ℕ) : ℤ)) J hw hn hi₀ hlo
    hr hJr hl hf hent hhi hbody
  refine h₁.conseq (fun ρ => le_of_eq_of_le ?_ (Assn.le_mul_gc _)) fun o ρ => ?_
  · rw [Assn.pre_credits, hK]
    congr 3
    ring
  · cases o with
    | returned u => exact Assn.le_mul_gc _
    | normal =>
      refine le_trans (SInv.assn_gc_le _ _ ρ) ?_
      rw [Assn.pure_mul_le]
      intro hfa h c hx
      obtain ⟨h₁, h₂, c₁, c₂, hd, rfl, rfl, hA, hg⟩ := hx
      rw [Assn.pre_apply] at hA
      obtain ⟨rfl, hA⟩ := hA
      rw [← Assn.mul_gc_mul_gc]
      exact Assn.mul_intro hd (hexit hfa h₁ c₁ (Assn.credits_mul_apply.mpr hA)) hg

/-- A counter loop alone. -/
theorem for_ (J : ℕ → SInv) {r : ℕ} {lo hi : Expr} {body : Stmt} {i₀ n A B : ℕ}
    (hw : 1 < 2 ^ w) (hn : n < 2 ^ w) (hi₀ : i₀ ≤ n)
    (hlo : EvalsTo w (argRegs l) Hs.prod lo i₀)
    (hA : hi.size + 8 = A) (hB : hi.size + lo.size + 5 = B)
    (hr : ∀ i, r < (J i).regs.length) (hJr : ∀ i, (J i).regs.set r i = (J i).regs)
    (hl : l.set r i₀ = (J i₀).regs) (hf : (J i₀).fact)
    (hent : $ (c - (((n - i₀) * A + B : ℕ) : ℤ)) * Hs.prod ≤
      $ (J i₀).credits * (J i₀).own.prod * Assn.gc)
    (hhi : ∀ i, i₀ ≤ i → i ≤ n → (J i).fact →
      EvalsTo w (argRegs (J i).regs) (J i).own.prod hi n)
    (hbody : ∀ i, i₀ ≤ i → i < n → (J i).fact →
      SE w p names (J i).regs (J i).credits (J i).own body
        (outcomePost ((J (i + 1)).setReg r i).assn fun u => Q (.returned u)))
    (hexit : (J n).fact → $ (J n).credits * (J n).own.prod ≤
      Q .normal (argRegs (J n).regs) * Assn.gc) :
    SE w p names l c Hs (forRange r lo hi body) Q :=
  for_words J hw hn hi₀ hlo hA hB hr hJr hl hf hent
    (fun i h₁ h₂ hfa => (hhi i h₁ h₂ hfa).words) hbody hexit


end SE

end WordRAM
