module

public import WordRAM.Sep.ExecLoop

/-!
# Counter loops with temporary registers

A register that the body of a counter loop sets before it reads it (a temporary, such as `s` in
`for i in 0 .. k { s := mem[a + i]; mem[b + i] := s }`) has, at the top of turn `i`, the value
of the last turn. An invariant `J : ℕ → SInv` must give that value as a function of `i`, which
is often awkward. The rules here take an invariant `J : ℕ → β → SInv` with a second index `b`:
the value of the temporaries, chosen anew at each turn. They are the rules `SE.for_seq` and
`SE.for_` of `WordRAM/Sep/ExecLoop.lean`, with the invariant `⨆ b, J i b` at counter `i`. As
there, the forms `…_words` evaluate the bound with word facts (`EvalsToW`), and the tactics use
them.
-/

@[expose] public section

open WordRAM.Sep

namespace WordRAM

namespace SE

variable {w : ℕ} {p : Program} {names : List String} {l : List ℕ} {c : ℤ} {Hs : List Assn}
  {Q : Outcome → Regs → Assn}

/-- The rule `Tri.forRange_words` for the invariant `⨆ b, J i b` at counter `i`. -/
theorem for_tri_any_words {β : Type*} (J : ℕ → β → SInv) {r : ℕ} {lo hi : Expr} {body : Stmt}
    {i₀ n : ℕ} {R : ℕ → Regs → Assn} (b₀ : β) (hw : 1 < 2 ^ w) (hn : n < 2 ^ w) (hi₀ : i₀ ≤ n)
    (hlo : EvalsTo w (argRegs l) Hs.prod lo i₀)
    (hr : ∀ i b, r < (J i b).regs.length) (hJr : ∀ i b, (J i b).regs.set r i = (J i b).regs)
    (hl : l.set r i₀ = (J i₀ b₀).regs) (hf : (J i₀ b₀).fact)
    (hent : $ c * Hs.prod ≤ $ (J i₀ b₀).credits * (J i₀ b₀).own.prod * Assn.gc)
    (hhi : ∀ i b, i₀ ≤ i → i ≤ n → (J i b).fact →
      EvalsToW w (argRegs (J i b).regs) (J i b).own.prod hi n)
    (hbody : ∀ i b, i₀ ≤ i → i < n → (J i b).fact →
      SE w p names (J i b).regs (J i b).credits (J i b).own body
        (outcomePost (fun ρ => ⨆ b', ((J (i + 1) b').setReg r i).assn ρ) R)) :
    Tri w p (fun ρ => ⌜ρ = argRegs l⌝ * $ ((forUpCost hi i₀ n + lo.size + 2 : ℕ) : ℤ) *
        ($ c * Hs.prod))
      (forRange r lo hi body)
      (outcomePost (fun ρ => ⌜ρ r = n⌝ * ((⨆ b, (J n b).assn ρ) * Assn.gc)) R) := by
  have hrl : r < l.length := by
    have := hr i₀ b₀; rw [← hl, List.length_set] at this; exact this
  refine Tri.forRange_words (fun i ρ => (⨆ b, (J i b).assn ρ) * Assn.gc) hw hn hi₀ ?_ ?_ ?_ ?_
  · exact hlo.of_le (le_of_le_of_eq (Assn.mul_le_mul_of_le le_top le_rfl) (mul_comm _ _))
  · rw [argRegs_set hrl, hl]
    exact le_trans hent (Assn.mul_le_mul_of_le
      (Assn.le_iSup_of b₀ (SInv.assn_self _ hf)) le_rfl)
  · -- the bound: the heap gives the invariant at some `b`, whose registers are `ρ`
    intro i ρ h₁ h₂ _ st h c hst hws hx hok hin
    rw [Assn.iSup_mul, Assn.iSup_mul, Assn.iSup_apply] at hx
    obtain ⟨b, hb⟩ := hx
    have hρ : ρ = argRegs (J i b).regs ∧ (J i b).fact := by
      obtain ⟨g₁, -, c₁, -, -, -, -, hI, -⟩ := hb
      obtain ⟨g₂, -, c₂, -, -, -, -, hA, -⟩ := hI
      exact (SInv.assn_apply.mp hA).1
    obtain ⟨rfl, hfa⟩ := hρ
    exact (hhi i b h₁ h₂ hfa).of_le (H' := (J i b).assn (argRegs (J i b).regs) * Assn.gc)
      (le_trans (Assn.mul_le_mul_of_le SInv.assn_le_own le_rfl)
        (by rw [mul_assoc, Assn.top_mul_gc])) st h c hst hws hb hok hin
  · intro i h₁ h₂
    refine Tri.mono_pre (P := fun ρ => ⨆ b, ⌜(J i b).fact⌝ *
        ((⌜ρ = argRegs (J i b).regs⌝ * $ (J i b).credits * (J i b).own.prod) * Assn.gc))
      (Tri.exists_pre fun b => Tri.pure_pre fun hfa => Tri.gc_pre
        ((hbody i b h₁ h₂ hfa).tri.mono_post fun o ρ => ?_)) fun ρ => ?_
    · cases o with
      | returned u => exact le_rfl
      | normal =>
        intro h c hx
        simp only [outcomePost_normal, Assn.iSup_apply, SInv.setReg, SInv.assn_apply] at hx
        obtain ⟨b', ⟨rfl, hfa⟩, hH⟩ := hx
        have hr' := hr (i + 1) b'
        refine Assn.pure_mul_apply.mpr ⟨?_, Assn.le_mul_gc _ h c ?_⟩
        · simp [argRegs, List.getD_eq_getElem?_getD, hr']
        · refine (Assn.iSup_apply _ _ _).mpr ⟨b', ?_⟩
          rw [argRegs_set (by simpa using hr'), List.set_set, hJr, SInv.assn_apply]
          exact ⟨⟨rfl, hfa⟩, hH⟩
    · rw [Assn.iSup_mul, Assn.mul_iSup]
      exact iSup_le fun b => Assn.le_iSup_of b (SInv.assn_gc_le _ _ ρ)

/-- `SE.for_tri_any_words` with a bound that has its value in every state. -/
theorem for_tri_any {β : Type*} (J : ℕ → β → SInv) {r : ℕ} {lo hi : Expr} {body : Stmt}
    {i₀ n : ℕ} {R : ℕ → Regs → Assn} (b₀ : β) (hw : 1 < 2 ^ w) (hn : n < 2 ^ w) (hi₀ : i₀ ≤ n)
    (hlo : EvalsTo w (argRegs l) Hs.prod lo i₀)
    (hr : ∀ i b, r < (J i b).regs.length) (hJr : ∀ i b, (J i b).regs.set r i = (J i b).regs)
    (hl : l.set r i₀ = (J i₀ b₀).regs) (hf : (J i₀ b₀).fact)
    (hent : $ c * Hs.prod ≤ $ (J i₀ b₀).credits * (J i₀ b₀).own.prod * Assn.gc)
    (hhi : ∀ i b, i₀ ≤ i → i ≤ n → (J i b).fact →
      EvalsTo w (argRegs (J i b).regs) (J i b).own.prod hi n)
    (hbody : ∀ i b, i₀ ≤ i → i < n → (J i b).fact →
      SE w p names (J i b).regs (J i b).credits (J i b).own body
        (outcomePost (fun ρ => ⨆ b', ((J (i + 1) b').setReg r i).assn ρ) R)) :
    Tri w p (fun ρ => ⌜ρ = argRegs l⌝ * $ ((forUpCost hi i₀ n + lo.size + 2 : ℕ) : ℤ) *
        ($ c * Hs.prod))
      (forRange r lo hi body)
      (outcomePost (fun ρ => ⌜ρ r = n⌝ * ((⨆ b, (J n b).assn ρ) * Assn.gc)) R) :=
  for_tri_any_words J b₀ hw hn hi₀ hlo hr hJr hl hf hent
    (fun i b h₁ h₂ hfa => (hhi i b h₁ h₂ hfa).words) hbody

/-- A counter loop first in a sequence, with temporaries: `SE.for_seq` with the invariant
`⨆ b, J i b`. The value `b₀` at the entry is found by matching the registers. -/
theorem for_seq_any_words {β : Type*} (J : ℕ → β → SInv) {r : ℕ} {lo hi : Expr} {body t : Stmt}
    {i₀ n A B : ℕ} (b₀ : β) (hw : 1 < 2 ^ w) (hn : n < 2 ^ w) (hi₀ : i₀ ≤ n)
    (hlo : EvalsTo w (argRegs l) Hs.prod lo i₀)
    (hA : hi.size + 8 = A) (hB : hi.size + lo.size + 6 = B)
    (hr : ∀ i b, r < (J i b).regs.length) (hJr : ∀ i b, (J i b).regs.set r i = (J i b).regs)
    (hl : l.set r i₀ = (J i₀ b₀).regs) (hf : (J i₀ b₀).fact)
    (hent : $ (c - (((n - i₀) * A + B : ℕ) : ℤ)) * Hs.prod ≤
      $ (J i₀ b₀).credits * (J i₀ b₀).own.prod * Assn.gc)
    (hhi : ∀ i b, i₀ ≤ i → i ≤ n → (J i b).fact →
      EvalsToW w (argRegs (J i b).regs) (J i b).own.prod hi n)
    (hbody : ∀ i b, i₀ ≤ i → i < n → (J i b).fact →
      SE w p names (J i b).regs (J i b).credits (J i b).own body
        (outcomePost (fun ρ => ⨆ b', ((J (i + 1) b').setReg r i).assn ρ)
          fun u => Q (.returned u)))
    (hexit : ∀ b, (J n b).fact → SE w p names (J n b).regs (J n b).credits (J n b).own t Q) :
    SE w p names l c Hs (.seq (forRange r lo hi body) t) Q := by
  have hK : forUpCost hi i₀ n + lo.size + 3 = (n - i₀) * A + B := by
    subst hA hB; unfold forUpCost; ring
  have h₁ := for_tri_any_words (names := names) (c := c - (((n - i₀) * A + B : ℕ) : ℤ)) J b₀ hw hn
    hi₀ hlo hr hJr hl hf hent hhi hbody
  refine (Tri.seq (Q := Q) h₁ ?_ fun u ρ => Assn.le_mul_gc _).mono_pre fun ρ => le_of_eq ?_
  · refine Tri.mono_pre (P := fun ρ => ⨆ b, ⌜(J n b).fact⌝ *
      ((⌜ρ = argRegs (J n b).regs⌝ * $ (J n b).credits * (J n b).own.prod) * Assn.gc))
      (Tri.exists_pre fun b => Tri.pure_pre fun hfa => Tri.gc_pre (hexit b hfa)) fun ρ => ?_
    rw [outcomePost_normal, Assn.iSup_mul, Assn.mul_iSup]
    exact iSup_le fun b => Assn.le_iSup_of b (SInv.assn_gc_le _ _ ρ)
  · rw [Assn.pre_credits, Assn.pre_pay _ _ c 1, ← hK,
      show ((forUpCost hi i₀ n + lo.size + 2 : ℕ) : ℤ) +
        (c - ((forUpCost hi i₀ n + lo.size + 3 : ℕ) : ℤ)) = c - 1 by push_cast; ring]

/-- `SE.for_seq_any_words` with a bound that has its value in every state. -/
theorem for_seq_any {β : Type*} (J : ℕ → β → SInv) {r : ℕ} {lo hi : Expr} {body t : Stmt}
    {i₀ n A B : ℕ} (b₀ : β) (hw : 1 < 2 ^ w) (hn : n < 2 ^ w) (hi₀ : i₀ ≤ n)
    (hlo : EvalsTo w (argRegs l) Hs.prod lo i₀)
    (hA : hi.size + 8 = A) (hB : hi.size + lo.size + 6 = B)
    (hr : ∀ i b, r < (J i b).regs.length) (hJr : ∀ i b, (J i b).regs.set r i = (J i b).regs)
    (hl : l.set r i₀ = (J i₀ b₀).regs) (hf : (J i₀ b₀).fact)
    (hent : $ (c - (((n - i₀) * A + B : ℕ) : ℤ)) * Hs.prod ≤
      $ (J i₀ b₀).credits * (J i₀ b₀).own.prod * Assn.gc)
    (hhi : ∀ i b, i₀ ≤ i → i ≤ n → (J i b).fact →
      EvalsTo w (argRegs (J i b).regs) (J i b).own.prod hi n)
    (hbody : ∀ i b, i₀ ≤ i → i < n → (J i b).fact →
      SE w p names (J i b).regs (J i b).credits (J i b).own body
        (outcomePost (fun ρ => ⨆ b', ((J (i + 1) b').setReg r i).assn ρ)
          fun u => Q (.returned u)))
    (hexit : ∀ b, (J n b).fact → SE w p names (J n b).regs (J n b).credits (J n b).own t Q) :
    SE w p names l c Hs (.seq (forRange r lo hi body) t) Q :=
  for_seq_any_words J b₀ hw hn hi₀ hlo hA hB hr hJr hl hf hent
    (fun i b h₁ h₂ hfa => (hhi i b h₁ h₂ hfa).words) hbody hexit

/-- A counter loop alone, with temporaries: `SE.for_` with the invariant `⨆ b, J i b`. -/
theorem for_any_words {β : Type*} (J : ℕ → β → SInv) {r : ℕ} {lo hi : Expr} {body : Stmt}
    {i₀ n A B : ℕ} (b₀ : β) (hw : 1 < 2 ^ w) (hn : n < 2 ^ w) (hi₀ : i₀ ≤ n)
    (hlo : EvalsTo w (argRegs l) Hs.prod lo i₀)
    (hA : hi.size + 8 = A) (hB : hi.size + lo.size + 5 = B)
    (hr : ∀ i b, r < (J i b).regs.length) (hJr : ∀ i b, (J i b).regs.set r i = (J i b).regs)
    (hl : l.set r i₀ = (J i₀ b₀).regs) (hf : (J i₀ b₀).fact)
    (hent : $ (c - (((n - i₀) * A + B : ℕ) : ℤ)) * Hs.prod ≤
      $ (J i₀ b₀).credits * (J i₀ b₀).own.prod * Assn.gc)
    (hhi : ∀ i b, i₀ ≤ i → i ≤ n → (J i b).fact →
      EvalsToW w (argRegs (J i b).regs) (J i b).own.prod hi n)
    (hbody : ∀ i b, i₀ ≤ i → i < n → (J i b).fact →
      SE w p names (J i b).regs (J i b).credits (J i b).own body
        (outcomePost (fun ρ => ⨆ b', ((J (i + 1) b').setReg r i).assn ρ)
          fun u => Q (.returned u)))
    (hexit : ∀ b, (J n b).fact → $ (J n b).credits * (J n b).own.prod ≤
      Q .normal (argRegs (J n b).regs) * Assn.gc) :
    SE w p names l c Hs (forRange r lo hi body) Q := by
  have hK : forUpCost hi i₀ n + lo.size + 2 = (n - i₀) * A + B := by
    subst hA hB; unfold forUpCost; ring
  have h₁ := for_tri_any_words (names := names) (c := c - (((n - i₀) * A + B : ℕ) : ℤ)) J b₀ hw hn
    hi₀ hlo hr hJr hl hf hent hhi hbody
  refine h₁.conseq (fun ρ => le_of_eq_of_le ?_ (Assn.le_mul_gc _)) fun o ρ => ?_
  · rw [Assn.pre_credits, hK]
    congr 3
    ring
  · cases o with
    | returned u => exact Assn.le_mul_gc _
    | normal =>
      intro h c hx
      obtain ⟨hρ, hx⟩ := Assn.pure_mul_apply.mp hx
      obtain ⟨h₁, h₂, c₁, c₂, hd, rfl, rfl, hA, hg⟩ := hx
      obtain ⟨b, hb⟩ := (Assn.iSup_apply _ _ _).mp hA
      obtain ⟨⟨rfl, hfa⟩, hH⟩ := SInv.assn_apply.mp hb
      rw [← Assn.mul_gc_mul_gc]
      exact Assn.mul_intro hd (hexit b hfa h₁ c₁ (Assn.credits_mul_apply.mpr hH)) hg

/-- `SE.for_any_words` with a bound that has its value in every state. -/
theorem for_any {β : Type*} (J : ℕ → β → SInv) {r : ℕ} {lo hi : Expr} {body : Stmt}
    {i₀ n A B : ℕ} (b₀ : β) (hw : 1 < 2 ^ w) (hn : n < 2 ^ w) (hi₀ : i₀ ≤ n)
    (hlo : EvalsTo w (argRegs l) Hs.prod lo i₀)
    (hA : hi.size + 8 = A) (hB : hi.size + lo.size + 5 = B)
    (hr : ∀ i b, r < (J i b).regs.length) (hJr : ∀ i b, (J i b).regs.set r i = (J i b).regs)
    (hl : l.set r i₀ = (J i₀ b₀).regs) (hf : (J i₀ b₀).fact)
    (hent : $ (c - (((n - i₀) * A + B : ℕ) : ℤ)) * Hs.prod ≤
      $ (J i₀ b₀).credits * (J i₀ b₀).own.prod * Assn.gc)
    (hhi : ∀ i b, i₀ ≤ i → i ≤ n → (J i b).fact →
      EvalsTo w (argRegs (J i b).regs) (J i b).own.prod hi n)
    (hbody : ∀ i b, i₀ ≤ i → i < n → (J i b).fact →
      SE w p names (J i b).regs (J i b).credits (J i b).own body
        (outcomePost (fun ρ => ⨆ b', ((J (i + 1) b').setReg r i).assn ρ)
          fun u => Q (.returned u)))
    (hexit : ∀ b, (J n b).fact → $ (J n b).credits * (J n b).own.prod ≤
      Q .normal (argRegs (J n b).regs) * Assn.gc) :
    SE w p names l c Hs (forRange r lo hi body) Q :=
  for_any_words J b₀ hw hn hi₀ hlo hA hB hr hJr hl hf hent
    (fun i b h₁ h₂ hfa => (hhi i b h₁ h₂ hfa).words) hbody hexit


end SE

end WordRAM
