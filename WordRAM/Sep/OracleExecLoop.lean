module

public import WordRAM.Sep.OracleExec

/-!
# Loop rules for the oracle symbolic executor (`OSE`)

Mirrors `WordRAM/Sep/ExecLoop.lean` and `WordRAM/Sep/ExecLoopAny.lean` for `OSE` and `OSInv σ`:

* `OSE.while_seq_words`, `OSE.while_words`: `while` loops with invariant `I : α → OSInv σ` and
  measure `μ : α → ℕ`.
* `OSE.for_seq_words`, `OSE.for_words`: counter loops `forRange` with invariant `J : ℕ → OSInv σ`.
* `OSE.for_seq_any_words`, `OSE.for_any_words`: counter loops with temporaries `J : ℕ → β → OSInv σ`.
-/

@[expose] public section

open WordRAM.Sep

namespace WordRAM

namespace OSE

variable {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program} {names : List String}
  {l : List ℕ} {ds : σ} {c : ℤ} {Hs : List Assn} {s : Stmt} {Q : Outcome → Regs → σ → Assn}

/-! ### `while` loops -/

/-- The postcondition of a loop body at index `a`. -/
def loopPost {α : Type*} (μ : α → ℕ) (I : α → OSInv σ) (a : α)
    (Q : Outcome → Regs → σ → Assn) : Outcome → Regs → σ → Assn :=
  outcomePostO (fun ρ ds' => ⨆ b, ⌜μ b < μ a⌝ * (I b).assn ρ ds') fun u => Q (.returned u)

theorem OSInv.assn_le_own {I : OSInv σ} {ρ : Regs} {ds' : σ} : I.assn ρ ds' ≤ I.own.prod * ⊤ := by
  intro h c hx
  rw [OSInv.assn_apply] at hx
  rw [mul_comm]
  exact (Assn.credits_mul_apply (z := I.credits)).mpr hx.2 |> fun h' =>
    Assn.mul_le_mul_of_le le_top le_rfl _ _ h'

theorem while_core_words {α : Type*} (μ : α → ℕ) (I : α → OSInv σ) {e : Expr} {body : Stmt}
    {R : Outcome → Regs → σ → Assn}
    (hstep : ∀ a, (I a).fact → ∃ v, EvalsToOW O.isPriv w (argRegs (I a).regs) (I a).own.prod e v ∧
      (v ≠ 0 → OSE O w p names (I a).regs (I a).oracle ((I a).credits - ((e.size + 1 : ℕ) : ℤ))
        (I a).own body (loopPost μ I a R)) ∧
      (v = 0 → $ ((I a).credits - ((e.size + 1 : ℕ) : ℤ)) * (I a).own.prod ≤
        R .normal (argRegs (I a).regs) (I a).oracle * Assn.gc)) :
    OTri O w p (fun ρ ds' => ⨆ a, (I a).assn ρ ds') (.loop e body) R := by
  refine OTri.loop_words μ (fun a => (I a).assn) fun a ρ ds' => ?_
  by_cases hρ : (ρ = argRegs (I a).regs ∧ ds' = (I a).oracle) ∧ (I a).fact
  · obtain ⟨⟨rfl, rfl⟩, hfa⟩ := hρ
    obtain ⟨v, hev, hnz, hz⟩ := hstep a hfa
    refine ⟨v, hev.of_le OSInv.assn_le_own, fun hv => ?_, fun hv => ?_⟩
    · intro h c hx
      rw [Assn.credits_mul_apply, OSInv.assn_apply] at hx
      refine hz hv h c (Assn.credits_mul_apply.mpr ?_)
      convert hx.2 using 1; push_cast; ring
    · refine (hnz hv).tri.mono_pre fun ρ' ds₁ h c hx => ?_
      rw [mul_assoc, Assn.pure_mul_apply, Assn.credits_mul_apply, OSInv.assn_apply] at hx
      refine Assn.preO_apply.mpr ⟨hx.1, ?_⟩
      convert hx.2.2 using 1; push_cast; ring
  · refine ⟨0, ?_, fun _ h c hx => ?_, fun h => absurd rfl h⟩
    · intro st h c _ _ hx _ _
      obtain ⟨h₁, -, c₁, -, -, -, -, hI, -⟩ := hx
      exact absurd (OSInv.assn_apply.mp hI).1 hρ
    · rw [Assn.credits_mul_apply, OSInv.assn_apply] at hx
      exact absurd hx.1 hρ

theorem entry_le {α : Type*} (I : α → OSInv σ) (a₀ : α) (d : ℤ) (ρ : Regs) (ds' : σ)
    (hl : l = (I a₀).regs) (hds : ds = (I a₀).oracle) (hf : (I a₀).fact)
    (hent : $ (c - d) * Hs.prod ≤ $ (I a₀).credits * (I a₀).own.prod * Assn.gc) :
    ⌜ρ = argRegs l ∧ ds' = ds⌝ * $ c * Hs.prod ≤ $ d * (⨆ a, (I a).assn ρ ds') * Assn.gc := by
  intro h c₀ hx
  obtain ⟨⟨hρ, hds'⟩, hH⟩ := Assn.preO_apply.mp hx
  have h₁ := hent h (c₀ - d) (Assn.credits_mul_apply.mpr (by convert hH using 1; ring))
  rw [mul_assoc, Assn.credits_mul_apply, Assn.iSup_mul, Assn.iSup_apply]
  refine ⟨a₀, ?_⟩
  simp only [OSInv.assn]
  rw [mul_assoc, mul_assoc, Assn.pure_mul_apply]
  refine ⟨⟨⟨hρ.trans (by rw [hl]), hds'.trans hds⟩, hf⟩, ?_⟩
  rwa [← mul_assoc]

theorem while_seq_words {α : Type*} (μ : α → ℕ) (I : α → OSInv σ) {e : Expr} {body t : Stmt}
    (a₀ : α) (hl : l = (I a₀).regs) (hds : ds = (I a₀).oracle) (hf : (I a₀).fact)
    (hent : $ (c - 1) * Hs.prod ≤ $ (I a₀).credits * (I a₀).own.prod * Assn.gc)
    (hstep : ∀ a, (I a).fact → ∃ v, EvalsToOW O.isPriv w (argRegs (I a).regs) (I a).own.prod e v ∧
      (v ≠ 0 → OSE O w p names (I a).regs (I a).oracle ((I a).credits - ((e.size + 1 : ℕ) : ℤ))
        (I a).own body (loopPost μ I a Q)) ∧
      (v = 0 → OSE O w p names (I a).regs (I a).oracle ((I a).credits - ((e.size + 1 : ℕ) : ℤ))
        (I a).own t Q)) :
    OSE O w p names l ds c Hs (.seq (.loop e body) t) Q := by
  set n : ℤ := ((e.size + 1 : ℕ) : ℤ)
  let N : Regs → σ → Assn := fun ρ ds' =>
    ⨆ a, ⌜OSE O w p names (I a).regs (I a).oracle ((I a).credits - n) (I a).own t Q⌝ *
      (⌜ρ = argRegs (I a).regs ∧ ds' = (I a).oracle⌝ * $ ((I a).credits - n) * (I a).own.prod)
  have hloop : OTri O w p (fun ρ ds' => ⨆ a, (I a).assn ρ ds') (.loop e body)
      (outcomePostO N fun u => Q (.returned u)) := by
    refine while_core_words (names := names) μ I fun a hfa => ?_
    obtain ⟨v, hev, hnz, hz⟩ := hstep a hfa
    refine ⟨v, hev, fun hv => hnz hv, fun hv => ?_⟩
    refine le_trans ?_ (Assn.le_mul_gc _)
    exact Assn.le_iSup_of a (Assn.le_pure_mul (hz hv)
      (le_of_le_of_eq (Assn.le_pure_mul ⟨rfl, rfl⟩ le_rfl) (mul_assoc _ _ _).symm))
  have hexit : OTri O w p N t Q :=
    OTri.exists_pre fun a => OTri.pure_pre fun hE => hE.tri
  refine (OTri.seq hloop hexit fun _ _ _ => Assn.le_mul_gc _).conseq (fun ρ ds' => ?_)
    (fun _ _ _ => Assn.le_mul_gc _)
  exact entry_le I a₀ 1 ρ ds' hl hds hf hent

theorem while_words {α : Type*} (μ : α → ℕ) (I : α → OSInv σ) {e : Expr} {body : Stmt} (a₀ : α)
    (hl : l = (I a₀).regs) (hds : ds = (I a₀).oracle) (hf : (I a₀).fact)
    (hent : $ c * Hs.prod ≤ $ (I a₀).credits * (I a₀).own.prod * Assn.gc)
    (hstep : ∀ a, (I a).fact → ∃ v, EvalsToOW O.isPriv w (argRegs (I a).regs) (I a).own.prod e v ∧
      (v ≠ 0 → OSE O w p names (I a).regs (I a).oracle ((I a).credits - ((e.size + 1 : ℕ) : ℤ))
        (I a).own body (loopPost μ I a Q)) ∧
      (v = 0 → $ ((I a).credits - ((e.size + 1 : ℕ) : ℤ)) * (I a).own.prod ≤
        Q .normal (argRegs (I a).regs) (I a).oracle * Assn.gc)) :
    OSE O w p names l ds c Hs (.loop e body) Q := by
  refine (while_core_words μ I hstep).conseq (fun ρ ds' => ?_) (fun _ _ _ => Assn.le_mul_gc _)
  have := entry_le I a₀ 0 ρ ds' hl hds hf (by rwa [sub_zero])
  rwa [Assn.credits_zero, one_mul] at this

/-! ### Counter loops -/

theorem OSInv.assn_self (I : OSInv σ) (hf : I.fact) :
    $ I.credits * I.own.prod ≤ I.assn (argRegs I.regs) I.oracle := by
  show _ ≤ ⌜(argRegs I.regs = argRegs I.regs ∧ I.oracle = I.oracle) ∧ I.fact⌝ *
    $ I.credits * I.own.prod
  rw [mul_assoc]; exact Assn.le_pure_mul ⟨⟨rfl, rfl⟩, hf⟩ le_rfl

theorem OSInv.assn_gc_le (I : OSInv σ) (φ : Prop) (ρ : Regs) (ds' : σ) :
    ⌜φ⌝ * (I.assn ρ ds' * Assn.gc) ≤
      ⌜I.fact⌝ * ((⌜ρ = argRegs I.regs ∧ ds' = I.oracle⌝ * $ I.credits * I.own.prod) * Assn.gc) := by
  intro h c hx
  obtain ⟨-, hx⟩ := Assn.pure_mul_apply.mp hx
  obtain ⟨h₁, h₂, c₁, c₂, hd, rfl, rfl, hA, hg⟩ := hx
  rw [OSInv.assn_apply] at hA
  exact Assn.pure_mul_apply.mpr ⟨hA.1.2, ⟨h₁, h₂, c₁, c₂, hd, rfl, rfl,
    Assn.preO_apply.mpr ⟨hA.1.1, hA.2⟩, hg⟩⟩

theorem for_tri_words (J : ℕ → OSInv σ) {r : ℕ} {lo hi : Expr} {body : Stmt} {i₀ n : ℕ}
    {R : ℕ → Regs → σ → Assn} (hw : 1 < 2 ^ w) (hn : n < 2 ^ w) (hi₀ : i₀ ≤ n)
    (hlo : EvalsToO O.isPriv w (argRegs l) Hs.prod lo i₀)
    (hr : ∀ i, r < (J i).regs.length) (hJr : ∀ i, (J i).regs.set r i = (J i).regs)
    (hl : l.set r i₀ = (J i₀).regs) (hds : ds = (J i₀).oracle) (hf : (J i₀).fact)
    (hent : $ c * Hs.prod ≤ $ (J i₀).credits * (J i₀).own.prod * Assn.gc)
    (hhi : ∀ i, i₀ ≤ i → i ≤ n → (J i).fact →
      EvalsToOW O.isPriv w (argRegs (J i).regs) (J i).own.prod hi n)
    (hbody : ∀ i, i₀ ≤ i → i < n → (J i).fact →
      OSE O w p names (J i).regs (J i).oracle (J i).credits (J i).own body
        (outcomePostO ((J (i + 1)).setReg r i).assn R)) :
    OTri O w p (fun ρ ds' => ⌜ρ = argRegs l ∧ ds' = ds⌝ *
        $ ((forUpCost hi i₀ n + lo.size + 2 : ℕ) : ℤ) * ($ c * Hs.prod))
      (forRange r lo hi body)
      (outcomePostO (fun ρ ds' => ⌜ρ r = n⌝ * ((J n).assn ρ ds' * Assn.gc)) R) := by
  have hrl : r < l.length := by
    have := hr i₀; rw [← hl, List.length_set] at this; exact this
  refine OTri.forRange_words (fun i ρ ds' => (J i).assn ρ ds' * Assn.gc) hw hn hi₀ ?_ ?_ ?_ ?_
  · exact hlo.of_le (le_of_le_of_eq (Assn.mul_le_mul_of_le le_top le_rfl) (mul_comm _ _))
  · rw [argRegs_set hrl, hl, hds]
    exact le_trans hent (Assn.mul_le_mul_of_le (OSInv.assn_self _ hf) le_rfl)
  · intro i ρ ds' h₁ h₂ _
    by_cases hρ : (ρ = argRegs (J i).regs ∧ ds' = (J i).oracle) ∧ (J i).fact
    · obtain ⟨⟨rfl, rfl⟩, hfa⟩ := hρ
      refine (hhi i h₁ h₂ hfa).of_le
        (le_trans (Assn.mul_le_mul_of_le OSInv.assn_le_own le_rfl) ?_)
      rw [mul_assoc, Assn.top_mul_gc]
    · intro st h c _ _ hx _ _
      obtain ⟨h₁, -, c₁, -, -, -, -, hI, -⟩ := hx
      obtain ⟨h₂, -, c₂, -, -, -, -, hA, -⟩ := hI
      exact absurd (OSInv.assn_apply.mp hA).1 hρ
  · intro i h₁ h₂
    refine OTri.mono_pre (OTri.pure_pre fun hfa => OTri.gc_pre ((hbody i h₁ h₂ hfa).tri.mono_post
      fun o ρ ds' => ?_)) fun ρ ds' => OSInv.assn_gc_le _ _ ρ ds'
    cases o with
    | returned u => exact le_rfl
    | normal =>
      intro h c hx
      simp only [outcomePostO_normal, OSInv.setReg, OSInv.assn_apply] at hx ⊢
      obtain ⟨⟨⟨rfl, rfl⟩, hfa⟩, hH⟩ := hx
      have hr' := hr (i + 1)
      refine Assn.pure_mul_apply.mpr ⟨?_, Assn.le_mul_gc _ h c ?_⟩
      · simp [argRegs, List.getD_eq_getElem?_getD, hr']
      · rw [argRegs_set (by simpa using hr'), List.set_set, hJr, OSInv.assn_apply]
        exact ⟨⟨⟨rfl, rfl⟩, hfa⟩, hH⟩

theorem for_seq_words (J : ℕ → OSInv σ) {r : ℕ} {lo hi : Expr} {body t : Stmt} {i₀ n A B : ℕ}
    (hw : 1 < 2 ^ w) (hn : n < 2 ^ w) (hi₀ : i₀ ≤ n)
    (hlo : EvalsToO O.isPriv w (argRegs l) Hs.prod lo i₀)
    (hA : hi.size + 8 = A) (hB : hi.size + lo.size + 6 = B)
    (hr : ∀ i, r < (J i).regs.length) (hJr : ∀ i, (J i).regs.set r i = (J i).regs)
    (hl : l.set r i₀ = (J i₀).regs) (hds : ds = (J i₀).oracle) (hf : (J i₀).fact)
    (hent : $ (c - (((n - i₀) * A + B : ℕ) : ℤ)) * Hs.prod ≤
      $ (J i₀).credits * (J i₀).own.prod * Assn.gc)
    (hhi : ∀ i, i₀ ≤ i → i ≤ n → (J i).fact →
      EvalsToOW O.isPriv w (argRegs (J i).regs) (J i).own.prod hi n)
    (hbody : ∀ i, i₀ ≤ i → i < n → (J i).fact →
      OSE O w p names (J i).regs (J i).oracle (J i).credits (J i).own body
        (outcomePostO ((J (i + 1)).setReg r i).assn fun u => Q (.returned u)))
    (hexit : (J n).fact → OSE O w p names (J n).regs (J n).oracle (J n).credits (J n).own t Q) :
    OSE O w p names l ds c Hs (.seq (forRange r lo hi body) t) Q := by
  have hK : forUpCost hi i₀ n + lo.size + 3 = (n - i₀) * A + B := by
    subst hA hB; unfold forUpCost; ring
  have h₁ := for_tri_words (names := names) (c := c - (((n - i₀) * A + B : ℕ) : ℤ)) J hw hn hi₀ hlo
    hr hJr hl hds hf hent hhi hbody
  refine (OTri.seq (Q := Q) h₁ ?_ fun _ _ _ => Assn.le_mul_gc _).mono_pre fun ρ ds' => le_of_eq ?_
  · exact OTri.mono_pre (OTri.pure_pre fun hfa => OTri.gc_pre (hexit hfa))
      fun ρ ds' => OSInv.assn_gc_le _ _ ρ ds'
  · rw [Assn.preO_credits, Assn.preO_pay _ _ _ _ c 1, ← hK,
      show ((forUpCost hi i₀ n + lo.size + 2 : ℕ) : ℤ) +
        (c - ((forUpCost hi i₀ n + lo.size + 3 : ℕ) : ℤ)) = c - 1 by push_cast; ring]

theorem for_words (J : ℕ → OSInv σ) {r : ℕ} {lo hi : Expr} {body : Stmt} {i₀ n A B : ℕ}
    (hw : 1 < 2 ^ w) (hn : n < 2 ^ w) (hi₀ : i₀ ≤ n)
    (hlo : EvalsToO O.isPriv w (argRegs l) Hs.prod lo i₀)
    (hA : hi.size + 8 = A) (hB : hi.size + lo.size + 5 = B)
    (hr : ∀ i, r < (J i).regs.length) (hJr : ∀ i, (J i).regs.set r i = (J i).regs)
    (hl : l.set r i₀ = (J i₀).regs) (hds : ds = (J i₀).oracle) (hf : (J i₀).fact)
    (hent : $ (c - (((n - i₀) * A + B : ℕ) : ℤ)) * Hs.prod ≤
      $ (J i₀).credits * (J i₀).own.prod * Assn.gc)
    (hhi : ∀ i, i₀ ≤ i → i ≤ n → (J i).fact →
      EvalsToOW O.isPriv w (argRegs (J i).regs) (J i).own.prod hi n)
    (hbody : ∀ i, i₀ ≤ i → i < n → (J i).fact →
      OSE O w p names (J i).regs (J i).oracle (J i).credits (J i).own body
        (outcomePostO ((J (i + 1)).setReg r i).assn fun u => Q (.returned u)))
    (hexit : (J n).fact → $ (J n).credits * (J n).own.prod ≤
      Q .normal (argRegs (J n).regs) (J n).oracle * Assn.gc) :
    OSE O w p names l ds c Hs (forRange r lo hi body) Q := by
  have hK : forUpCost hi i₀ n + lo.size + 2 = (n - i₀) * A + B := by
    subst hA hB; unfold forUpCost; ring
  have h₁ := for_tri_words (names := names) (c := c - (((n - i₀) * A + B : ℕ) : ℤ)) J hw hn hi₀ hlo
    hr hJr hl hds hf hent hhi hbody
  refine h₁.conseq (fun ρ ds' => le_of_eq_of_le ?_ (Assn.le_mul_gc _)) fun o ρ ds' => ?_
  · rw [Assn.preO_credits, hK]; congr 3; ring
  · cases o with
    | returned u => exact Assn.le_mul_gc _
    | normal =>
      refine le_trans (OSInv.assn_gc_le _ _ ρ ds') ?_
      rw [Assn.pure_mul_le]
      intro hfa h c hx
      obtain ⟨h₁, h₂, c₁, c₂, hd, rfl, rfl, hA, hg⟩ := hx
      rw [Assn.preO_apply] at hA
      obtain ⟨⟨rfl, rfl⟩, hA⟩ := hA
      rw [← Assn.mul_gc_mul_gc]
      exact Assn.mul_intro hd (hexit hfa h₁ c₁ (Assn.credits_mul_apply.mpr hA)) hg

/-! ### Counter loops with temporary registers -/

theorem for_tri_any_words {β : Type*} (J : ℕ → β → OSInv σ) {r : ℕ} {lo hi : Expr} {body : Stmt}
    {i₀ n : ℕ} {R : ℕ → Regs → σ → Assn} (b₀ : β) (hw : 1 < 2 ^ w) (hn : n < 2 ^ w) (hi₀ : i₀ ≤ n)
    (hlo : EvalsToO O.isPriv w (argRegs l) Hs.prod lo i₀)
    (hr : ∀ i b, r < (J i b).regs.length) (hJr : ∀ i b, (J i b).regs.set r i = (J i b).regs)
    (hl : l.set r i₀ = (J i₀ b₀).regs) (hds : ds = (J i₀ b₀).oracle) (hf : (J i₀ b₀).fact)
    (hent : $ c * Hs.prod ≤ $ (J i₀ b₀).credits * (J i₀ b₀).own.prod * Assn.gc)
    (hhi : ∀ i b, i₀ ≤ i → i ≤ n → (J i b).fact →
      EvalsToOW O.isPriv w (argRegs (J i b).regs) (J i b).own.prod hi n)
    (hbody : ∀ i b, i₀ ≤ i → i < n → (J i b).fact →
      OSE O w p names (J i b).regs (J i b).oracle (J i b).credits (J i b).own body
        (outcomePostO (fun ρ ds' => ⨆ b', ((J (i + 1) b').setReg r i).assn ρ ds') R)) :
    OTri O w p (fun ρ ds' => ⌜ρ = argRegs l ∧ ds' = ds⌝ *
        $ ((forUpCost hi i₀ n + lo.size + 2 : ℕ) : ℤ) * ($ c * Hs.prod))
      (forRange r lo hi body)
      (outcomePostO (fun ρ ds' => ⌜ρ r = n⌝ * ((⨆ b, (J n b).assn ρ ds') * Assn.gc)) R) := by
  have hrl : r < l.length := by
    have := hr i₀ b₀; rw [← hl, List.length_set] at this; exact this
  refine OTri.forRange_words (fun i ρ ds' => (⨆ b, (J i b).assn ρ ds') * Assn.gc)
    hw hn hi₀ ?_ ?_ ?_ ?_
  · exact hlo.of_le (le_of_le_of_eq (Assn.mul_le_mul_of_le le_top le_rfl) (mul_comm _ _))
  · rw [argRegs_set hrl, hl, hds]
    exact le_trans hent (Assn.mul_le_mul_of_le
      (Assn.le_iSup_of b₀ (OSInv.assn_self _ hf)) le_rfl)
  · intro i ρ ds' h₁ h₂ _ st h c hst hws hx hok hin
    rw [Assn.iSup_mul, Assn.iSup_mul, Assn.iSup_apply] at hx
    obtain ⟨b, hb⟩ := hx
    have hρ : (ρ = argRegs (J i b).regs ∧ ds' = (J i b).oracle) ∧ (J i b).fact := by
      obtain ⟨g₁, -, c₁, -, -, -, -, hI, -⟩ := hb
      obtain ⟨g₂, -, c₂, -, -, -, -, hA, -⟩ := hI
      exact (OSInv.assn_apply.mp hA).1
    obtain ⟨⟨rfl, rfl⟩, hfa⟩ := hρ
    exact (hhi i b h₁ h₂ hfa).of_le
      (H' := (J i b).assn (argRegs (J i b).regs) (J i b).oracle * Assn.gc)
      (le_trans (Assn.mul_le_mul_of_le OSInv.assn_le_own le_rfl)
        (by rw [mul_assoc, Assn.top_mul_gc])) st h c hst hws hb hok hin
  · intro i h₁ h₂
    refine OTri.mono_pre (P := fun ρ ds' => ⨆ b, ⌜(J i b).fact⌝ *
        ((⌜ρ = argRegs (J i b).regs ∧ ds' = (J i b).oracle⌝ * $ (J i b).credits *
          (J i b).own.prod) * Assn.gc))
      (OTri.exists_pre fun b => OTri.pure_pre fun hfa => OTri.gc_pre
        ((hbody i b h₁ h₂ hfa).tri.mono_post fun o ρ ds' => ?_)) fun ρ ds' => ?_
    · cases o with
      | returned u => exact le_rfl
      | normal =>
        intro h c hx
        simp only [outcomePostO_normal, Assn.iSup_apply, OSInv.setReg, OSInv.assn_apply] at hx
        obtain ⟨b', ⟨⟨rfl, rfl⟩, hfa⟩, hH⟩ := hx
        have hr' := hr (i + 1) b'
        refine Assn.pure_mul_apply.mpr ⟨?_, Assn.le_mul_gc _ h c ?_⟩
        · simp [argRegs, List.getD_eq_getElem?_getD, hr']
        · refine (Assn.iSup_apply _ _ _).mpr ⟨b', ?_⟩
          rw [argRegs_set (by simpa using hr'), List.set_set, hJr, OSInv.assn_apply]
          exact ⟨⟨⟨rfl, rfl⟩, hfa⟩, hH⟩
    · rw [Assn.iSup_mul, Assn.mul_iSup]
      exact iSup_le fun b => Assn.le_iSup_of b (OSInv.assn_gc_le _ _ ρ ds')

theorem for_seq_any_words {β : Type*} (J : ℕ → β → OSInv σ) {r : ℕ} {lo hi : Expr} {body t : Stmt}
    {i₀ n A B : ℕ} (b₀ : β) (hw : 1 < 2 ^ w) (hn : n < 2 ^ w) (hi₀ : i₀ ≤ n)
    (hlo : EvalsToO O.isPriv w (argRegs l) Hs.prod lo i₀)
    (hA : hi.size + 8 = A) (hB : hi.size + lo.size + 6 = B)
    (hr : ∀ i b, r < (J i b).regs.length) (hJr : ∀ i b, (J i b).regs.set r i = (J i b).regs)
    (hl : l.set r i₀ = (J i₀ b₀).regs) (hds : ds = (J i₀ b₀).oracle) (hf : (J i₀ b₀).fact)
    (hent : $ (c - (((n - i₀) * A + B : ℕ) : ℤ)) * Hs.prod ≤
      $ (J i₀ b₀).credits * (J i₀ b₀).own.prod * Assn.gc)
    (hhi : ∀ i b, i₀ ≤ i → i ≤ n → (J i b).fact →
      EvalsToOW O.isPriv w (argRegs (J i b).regs) (J i b).own.prod hi n)
    (hbody : ∀ i b, i₀ ≤ i → i < n → (J i b).fact →
      OSE O w p names (J i b).regs (J i b).oracle (J i b).credits (J i b).own body
        (outcomePostO (fun ρ ds' => ⨆ b', ((J (i + 1) b').setReg r i).assn ρ ds')
          fun u => Q (.returned u)))
    (hexit : ∀ b, (J n b).fact →
      OSE O w p names (J n b).regs (J n b).oracle (J n b).credits (J n b).own t Q) :
    OSE O w p names l ds c Hs (.seq (forRange r lo hi body) t) Q := by
  have hK : forUpCost hi i₀ n + lo.size + 3 = (n - i₀) * A + B := by
    subst hA hB; unfold forUpCost; ring
  have h₁ := for_tri_any_words (names := names) (c := c - (((n - i₀) * A + B : ℕ) : ℤ)) J b₀ hw hn
    hi₀ hlo hr hJr hl hds hf hent hhi hbody
  refine (OTri.seq (Q := Q) h₁ ?_ fun _ _ _ => Assn.le_mul_gc _).mono_pre fun ρ ds' => le_of_eq ?_
  · refine OTri.mono_pre (P := fun ρ ds' => ⨆ b, ⌜(J n b).fact⌝ *
      ((⌜ρ = argRegs (J n b).regs ∧ ds' = (J n b).oracle⌝ * $ (J n b).credits *
        (J n b).own.prod) * Assn.gc))
      (OTri.exists_pre fun b => OTri.pure_pre fun hfa => OTri.gc_pre (hexit b hfa)) fun ρ ds' => ?_
    rw [outcomePostO_normal, Assn.iSup_mul, Assn.mul_iSup]
    exact iSup_le fun b => Assn.le_iSup_of b (OSInv.assn_gc_le _ _ ρ ds')
  · rw [Assn.preO_credits, Assn.preO_pay _ _ _ _ c 1, ← hK,
      show ((forUpCost hi i₀ n + lo.size + 2 : ℕ) : ℤ) +
        (c - ((forUpCost hi i₀ n + lo.size + 3 : ℕ) : ℤ)) = c - 1 by push_cast; ring]

theorem for_any_words {β : Type*} (J : ℕ → β → OSInv σ) {r : ℕ} {lo hi : Expr} {body : Stmt}
    {i₀ n A B : ℕ} (b₀ : β) (hw : 1 < 2 ^ w) (hn : n < 2 ^ w) (hi₀ : i₀ ≤ n)
    (hlo : EvalsToO O.isPriv w (argRegs l) Hs.prod lo i₀)
    (hA : hi.size + 8 = A) (hB : hi.size + lo.size + 5 = B)
    (hr : ∀ i b, r < (J i b).regs.length) (hJr : ∀ i b, (J i b).regs.set r i = (J i b).regs)
    (hl : l.set r i₀ = (J i₀ b₀).regs) (hds : ds = (J i₀ b₀).oracle) (hf : (J i₀ b₀).fact)
    (hent : $ (c - (((n - i₀) * A + B : ℕ) : ℤ)) * Hs.prod ≤
      $ (J i₀ b₀).credits * (J i₀ b₀).own.prod * Assn.gc)
    (hhi : ∀ i b, i₀ ≤ i → i ≤ n → (J i b).fact →
      EvalsToOW O.isPriv w (argRegs (J i b).regs) (J i b).own.prod hi n)
    (hbody : ∀ i b, i₀ ≤ i → i < n → (J i b).fact →
      OSE O w p names (J i b).regs (J i b).oracle (J i b).credits (J i b).own body
        (outcomePostO (fun ρ ds' => ⨆ b', ((J (i + 1) b').setReg r i).assn ρ ds')
          fun u => Q (.returned u)))
    (hexit : ∀ b, (J n b).fact → $ (J n b).credits * (J n b).own.prod ≤
      Q .normal (argRegs (J n b).regs) (J n b).oracle * Assn.gc) :
    OSE O w p names l ds c Hs (forRange r lo hi body) Q := by
  have hK : forUpCost hi i₀ n + lo.size + 2 = (n - i₀) * A + B := by
    subst hA hB; unfold forUpCost; ring
  have h₁ := for_tri_any_words (names := names) (c := c - (((n - i₀) * A + B : ℕ) : ℤ)) J b₀ hw hn
    hi₀ hlo hr hJr hl hds hf hent hhi hbody
  refine h₁.conseq (fun ρ ds' => le_of_eq_of_le ?_ (Assn.le_mul_gc _)) fun o ρ ds' => ?_
  · rw [Assn.preO_credits, hK]; congr 3; ring
  · cases o with
    | returned u => exact Assn.le_mul_gc _
    | normal =>
      intro h c hx
      obtain ⟨hρ, hx⟩ := Assn.pure_mul_apply.mp hx
      obtain ⟨h₁, h₂, c₁, c₂, hd, rfl, rfl, hA, hg⟩ := hx
      obtain ⟨b, hb⟩ := (Assn.iSup_apply _ _ _).mp hA
      obtain ⟨⟨⟨rfl, rfl⟩, hfa⟩, hH⟩ := OSInv.assn_apply.mp hb
      rw [← Assn.mul_gc_mul_gc]
      exact Assn.mul_intro hd (hexit b hfa h₁ c₁ (Assn.credits_mul_apply.mpr hH)) hg

end OSE

end WordRAM
