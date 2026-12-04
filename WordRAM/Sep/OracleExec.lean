module

public import WordRAM.Sep.OracleSpec
public import WordRAM.Sep.Exec

/-!
# Symbolic executor judgment under an oracle (`OSE`, `OSInv`)

Mirrors `WordRAM/Sep/Exec.lean` for oracle triples `OTri`:

* `OSE O w p names l ds c Hs s Q`: an oracle triple whose precondition fixes the registers to `l`,
  the oracle state to `ds`, the credit pool to `c`, and the owned atoms to `Hs`.
* `OSInv σ`: a loop invariant state carrying registers, oracle state `oracle : σ`, a pure fact,
  credits, and owned atoms.
* Rules for every statement (`nop`, `assign`, `store`, `rand`, `ret`, `seq_assoc`, `cond`, `call`),
  atom normalization (`norm_*`, `weaken`, `rewrite`, `join`, `join'`), word facts (`regs_words`,
  `cell_words`, `atom_words`, `words`), entry (`meets`, `pad`, `regs_eq`, `pool_eq`), and
  `OTri.forUp_words` / `OTri.forRange_words`.

Loop rules for `OSE` are in `WordRAM/Sep/OracleExecLoop.lean`.
-/

@[expose] public section

open WordRAM.Sep

namespace WordRAM

/-! ### Expression evaluation helpers for `OSE` -/

theorem EvalsToO.load_cell {isPriv : ℕ → Bool} {w : ℕ} {ρ : Regs} {pre post : List Assn}
    {A : Assn} {a : Expr} {x v : ℕ} {upd : ℕ → Assn} (hA : CellAt A x v upd)
    (ha : EvalsToO isPriv w ρ (pre ++ A :: post).prod a x) :
    EvalsToO isPriv w ρ (pre ++ A :: post).prod (.load a) v :=
  ha.load (by
    rw [Assn.prod_mid]
    calc A * (pre ++ post).prod ≤ (x ↦ v) * ⊤ * ⊤ := Assn.mul_le_mul_of_le hA.le le_top
      _ = (x ↦ v) * ⊤ := by rw [mul_assoc, Assn.top_mul_top])

theorem EvalsToOW.of_regs {isPriv : ℕ → Bool} {w : ℕ} {l : List ℕ} {H : Assn} {e : Expr} {v : ℕ}
    (he : (∀ x ∈ l, x < 2 ^ w) → WordsOf w H → EvalsToO isPriv w (argRegs l) H e v) :
    EvalsToOW isPriv w (argRegs l) H e v := by
  refine EvalsToOW.of_words fun hρ => he fun x hx => ?_
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have := hρ i
  rwa [argRegs, List.getD_eq_getElem _ _ hi] at this

/-! ### Precondition helper -/

namespace Assn

theorem preO_apply {σ : Type} {ρ ρ₀ : Regs} {ds ds₀ : σ} {c : ℤ} {H : Assn} {h : Heap} {c₀ : ℤ} :
    (⌜ρ = ρ₀ ∧ ds = ds₀⌝ * $ c * H) h c₀ ↔ (ρ = ρ₀ ∧ ds = ds₀) ∧ H h (c₀ - c) :=
  pure_credits_apply

theorem preO_pay {σ : Type} (ρ ρ₀ : Regs) (ds ds₀ : σ) (c k : ℤ) (H : Assn) :
    ⌜ρ = ρ₀ ∧ ds = ds₀⌝ * $ c * H = $ k * (⌜ρ = ρ₀ ∧ ds = ds₀⌝ * $ (c - k) * H) := by
  ext h c₀
  rw [credits_mul_apply, preO_apply, preO_apply]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨h₁, by convert h₂ using 1; ring⟩

theorem preO_credits {σ : Type} (ρ ρ₀ : Regs) (ds ds₀ : σ) (c z : ℤ) (H : Assn) :
    ⌜ρ = ρ₀ ∧ ds = ds₀⌝ * $ c * ($ z * H) = ⌜ρ = ρ₀ ∧ ds = ds₀⌝ * $ (c + z) * H := by
  rw [credits_add]; ac_rfl

end Assn

/-! ### Counter loop rules on `OTri` -/

namespace OTri

variable {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program}

/-- Counter loop `while r < hi { body; r := r + 1 }` under an oracle. -/
theorem forUp_words {r : ℕ} {hi : Expr} {body : Stmt} {i₀ n : ℕ} (J : ℕ → Regs → σ → Assn)
    {R : ℕ → Regs → σ → Assn} (hw : 1 < 2 ^ w) (hn : n < 2 ^ w)
    (hhi : ∀ i ρ ds, i₀ ≤ i → i ≤ n → ρ r = i → EvalsToOW O.isPriv w ρ (J i ρ ds) hi n)
    (hbody : ∀ i, i₀ ≤ i → i < n →
      OTri O w p (fun ρ ds => ⌜ρ r = i⌝ * J i ρ ds) body
        (outcomePostO (fun ρ ds => ⌜ρ r = i⌝ * J (i + 1) (Function.update ρ r (i + 1)) ds) R)) :
    OTri O w p (fun ρ ds => ⌜ρ r = i₀ ∧ i₀ ≤ n⌝ * $ (forUpCost hi i₀ n : ℤ) * J i₀ ρ ds)
      (forUp r hi body) (outcomePostO (fun ρ ds => ⌜ρ r = n⌝ * J n ρ ds) R) := by
  let I : ℕ → Regs → σ → Assn := fun i ρ ds =>
    ⌜i₀ ≤ i ∧ i ≤ n ∧ ρ r = i⌝ * $ (forUpCost hi i n : ℤ) * J i ρ ds
  refine (OTri.loop_words (fun i => n - i) I fun i ρ ds => ?_).mono_pre fun ρ ds => ?_
  · by_cases hf : i₀ ≤ i ∧ i ≤ n ∧ ρ r = i
    · obtain ⟨h₁, h₂, h₃⟩ := hf
      have hJ : I i ρ ds ≤ J i ρ ds * ⊤ := Assn.pure_credits_le_mul_top _ _ _
      have htest : EvalsToOW O.isPriv w ρ (I i ρ ds) (.bin .lt (.reg r) hi)
          (if i < n then 1 else 0) := by
        have := (EvalsToO.reg (isPriv := O.isPriv) (w := w) (ρ := ρ) (H := I i ρ ds) r).words.lt
          ((hhi i ρ ds h₁ h₂ h₃).of_le hJ) hw
        rwa [h₃] at this
      refine ⟨if i < n then 1 else 0, htest, fun hv => ?_, fun hv => ?_⟩
      · have hin : i = n := by split_ifs at hv with h; omega
        subst hin
        intro h c hx
        simp only [I, Assn.credits_mul_apply, Assn.pure_credits_apply] at hx
        refine Assn.le_mul_gc _ _ _ (Assn.pure_mul_apply.mpr ⟨hx.1.2.2, ?_⟩)
        convert hx.2 using 1
        rw [forUpCost_self]; simp only [Expr.size]; push_cast; ring
      · have hlt : i < n := by split_ifs at hv with h <;> omega
        have hK := forUpCost_succ (hi := hi) hlt
        set K : ℕ := forUpCost hi (i + 1) n + 4 with hKdef
        have hpre : ∀ ρ' ds',
            (⌜ρ' = ρ ∧ ds' = ds⌝ * $ (-((Expr.bin .lt (.reg r) hi).size + 1 : ℤ)) * I i ρ ds) ≤
            $ 1 * (⌜ρ' r = i⌝ * J i ρ' ds' * $ (K : ℤ)) := by
          intro ρ' ds' h c hx
          simp only [I, Assn.pure_credits_apply] at hx
          obtain ⟨⟨rfl, rfl⟩, -, hJi⟩ := hx
          rw [Assn.credits_mul_apply, Assn.mul_credits_apply, Assn.pure_mul_apply]
          refine ⟨h₃, ?_⟩
          convert hJi using 1
          rw [hK, hKdef]; simp only [Expr.size]; push_cast; ring
        refine (OTri.seq ((hbody i h₁ hlt).frame ($ (K : ℤ))) ?_ fun u ρ' ds' => ?_).mono_pre hpre
        · refine OTri.of_regs fun ρ₀ _ => OTri.of_oracle fun ds₀ => ?_
          have hpre₂ : ∀ ρ' ds',
              ⌜ds' = ds₀⌝ * (⌜ρ' = ρ₀⌝ *
                (outcomePostO (fun ρ ds => ⌜ρ r = i⌝ * J (i + 1) (Function.update ρ r (i + 1)) ds)
                  R .normal ρ' ds' * $ (K : ℤ))) ≤
              ⌜ρ₀ r = i⌝ * (⌜ρ' = ρ₀ ∧ ds' = ds₀⌝ * $ (K : ℤ) *
                J (i + 1) (Function.update ρ₀ r (i + 1)) ds₀) := by
            intro ρ' ds' h c hx
            rw [outcomePostO_normal, Assn.pure_mul_apply, Assn.pure_mul_apply,
              Assn.mul_credits_apply, Assn.pure_mul_apply] at hx
            obtain ⟨rfl, rfl, hr, hJ'⟩ := hx
            exact Assn.pure_mul_apply.mpr ⟨hr, Assn.pure_credits_apply.mpr ⟨⟨rfl, rfl⟩, hJ'⟩⟩
          refine OTri.mono_pre (OTri.pure_pre fun hr => ?_) hpre₂
          have hinc : EvalsToO O.isPriv w ρ₀ (J (i + 1) (Function.update ρ₀ r (i + 1)) ds₀)
              (.bin .add (.reg r) (.const 1)) (i + 1) :=
            ((EvalsToO.reg r).add (EvalsToO.const hw) (by omega)).congr_val (by rw [hr])
          refine (OTri.assign hinc).mono_post fun o ρ' ds' h c hx => ?_
          simp only [Assn.pure_credits_apply] at hx
          obtain ⟨⟨rfl, rfl, rfl⟩, hJ'⟩ := hx
          refine (Assn.iSup_apply _ _ _).mpr ⟨i + 1, Assn.pure_mul_apply.mpr ⟨by omega, ?_⟩⟩
          refine Assn.pure_credits_apply.mpr ⟨⟨by omega, by omega, by simp⟩, ?_⟩
          convert hJ' using 1
          rw [hKdef]; simp only [Expr.size]; push_cast; ring
        · simp only [outcomePostO_returned]
          exact Assn.mul_le_mul_gc (Assn.noDebt_credits (by positivity))
    · refine ⟨0, fun st h c _ _ hx _ _ => ?_, fun _ h c hx => ?_, fun h => absurd rfl h⟩
      · obtain ⟨h₁, -, c₁, -, -, -, -, hI, -⟩ := hx
        exact absurd (Assn.pure_credits_apply.mp hI).1 hf
      · simp only [I, Assn.credits_mul_apply, Assn.pure_credits_apply] at hx
        exact absurd hx.1 hf
  · refine Assn.le_iSup_of i₀ (Assn.pure_credits_mono (fun ⟨hr, hle⟩ => ⟨le_rfl, hle, hr⟩) rfl
      fun _ => le_rfl)

/-- Counter loop `r := lo; while r < hi { body; r := r + 1 }` under an oracle. -/
theorem forRange_words {r : ℕ} {lo hi : Expr} {body : Stmt} {ρ : Regs} {ds : σ} {H : Assn}
    {i₀ n : ℕ} (J : ℕ → Regs → σ → Assn) {R : ℕ → Regs → σ → Assn}
    (hw : 1 < 2 ^ w) (hn : n < 2 ^ w) (hi₀ : i₀ ≤ n)
    (hlo : EvalsToO O.isPriv w ρ H lo i₀)
    (hstart : H ≤ J i₀ (Function.update ρ r i₀) ds)
    (hhi : ∀ i ρ ds, i₀ ≤ i → i ≤ n → ρ r = i → EvalsToOW O.isPriv w ρ (J i ρ ds) hi n)
    (hbody : ∀ i, i₀ ≤ i → i < n →
      OTri O w p (fun ρ ds => ⌜ρ r = i⌝ * J i ρ ds) body
        (outcomePostO (fun ρ ds => ⌜ρ r = i⌝ * J (i + 1) (Function.update ρ r (i + 1)) ds) R)) :
    OTri O w p (fun ρ' ds' => ⌜ρ' = ρ ∧ ds' = ds⌝ * $ ((forUpCost hi i₀ n + lo.size + 2 : ℕ) : ℤ) * H)
      (forRange r lo hi body) (outcomePostO (fun ρ ds => ⌜ρ r = n⌝ * J n ρ ds) R) := by
  have hpre : ∀ ρ' ds',
      ⌜ρ' = ρ ∧ ds' = ds⌝ * $ ((forUpCost hi i₀ n + lo.size + 2 : ℕ) : ℤ) * H ≤
      $ 1 * (⌜ρ' = ρ ∧ ds' = ds⌝ * $ ((forUpCost hi i₀ n + lo.size + 1 : ℕ) : ℤ) * H) := by
    intro ρ' ds' h c hx
    rw [Assn.credits_mul_apply, Assn.pure_credits_apply]
    rw [Assn.pure_credits_apply] at hx
    exact ⟨hx.1, by convert hx.2 using 1; push_cast; ring⟩
  refine (OTri.seq (OTri.assign hlo) ?_ fun v ρ' ds' => ?_).mono_pre hpre
  · refine (forUp_words J hw hn hhi hbody).mono_pre fun ρ' ds' h c hx => ?_
    rw [Assn.pure_credits_apply] at hx ⊢
    obtain ⟨⟨-, rfl, rfl⟩, hH⟩ := hx
    refine ⟨⟨by simp, hi₀⟩, hstart _ _ ?_⟩
    convert hH using 1; push_cast; ring
  · intro h c hx
    rw [Assn.pure_credits_apply] at hx
    exact absurd hx.1.1 (by simp)

end OTri

/-! ### The oracle symbolic executor judgment `OSE` and loop invariant `OSInv` -/

/-- Symbolic executor judgment under an oracle `O : Oracle σ`: registers `l`, oracle state `ds`,
credit pool `c`, owned atoms `Hs`. -/
def OSE {σ : Type} (O : Oracle σ) (w : ℕ) (p : Program) (_names : List String)
    (l : List ℕ) (ds : σ) (c : ℤ) (Hs : List Assn)
    (s : Stmt) (Q : Outcome → Regs → σ → Assn) : Prop :=
  OTri O w p (fun ρ ds' => ⌜ρ = argRegs l ∧ ds' = ds⌝ * $ c * Hs.prod) s Q

/-- A loop invariant state under an oracle with state type `σ`. -/
structure OSInv (σ : Type) where
  regs : List ℕ
  oracle : σ
  fact : Prop
  credits : ℤ
  own : List Assn

/-- The assertion of an oracle loop invariant state. -/
def OSInv.assn {σ : Type} (I : OSInv σ) : Regs → σ → Assn :=
  fun ρ ds => ⌜(ρ = argRegs I.regs ∧ ds = I.oracle) ∧ I.fact⌝ * $ I.credits * I.own.prod

theorem OSInv.assn_apply {σ : Type} {I : OSInv σ} {ρ : Regs} {ds : σ} {h : Heap} {c : ℤ} :
    I.assn ρ ds h c ↔ ((ρ = argRegs I.regs ∧ ds = I.oracle) ∧ I.fact) ∧
      I.own.prod h (c - I.credits) :=
  Assn.pure_credits_apply

/-- The oracle invariant state with register `r` set to `i`. -/
def OSInv.setReg {σ : Type} (I : OSInv σ) (r i : ℕ) : OSInv σ :=
  { I with regs := I.regs.set r i }

namespace OSE

variable {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program} {names : List String}
  {l : List ℕ} {ds : σ} {c : ℤ} {Hs : List Assn} {s : Stmt} {Q : Outcome → Regs → σ → Assn}

theorem tri (h : OSE O w p names l ds c Hs s Q) :
    OTri O w p (fun ρ ds' => ⌜ρ = argRegs l ∧ ds' = ds⌝ * $ c * Hs.prod) s Q := h

theorem names_irrel {names' : List String} (h : OSE O w p names l ds c Hs s Q) :
    OSE O w p names' l ds c Hs s Q := h

theorem pool_eq {c' : ℤ} (h : c = c') (hs : OSE O w p names l ds c' Hs s Q) :
    OSE O w p names l ds c Hs s Q := h ▸ hs

theorem of_seq {s t : Stmt} {l' : List ℕ} {ds' : σ} {c' : ℤ} {Hs' : List Assn}
    (h₁ : OTri O w p (fun ρ ds₀ => ⌜ρ = argRegs l ∧ ds₀ = ds⌝ * $ (c - 1) * Hs.prod) s
      (fun o ρ ds₀ => ⌜o = .normal ∧ ρ = argRegs l' ∧ ds₀ = ds'⌝ * $ c' * Hs'.prod))
    (h₂ : OSE O w p names l' ds' c' Hs' t Q) : OSE O w p names l ds c Hs (.seq s t) Q := by
  refine (OTri.seq_normal (R := fun ρ ds₀ => ⌜ρ = argRegs l' ∧ ds₀ = ds'⌝ * $ c' * Hs'.prod)
    (h₁.mono_post fun o ρ ds₀ => ?_) h₂).mono_pre fun ρ ds₀ => ?_
  · rw [Assn.pure_and, mul_assoc, mul_assoc, mul_assoc]
  · rw [Assn.preO_pay _ _ _ _ c 1]

theorem of_last {s : Stmt} {out : Outcome} {l' : List ℕ} {ds' : σ} {c' : ℤ} {Hs' : List Assn}
    (h₁ : OTri O w p (fun ρ ds₀ => ⌜ρ = argRegs l ∧ ds₀ = ds⌝ * $ c * Hs.prod) s
      (fun o ρ ds₀ => ⌜o = out ∧ ρ = argRegs l' ∧ ds₀ = ds'⌝ * $ c' * Hs'.prod))
    (hQ : $ c' * Hs'.prod ≤ Q out (argRegs l') ds' * Assn.gc) : OSE O w p names l ds c Hs s Q := by
  refine h₁.conseq (fun _ _ => Assn.le_mul_gc _) fun o ρ ds₀ => ?_
  rw [mul_assoc, Assn.pure_mul_le]
  rintro ⟨rfl, rfl, rfl⟩
  exact hQ

theorem credits_le {c' : ℤ} (h : OSE O w p names l ds c' Hs s Q) (hc : c' ≤ c) :
    OSE O w p names l ds c Hs s Q := by
  refine (OTri.gc_pre h).mono_pre fun ρ ds₀ => ?_
  rw [show c = c' + (c - c') by ring, Assn.credits_add]
  calc ⌜ρ = argRegs l ∧ ds₀ = ds⌝ * ($ c' * $ (c - c')) * Hs.prod
      = ⌜ρ = argRegs l ∧ ds₀ = ds⌝ * $ c' * Hs.prod * $ (c - c') := by ac_rfl
    _ ≤ _ := Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (by omega))

/-! ### Single-step rules -/

theorem nop_seq {t : Stmt} {n c' : ℤ} (hn : (2 : ℤ) = n) (hc : c - n = c')
    (h : OSE O w p names l ds c' Hs t Q) : OSE O w p names l ds c Hs (.seq .nop t) Q := by
  subst hn hc
  refine of_seq (OTri.nop.mono_post fun _ _ _ => le_of_eq ?_) h
  rw [show c - 1 - 1 = c - 2 by ring]

theorem nop {n c' : ℤ} (hn : (1 : ℤ) = n) (hc : c - n = c')
    (hQ : $ c' * Hs.prod ≤ Q .normal (argRegs l) ds * Assn.gc) :
    OSE O w p names l ds c Hs .nop Q := by
  subst hn hc; exact of_last OTri.nop hQ

theorem assign_seq {r : ℕ} {e : Expr} {t : Stmt} {v : ℕ} {l' : List ℕ} {n c' : ℤ}
    (he : EvalsToO O.isPriv w (argRegs l) Hs.prod e v) (hr : r < l.length) (hl : l.set r v = l')
    (hn : ((e.size + 2 : ℕ) : ℤ) = n) (hc : c - n = c') (h : OSE O w p names l' ds c' Hs t Q) :
    OSE O w p names l ds c Hs (.seq (.assign r e) t) Q := by
  subst hl hn hc
  refine of_seq ((OTri.assign he).mono_post fun _ _ _ => le_of_eq ?_) h
  rw [argRegs_set hr, show c - 1 - ((e.size : ℤ) + 1) = c - ((e.size + 2 : ℕ) : ℤ) by
    push_cast; ring]

theorem assign {r : ℕ} {e : Expr} {v : ℕ} {l' : List ℕ} {n c' : ℤ}
    (he : EvalsToO O.isPriv w (argRegs l) Hs.prod e v) (hr : r < l.length) (hl : l.set r v = l')
    (hn : ((e.size + 1 : ℕ) : ℤ) = n) (hc : c - n = c')
    (hQ : $ c' * Hs.prod ≤ Q .normal (argRegs l') ds * Assn.gc) :
    OSE O w p names l ds c Hs (.assign r e) Q := by
  subst hl hn hc
  refine of_last ((OTri.assign he).mono_post fun _ _ _ => le_of_eq ?_) hQ
  rw [argRegs_set hr, show c - ((e.size : ℤ) + 1) = c - ((e.size + 1 : ℕ) : ℤ) by push_cast; ring]

theorem store_seq {a e : Expr} {t : Stmt} {pre post : List Assn} {A : Assn} {x v₀ v : ℕ}
    {upd : ℕ → Assn} {n c' : ℤ} (hA : CellAt A x v₀ upd)
    (ha : EvalsToO O.isPriv w (argRegs l) (pre ++ A :: post).prod a x)
    (he : EvalsToO O.isPriv w (argRegs l) (pre ++ A :: post).prod e v)
    (hn : ((a.size + e.size + 2 : ℕ) : ℤ) = n) (hc : c - n = c')
    (h : OSE O w p names l ds c' (pre ++ upd v :: post) t Q) :
    OSE O w p names l ds c (pre ++ A :: post) (.seq (.store a e) t) Q := by
  subst hn hc
  obtain ⟨R, rfl, hupd⟩ := hA
  have hH : (pre ++ (x ↦ v₀) * R :: post).prod = (x ↦ v₀) * (R * (pre ++ post).prod) := by
    rw [Assn.prod_mid, mul_assoc]
  rw [hH] at ha he
  refine of_seq ?_ h
  rw [hH]
  refine (OTri.store ha he).mono_post fun _ _ _ => le_of_eq ?_
  rw [hupd, Assn.prod_mid, show c - 1 - ((a.size : ℤ) + e.size + 1) =
    c - ((a.size + e.size + 2 : ℕ) : ℤ) by push_cast; ring]
  ac_rfl

theorem store {a e : Expr} {pre post : List Assn} {A : Assn} {x v₀ v : ℕ}
    {upd : ℕ → Assn} {n c' : ℤ} (hA : CellAt A x v₀ upd)
    (ha : EvalsToO O.isPriv w (argRegs l) (pre ++ A :: post).prod a x)
    (he : EvalsToO O.isPriv w (argRegs l) (pre ++ A :: post).prod e v)
    (hn : ((a.size + e.size + 1 : ℕ) : ℤ) = n) (hc : c - n = c')
    (hQ : $ c' * (pre ++ upd v :: post).prod ≤ Q .normal (argRegs l) ds * Assn.gc) :
    OSE O w p names l ds c (pre ++ A :: post) (.store a e) Q := by
  subst hn hc
  obtain ⟨R, rfl, hupd⟩ := hA
  have hH : (pre ++ (x ↦ v₀) * R :: post).prod = (x ↦ v₀) * (R * (pre ++ post).prod) := by
    rw [Assn.prod_mid, mul_assoc]
  rw [hH] at ha he
  refine of_last ?_ hQ
  rw [hH]
  refine (OTri.store ha he).mono_post fun _ _ _ => le_of_eq ?_
  rw [hupd, Assn.prod_mid, show c - ((a.size : ℤ) + e.size + 1) =
    c - ((a.size + e.size + 1 : ℕ) : ℤ) by push_cast; ring]
  ac_rfl

theorem rand_seq {r : ℕ} {t : Stmt} {n c' : ℤ} (hr : r < l.length) (hn : (2 : ℤ) = n)
    (hc : c - n = c') (h : ∀ u, u < 2 ^ w → OSE O w p names (l.set r u) ds c' Hs t Q) :
    OSE O w p names l ds c Hs (.seq (.rand r) t) Q := by
  subst hn hc
  refine (OTri.seq_normal (R := fun ρ ds₀ => ⨆ u, ⌜u < 2 ^ w⌝ *
      (⌜ρ = argRegs (l.set r u) ∧ ds₀ = ds⌝ * $ (c - 2) * Hs.prod))
    ((OTri.rand (ρ := argRegs l) (ds := ds) (c := c - 1) (H := Hs.prod)).mono_post fun o ρ ds₀ => ?_)
    (OTri.exists_pre fun u => OTri.pure_pre fun hu => h u hu)).mono_pre fun ρ ds₀ => ?_
  · intro h₀ c₀ hx
    simp only [Assn.iSup_apply, Assn.pure_credits_apply] at hx
    obtain ⟨u, ⟨rfl, hu, rfl, rfl⟩, hH⟩ := hx
    refine Assn.pure_mul_apply.mpr ⟨rfl, (Assn.iSup_apply _ _ _).mpr ⟨u,
      Assn.pure_mul_apply.mpr ⟨hu, Assn.preO_apply.mpr ⟨⟨argRegs_set hr u, rfl⟩, ?_⟩⟩⟩⟩
    convert hH using 1; ring
  · rw [Assn.preO_pay _ _ _ _ c 1]

theorem rand {r : ℕ} {n c' : ℤ} (hr : r < l.length) (hn : (1 : ℤ) = n) (hc : c - n = c')
    (hQ : ∀ u, u < 2 ^ w → $ c' * Hs.prod ≤ Q .normal (argRegs (l.set r u)) ds * Assn.gc) :
    OSE O w p names l ds c Hs (.rand r) Q := by
  subst hn hc
  refine OTri.rand.conseq (fun _ _ => Assn.le_mul_gc _) fun o ρ ds₀ => ?_
  refine Assn.iSup_le_iff'.mpr fun u => ?_
  rw [mul_assoc, Assn.pure_mul_le]
  rintro ⟨rfl, hu, rfl, rfl⟩
  rw [argRegs_set hr]
  exact hQ u hu

theorem ret {e : Expr} {v : ℕ} {n c' : ℤ} (he : EvalsToO O.isPriv w (argRegs l) Hs.prod e v)
    (hn : ((e.size + 1 : ℕ) : ℤ) = n) (hc : c - n = c')
    (hQ : $ c' * Hs.prod ≤ Q (.returned v) (argRegs l) ds * Assn.gc) :
    OSE O w p names l ds c Hs (.ret e) Q := by
  subst hn hc
  refine of_last ((OTri.ret he).mono_post fun _ _ _ => le_of_eq ?_) hQ
  rw [show c - ((e.size : ℤ) + 1) = c - ((e.size + 1 : ℕ) : ℤ) by push_cast; ring]

theorem ret_seq {e : Expr} {t : Stmt} {v : ℕ} {n c' : ℤ}
    (he : EvalsToO O.isPriv w (argRegs l) Hs.prod e v)
    (hn : ((e.size + 2 : ℕ) : ℤ) = n) (hc : c - n = c')
    (hQ : $ c' * Hs.prod ≤ Q (.returned v) (argRegs l) ds * Assn.gc) :
    OSE O w p names l ds c Hs (.seq (.ret e) t) Q := by
  subst hn hc
  refine (OTri.seq (OTri.ret (ds := ds) (c := c - 1) he) ?_ fun u ρ ds₀ => ?_).mono_pre fun ρ ds₀ => ?_
  · refine OTri.mono_pre OTri.of_bot fun ρ ds₀ => ?_
    rw [mul_assoc, Assn.pure_mul_le]; rintro ⟨h, -⟩; cases h
  · rw [mul_assoc, Assn.pure_mul_le]; rintro ⟨h, rfl, rfl⟩; cases h
    rw [show c - 1 - ((e.size : ℤ) + 1) = c - ((e.size + 2 : ℕ) : ℤ) by push_cast; ring]
    exact hQ
  · rw [Assn.preO_pay _ _ _ _ c 1]

theorem seq_assoc {a b t : Stmt} {c' : ℤ} (hc : c - 1 = c')
    (h : OSE O w p names l ds c' Hs (.seq a (.seq b t)) Q) :
    OSE O w p names l ds c Hs (.seq (.seq a b) t) Q := by
  subst hc
  refine (OTri.seq_assoc h).mono_pre fun ρ ds₀ => le_of_eq ?_
  rw [Nat.cast_one, ← Assn.preO_pay]

theorem cond_seq {e : Expr} {s₁ s₂ t : Stmt} {v : ℕ} {n c' : ℤ}
    (he : EvalsToO O.isPriv w (argRegs l) Hs.prod e v) (hn : ((e.size + 1 : ℕ) : ℤ) = n)
    (hc : c - n = c')
    (h₁ : v ≠ 0 → OSE O w p names l ds c' Hs (.seq s₁ t) Q)
    (h₂ : v = 0 → OSE O w p names l ds c' Hs (.seq s₂ t) Q) :
    OSE O w p names l ds c Hs (.seq (.cond e s₁ s₂) t) Q := by
  subst hn hc
  have e₁ : c - ((e.size : ℤ) + 1) = c - ((e.size + 1 : ℕ) : ℤ) := by push_cast; ring
  refine OTri.seq_cond he (fun hv => ?_) (fun hv => ?_)
  · rw [e₁]; exact h₁ hv
  · rw [e₁]; exact h₂ hv

theorem cond {e : Expr} {s₁ s₂ : Stmt} {v : ℕ} {n c' : ℤ}
    (he : EvalsToO O.isPriv w (argRegs l) Hs.prod e v) (hn : ((e.size + 1 : ℕ) : ℤ) = n)
    (hc : c - n = c')
    (h₁ : v ≠ 0 → OSE O w p names l ds c' Hs s₁ Q)
    (h₂ : v = 0 → OSE O w p names l ds c' Hs s₂ Q) :
    OSE O w p names l ds c Hs (.cond e s₁ s₂) Q := by
  subst hn hc
  have e₁ : c - ((e.size : ℤ) + 1) = c - ((e.size + 1 : ℕ) : ℤ) := by push_cast; ring
  refine OTri.cond he (fun hv => ?_) (fun hv => ?_)
  · rw [e₁]; exact h₁ hv
  · rw [e₁]; exact h₂ hv

/-! ### Calls -/

theorem call_seq {α : Type*} {S : OSpec σ α} {f r : ℕ} {args : List Expr} {t : Stmt}
    (hf : OMeets O w p f S) (x : α) {vs : List ℕ} {c₁ : ℤ} {Hs₁ : List Assn} {n : ℤ}
    (hargs : EvalsArgsO O.isPriv w (argRegs l) Hs.prod args vs)
    (hle : $ c * Hs.prod ≤ S.pre x vs ds * ($ c₁ * Hs₁.prod))
    (hr : r < l.length) (hn : ((argsSize args + 2 : ℕ) : ℤ) = n)
    (h : ∀ v ds', OSE O w p names (l.set r v) ds' (c₁ - n) (Hs₁ ++ [S.post x vs ds v ds']) t Q) :
    OSE O w p names l ds c Hs (.seq (.call r f args) t) Q := by
  subst hn
  have hargs' : EvalsArgsO O.isPriv w (argRegs l) ($ c * Hs.prod) args vs :=
    hargs.of_le (le_of_le_of_eq (Assn.mul_le_mul_of_le le_top le_rfl) (mul_comm _ _))
  refine (OTri.seq_normal (R := fun ρ ds' => ⨆ v, ⌜ρ = argRegs (l.set r v)⌝ *
      $ (c₁ - ((argsSize args + 2 : ℕ) : ℤ)) * (Hs₁ ++ [S.post x vs ds v ds']).prod)
    ((OTri.call_of_le (c := -1) hf hargs' (le_trans hle (Assn.le_mul_gc _))).mono_post fun o ρ ds' => ?_)
    (OTri.exists_pre fun v => OTri.of_oracle fun ds' => (h v ds').tri.mono_pre fun ρ ds₁ => by
      refine Assn.pure_mul_le.mpr fun hds => ?_
      subst hds
      rw [Assn.pure_and]
      exact le_of_eq (by simp only [eq_self, Assn.pure_true, mul_one]) )).mono_pre
    fun ρ ds₀ => ?_
  · intro h₀ c₀ hx
    rw [Assn.iSup_apply] at hx
    obtain ⟨v, hx⟩ := hx
    rw [Assn.pure_credits_apply] at hx
    obtain ⟨⟨rfl, rfl⟩, hH⟩ := hx
    refine Assn.pure_mul_apply.mpr ⟨rfl, (Assn.iSup_apply _ _ _).mpr
      ⟨v, Assn.pre_apply.mpr ⟨argRegs_set hr v, ?_⟩⟩⟩
    have e : S.post x vs ds v ds' * ($ c₁ * Hs₁.prod) =
        $ c₁ * (Hs₁ ++ [S.post x vs ds v ds']).prod := by
      simp only [List.prod_append, List.prod_cons, List.prod_nil, mul_one]; ac_rfl
    rw [e, Assn.credits_mul_apply] at hH
    convert hH using 1; push_cast; ring
  · rw [Assn.preO_credits, Assn.preO_pay _ _ _ _ c 1, show c - 1 = -1 + c by ring]

theorem call {α : Type*} {S : OSpec σ α} {f r : ℕ} {args : List Expr}
    (hf : OMeets O w p f S) (x : α) {vs : List ℕ} {c₁ : ℤ} {Hs₁ : List Assn} {n : ℤ}
    (hargs : EvalsArgsO O.isPriv w (argRegs l) Hs.prod args vs)
    (hle : $ c * Hs.prod ≤ S.pre x vs ds * ($ c₁ * Hs₁.prod))
    (hr : r < l.length) (hn : ((argsSize args + 1 : ℕ) : ℤ) = n)
    (hQ : ∀ v ds', $ (c₁ - n) * (Hs₁ ++ [S.post x vs ds v ds']).prod ≤
      Q .normal (argRegs (l.set r v)) ds' * Assn.gc) :
    OSE O w p names l ds c Hs (.call r f args) Q := by
  subst hn
  have hargs' : EvalsArgsO O.isPriv w (argRegs l) ($ c * Hs.prod) args vs :=
    hargs.of_le (le_of_le_of_eq (Assn.mul_le_mul_of_le le_top le_rfl) (mul_comm _ _))
  refine (OTri.call_of_le (c := 0) hf hargs' (le_trans hle (Assn.le_mul_gc _))).conseq (fun ρ ds₀ => ?_) fun o ρ ds' => ?_
  · rw [Assn.preO_credits, zero_add]; exact Assn.le_mul_gc _
  · refine Assn.iSup_le_iff'.mpr fun v => ?_
    rw [mul_assoc, Assn.pure_mul_le]
    rintro ⟨rfl, rfl⟩
    rw [argRegs_set hr]
    refine le_trans (le_of_eq ?_) (hQ v ds')
    simp only [List.prod_append, List.prod_cons, List.prod_nil, mul_one]
    rw [show c₁ - ((argsSize args + 1 : ℕ) : ℤ) = (0 - ((argsSize args : ℤ) + 1)) + c₁ by
      push_cast; ring, Assn.credits_add]
    ac_rfl

/-! ### Normal form of atoms and `sep_apply` -/

section Norm

variable {pre mid post : List Assn}

theorem norm_mul {A B : Assn} (h : OSE O w p names l ds c (pre ++ A :: B :: post) s Q) :
    OSE O w p names l ds c (pre ++ (A * B) :: post) s Q := by
  unfold OSE at h ⊢; rwa [← Assn.prod_mid_two]

theorem norm_one (h : OSE O w p names l ds c (pre ++ post) s Q) :
    OSE O w p names l ds c (pre ++ 1 :: post) s Q := by
  unfold OSE at h ⊢; rwa [Assn.prod_mid, one_mul]

theorem norm_pure {φ : Prop} (h : φ → OSE O w p names l ds c (pre ++ post) s Q) :
    OSE O w p names l ds c (pre ++ ⌜φ⌝ :: post) s Q := by
  refine (OTri.pure_pre (P := fun ρ ds₀ => ⌜ρ = argRegs l ∧ ds₀ = ds⌝ * $ c * (pre ++ post).prod)
    h).mono_pre fun ρ ds₀ => le_of_eq ?_
  rw [Assn.prod_mid]; ac_rfl

theorem norm_pure_and {φ ψ : Prop}
    (h : OSE O w p names l ds c (pre ++ ⌜φ⌝ :: ⌜ψ⌝ :: post) s Q) :
    OSE O w p names l ds c (pre ++ ⌜φ ∧ ψ⌝ :: post) s Q := by
  rw [Assn.pure_and]; exact norm_mul h

theorem norm_credits {z : ℤ} (h : OSE O w p names l ds (c + z) (pre ++ post) s Q) :
    OSE O w p names l ds c (pre ++ $ z :: post) s Q := by
  unfold OSE at h ⊢; simp only [Assn.prod_mid, Assn.preO_credits]; exact h

theorem norm_iSup {α : Sort*} {R : α → Assn}
    (h : ∀ x, OSE O w p names l ds c (pre ++ R x :: post) s Q) :
    OSE O w p names l ds c (pre ++ (⨆ x, R x) :: post) s Q := by
  refine (OTri.exists_pre (P := fun x ρ ds₀ =>
    ⌜ρ = argRegs l ∧ ds₀ = ds⌝ * $ c * (pre ++ R x :: post).prod) h).mono_pre fun ρ ds₀ =>
    le_of_eq ?_
  simp only [Assn.prod_mid, Assn.iSup_mul, Assn.mul_iSup]

theorem norm_prod {L : List Assn} (h : OSE O w p names l ds c (pre ++ L ++ post) s Q) :
    OSE O w p names l ds c (pre ++ L.prod :: post) s Q := by
  unfold OSE at h ⊢; rwa [← Assn.prod_mid_list]

theorem norm_drop {A : Assn} [hA : Affine A] (h : OSE O w p names l ds c (pre ++ post) s Q) :
    OSE O w p names l ds c (pre ++ A :: post) s Q := by
  refine (OTri.drop h hA.noDebt).mono_pre fun ρ ds₀ => le_of_eq ?_
  rw [Assn.prod_mid]; ac_rfl

theorem norm_bot : OSE O w p names l ds c (pre ++ ⊥ :: post) s Q := by
  refine OTri.mono_pre OTri.of_bot fun ρ ds₀ => le_of_eq ?_
  rw [Assn.prod_mid, Assn.bot_mul, Assn.mul_bot]

theorem weaken {A B : Assn} (hAB : A ≤ B * Assn.gc)
    (h : OSE O w p names l ds c (pre ++ B :: post) s Q) :
    OSE O w p names l ds c (pre ++ A :: post) s Q := by
  refine (OTri.gc_pre h).mono_pre fun ρ ds₀ => ?_
  rw [Assn.prod_mid, Assn.prod_mid]
  calc ⌜ρ = argRegs l ∧ ds₀ = ds⌝ * $ c * (A * (pre ++ post).prod)
      ≤ ⌜ρ = argRegs l ∧ ds₀ = ds⌝ * $ c * (B * Assn.gc * (pre ++ post).prod) :=
        Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le hAB le_rfl)
    _ = _ := by ac_rfl

theorem rewrite {A B : Assn} (hAB : A = B)
    (h : OSE O w p names l ds c (pre ++ B :: post) s Q) :
    OSE O w p names l ds c (pre ++ A :: post) s Q := hAB ▸ h

theorem join {A B : Assn} (h : OSE O w p names l ds c (pre ++ (A * B) :: (mid ++ post)) s Q) :
    OSE O w p names l ds c (pre ++ A :: (mid ++ B :: post)) s Q := by
  unfold OSE at h ⊢
  rwa [show (pre ++ A :: (mid ++ B :: post)).prod = (pre ++ (A * B) :: (mid ++ post)).prod by
    simp only [List.prod_append, List.prod_cons]; ac_rfl]

theorem join' {A B : Assn} (h : OSE O w p names l ds c (pre ++ (B * A) :: (mid ++ post)) s Q) :
    OSE O w p names l ds c (pre ++ A :: (mid ++ B :: post)) s Q := by
  unfold OSE at h ⊢
  rwa [show (pre ++ A :: (mid ++ B :: post)).prod = (pre ++ (B * A) :: (mid ++ post)).prod by
    simp only [List.prod_append, List.prod_cons]; ac_rfl]

end Norm

/-! ### Word facts -/

theorem regs_words (h : (∀ v ∈ l, v < 2 ^ w) → OSE O w p names l ds c Hs s Q) :
    OSE O w p names l ds c Hs s Q := by
  refine OTri.of_regs fun ρ₀ hρ₀ => ?_
  by_cases hρ : ρ₀ = argRegs l
  · subst hρ
    have hw : ∀ v ∈ l, v < 2 ^ w := by
      intro v hv
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
      have := hρ₀ i
      rwa [argRegs, List.getD_eq_getElem _ _ hi] at this
    exact (h hw).mono_pre fun _ _ => Assn.pure_mul_le.mpr fun _ => le_rfl
  · refine OTri.mono_pre OTri.of_bot fun ρ ds₀ => ?_
    rw [Assn.pure_mul_le]
    rintro rfl h₀ c₀ hx
    exact hρ (Assn.preO_apply.mp hx).1.1

theorem cell_words {pre post : List Assn} {A : Assn} {x v : ℕ} {upd : ℕ → Assn}
    (hA : CellAt A x v upd)
    (h : x < 2 ^ w → v < 2 ^ w → OSE O w p names l ds c (pre ++ A :: post) s Q) :
    OSE O w p names l ds c (pre ++ A :: post) s Q :=
  OTri.of_wordFact (φ := x < 2 ^ w ∧ v < 2 ^ w)
    (fun _ _ => by rw [Assn.prod_mid]; exact (hA.wordFact.mul_right _).mul_left _)
    fun h' => h h'.1 h'.2

theorem atom_words {pre post : List Assn} {A : Assn} {φ : Prop} [hA : AtomWords w A φ]
    (h : φ → OSE O w p names l ds c (pre ++ A :: post) s Q) :
    OSE O w p names l ds c (pre ++ A :: post) s Q :=
  OTri.of_wordFact (fun _ _ => by rw [Assn.prod_mid]; exact (hA.words.mul_right _).mul_left _) h

theorem words (h : (∀ v ∈ l, v < 2 ^ w) → WordsOf w Hs.prod → OSE O w p names l ds c Hs s Q) :
    OSE O w p names l ds c Hs s Q :=
  regs_words fun hl => OTri.of_wordFact (fun _ _ => (WordsOf.wordFact _).mul_left _) (h hl)

/-! ### Entry -/

theorem pad (k : ℕ) {l' : List ℕ} (hl : l ++ List.replicate k 0 = l')
    (h : OSE O w p names l' ds c Hs s Q) : OSE O w p names l ds c Hs s Q := by
  subst hl; unfold OSE at h ⊢; rwa [argRegs_append_zeros] at h

theorem regs_eq {l' : List ℕ} (hl : l = l') (h : OSE O w p names l' ds c Hs s Q) :
    OSE O w p names l ds c Hs s Q := hl ▸ h

/-- **Entry from `OMeets`** for a non-oracle procedure (`O.call f = none`). -/
theorem meets {α : Type*} {S : OSpec σ α} {f : ℕ} {body : Stmt}
    (hO : O.call f = none) (hp : p.procs[f]? = some body)
    (h : ∀ x args ds₀,
      OSE O w p names args ds₀ 0 [S.pre x args ds₀] body
        (fun o _ ds' => S.post x args ds₀ o.value ds')) :
    OMeets O w p f S :=
  OMeets.of_body hO hp fun x args ds₀ => (h x args ds₀).tri.mono_pre fun ρ ds => le_of_eq (by
    rw [Assn.credits_zero, mul_one, List.prod_cons, List.prod_nil, mul_one])

theorem of_tri {P : Assn} (h : OSE O w p names l ds 0 [P] s Q) :
    OTri O w p (fun ρ ds' => ⌜ρ = argRegs l ∧ ds' = ds⌝ * P) s Q :=
  h.tri.mono_pre fun ρ ds' => le_of_eq (by
    rw [Assn.credits_zero, mul_one, List.prod_cons, List.prod_nil, mul_one])

end OSE

end WordRAM
