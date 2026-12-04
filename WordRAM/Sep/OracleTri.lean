module

public import WordRAM.OracleExec
public import WordRAM.Sep.Eval

/-!
# Separation-logic triples and statement rules under an oracle

This file lifts `Tri`, `EvalsTo`, `EvalsToW`, `EvalsArgs`, and all statement rules of
`WordRAM/Sep/Tri.lean`, `Eval.lean`, and `Rules.lean` to an arbitrary oracle `O : Oracle σ`:

* `Heap.AddrOkO isPriv w h`: every owned address is a word (`< 2 ^ w`) and outside `isPriv`.
  Because the oracle's state lives in `σ` outside `Heap`, every owned cell is non-private, so
  loads (`EvalsToO.load`) and stores (`OTri.store`) require no extra `isPriv` side conditions.
* `RunsO.wordsOk`: oracle runs preserve `WordsOk`.
* `OTri O w p P s Q`: the separation-logic triple under `O`, with `P : Regs → σ → Assn` and
  `Q : Outcome → Regs → σ → Assn`. For `Oracle.none` this is equivalent to `Tri`
  (`tri_iff_otri_none`).
* Structural rules (`mono_pre`, `mono_post`, `frame`, `conseq`, `pure_pre`, `exists_pre`,
  `of_regs`, `of_oracle`, `of_wordFact`) and rules for every statement (`nop`, `assign`, `store`,
  `rand`, `ret`, `seq`, `seq_normal`, `cond`, `loop_words`, `loop`, `loop_nat`, `of_runs_le`,
  `seq_assoc`, `seq_cond`).
-/

@[expose] public section

open WordRAM.Sep

namespace WordRAM

/-! ### Owned addresses outside private memory -/

/-- Every owned address of `h` is a word (`< 2 ^ w`) and lies outside `isPriv`. -/
def Heap.AddrOkO (isPriv : ℕ → Bool) (w : ℕ) (h : Heap) : Prop :=
  ∀ a v, h a = some v → a < 2 ^ w ∧ isPriv a = false

namespace Heap

theorem addrOkO_false_iff {w : ℕ} {h : Heap} :
    h.AddrOkO (fun _ => false) w ↔ h.AddrOk w := by
  simp [Heap.AddrOkO, Heap.AddrOk]

theorem AddrOkO.addrOk {isPriv : ℕ → Bool} {w : ℕ} {h : Heap} (hok : h.AddrOkO isPriv w) :
    h.AddrOk w := fun a v ha => (hok a v ha).1

theorem AddrOkO.not_isPriv {isPriv : ℕ → Bool} {w : ℕ} {h : Heap} (hok : h.AddrOkO isPriv w)
    {a v : ℕ} (ha : h a = some v) : isPriv a = false := (hok a v ha).2

@[simp] theorem addrOkO_empty (isPriv : ℕ → Bool) (w : ℕ) : empty.AddrOkO isPriv w :=
  fun _ _ h => by simp at h

theorem addrOkO_union {isPriv : ℕ → Bool} {w : ℕ} {h₁ h₂ : Heap} :
    (h₁.union h₂).AddrOkO isPriv w ↔ h₁.AddrOkO isPriv w ∧ h₂.AddrOkO isPriv w := by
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

@[simp] theorem addrOkO_single {isPriv : ℕ → Bool} {w a v : ℕ} :
    (single a v).AddrOkO isPriv w ↔ a < 2 ^ w ∧ isPriv a = false := by
  constructor
  · intro h; exact h a v (by simp [single])
  · intro h x u hx
    by_cases hxa : x = a
    · subst hxa; exact h
    · simp [single, hxa] at hx

end Heap

/-! ### Preservation of `WordsOk` -/

private theorem readWord_lt_o (ω : ℕ → Bool) (pos w : ℕ) : readWord ω pos w < 2 ^ w := by
  induction w generalizing pos with
  | zero => simp [readWord]
  | succ w ih =>
    have := ih (pos + 1)
    simp only [readWord, pow_succ']
    split_ifs <;> omega

private theorem update_lt_o {w : ℕ} {f : ℕ → ℕ} (hf : ∀ r, f r < 2 ^ w) {v : ℕ} (hv : v < 2 ^ w)
    (r : ℕ) : ∀ x, Function.update f r v x < 2 ^ w := by
  intro x
  by_cases hx : x = r
  · subst hx; simpa using hv
  · simpa [Function.update_of_ne hx] using hf x

/-- An oracle run preserves `WordsOk` and returns a word. -/
theorem RunsO.wordsOk {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program} {ω : ℕ → Bool} :
    ∀ {k : ℕ} {s : Stmt} {st : State} {ds : σ} {o : Outcome} {st' : State} {ds' : σ},
      RunsO O w p ω s st ds o st' ds' k → WordsOk w st → WordsOk w st' ∧ o.value < 2 ^ w := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro s st ds o st' ds' hrun hw
  have hpos : (0 : ℕ) < 2 ^ w := Nat.two_pow_pos w
  cases s with
  | nop =>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := runsO_nop_iff.mp hrun
    exact ⟨hw, hpos⟩
  | assign r e =>
    obtain ⟨v, he, rfl, rfl, rfl, rfl⟩ := runsO_assign_iff.mp hrun
    exact ⟨⟨update_lt_o hw.1 (Expr.evalOut_lt hw.1 hw.2 he) r, hw.2⟩, hpos⟩
  | store a e =>
    obtain ⟨x, v, -, he, -, rfl, rfl, rfl, rfl⟩ := runsO_store_iff.mp hrun
    exact ⟨⟨hw.1, update_lt_o hw.2 (Expr.evalOut_lt hw.1 hw.2 he) x⟩, hpos⟩
  | rand r =>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := runsO_rand_iff.mp hrun
    exact ⟨⟨update_lt_o hw.1 (readWord_lt_o _ _ _) r, hw.2⟩, hpos⟩
  | seq s t =>
    rcases runsO_seq_iff.mp hrun with ⟨v, c₁, h₁, rfl, rfl⟩ | ⟨st₁, ds₁, c₁, c₂, h₁, h₂, rfl⟩
    · exact ih c₁ (by omega) h₁ hw
    · exact ih c₂ (by omega) h₂ (ih c₁ (by omega) h₁ hw).1
  | cond e s t =>
    obtain ⟨v, c₁, -, h₁, rfl⟩ := runsO_cond_iff.mp hrun
    exact ih c₁ (by omega) h₁ hw
  | loop e body =>
    rcases runsO_loop_iff.mp hrun with ⟨-, rfl, rfl, rfl, rfl⟩ | ⟨v, u, c₁, -, -, h₁, rfl, rfl⟩ |
      ⟨v, st₁, ds₁, c₁, c₂, -, -, h₁, h₂, rfl⟩
    · exact ⟨hw, hpos⟩
    · exact ih c₁ (by omega) h₁ hw
    · exact ih c₂ (by omega) h₂ (ih c₁ (by omega) h₁ hw).1
  | call r f args =>
    obtain ⟨vs, u, mem', pos', c₁, hargs, hcall, rfl, rfl, rfl⟩ := runsO_call_iff.mp hrun
    cases hO : O.call f with
    | some fn =>
      simp only [RunsCallO, hO] at hcall
      obtain ⟨-, hu, rfl, rfl, rfl⟩ := hcall
      exact ⟨⟨update_lt_o hw.1 hu r, hw.2⟩, hpos⟩
    | none =>
      simp only [RunsCallO, hO] at hcall
      obtain ⟨body, o₁, st₁, -, h₁, rfl, rfl, rfl⟩ := hcall
      have hvs := evalArgsOut_lt hw.1 hw.2 hargs
      have hstart : WordsOk w (startState vs st.mem st.pos) := by
        refine ⟨fun i => ?_, hw.2⟩
        simp only [startState]
        rcases Nat.lt_or_ge i vs.length with hi | hi
        · rw [List.getD_eq_getElem _ _ hi]; exact hvs _ (List.getElem_mem hi)
        · rw [List.getD_eq_default _ _ hi]; exact hpos
      obtain ⟨hw₁, hv₁⟩ := ih c₁ (by omega) h₁ hstart
      exact ⟨⟨update_lt_o hw.1 hv₁ r, hw₁.2⟩, hpos⟩
  | ret e =>
    obtain ⟨v, he, rfl, rfl, rfl, rfl⟩ := runsO_ret_iff.mp hrun
    exact ⟨hw, Expr.evalOut_lt hw.1 hw.2 he⟩

/-! ### The oracle separation-logic triple `OTri` -/

/-- The separation-logic triple under an oracle `O : Oracle σ`. Pre and post take both the
registers `ρ` and the oracle state `ds : σ`. Owned addresses must satisfy `Heap.AddrOkO O.isPriv w`.
-/
def OTri {σ : Type} (O : Oracle σ) (w : ℕ) (p : Program) (P : Regs → σ → Assn) (s : Stmt)
    (Q : Outcome → Regs → σ → Assn) : Prop :=
  ∀ (st : State) (ds : σ) (ω : ℕ → Bool) (h hf : Heap) (c : ℤ),
    P st.regs ds h c → h.Disjoint hf → (h.union hf).In st.mem → h.AddrOkO O.isPriv w →
    WordsOk w st →
    ∃ o st' ds' k h' c', RunsO O w p ω s st ds o st' ds' k ∧ (Q o st'.regs ds' * Assn.gc) h' c' ∧
      h'.Disjoint hf ∧ (h'.union hf).In st'.mem ∧ h'.AddrOkO O.isPriv w ∧ (k : ℤ) + c' ≤ c

/-- For `Oracle.none`, `OTri` is equivalent to `Tri`. -/
theorem tri_iff_otri_none {w : ℕ} {p : Program} {P : Regs → Assn} {s : Stmt}
    {Q : Outcome → Regs → Assn} :
    Tri w p P s Q ↔ OTri Oracle.none w p (fun ρ _ => P ρ) s (fun o ρ _ => Q o ρ) := by
  constructor
  · intro ht st _ ω h hf c hP hd hin hok hw
    obtain ⟨o, st', k, h', c', hrun, hq, hd', hin', hok', hk⟩ :=
      ht st ω h hf c hP hd hin hok.addrOk hw
    exact ⟨o, st', (), k, h', c', runsO_none_iff.mpr hrun, hq, hd', hin',
      Heap.addrOkO_false_iff.mpr hok', hk⟩
  · intro ht st ω h hf c hP hd hin hok hw
    obtain ⟨o, st', _, k, h', c', hrun, hq, hd', hin', hok', hk⟩ :=
      ht st () ω h hf c hP hd hin (Heap.addrOkO_false_iff.mpr hok) hw
    exact ⟨o, st', k, h', c', runsO_none_iff.mp hrun, hq, hd', hin', hok'.addrOk, hk⟩

namespace OTri

variable {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program} {s : Stmt}

/-! ### Structural rules -/

theorem mono_post {P : Regs → σ → Assn} {Q Q' : Outcome → Regs → σ → Assn}
    (ht : OTri O w p P s Q) (hQ : ∀ o ρ ds, Q o ρ ds ≤ Q' o ρ ds) : OTri O w p P s Q' := by
  intro st ds ω h hf c hP hd hin hok hw
  obtain ⟨o, st', ds', k, h', c', hrun, hq, rest⟩ := ht st ds ω h hf c hP hd hin hok hw
  exact ⟨o, st', ds', k, h', c', hrun, Assn.mul_le_mul_of_le (hQ _ _ _) le_rfl _ _ hq, rest⟩

theorem mono_pre {P P' : Regs → σ → Assn} {Q : Outcome → Regs → σ → Assn}
    (ht : OTri O w p P s Q) (hP : ∀ ρ ds, P' ρ ds ≤ P ρ ds) : OTri O w p P' s Q :=
  fun st ds ω h hf c hP' => ht st ds ω h hf c (hP _ _ _ _ hP')

theorem post_gc {P : Regs → σ → Assn} {Q : Outcome → Regs → σ → Assn}
    (ht : OTri O w p P s fun o ρ ds => Q o ρ ds * Assn.gc) : OTri O w p P s Q := by
  intro st ds ω h hf c hP hd hin hok hw
  obtain ⟨o, st', ds', k, h', c', hrun, hq, rest⟩ := ht st ds ω h hf c hP hd hin hok hw
  exact ⟨o, st', ds', k, h', c', hrun, by rwa [Assn.mul_gc_mul_gc] at hq, rest⟩

/-- **The frame rule** for oracle triples. -/
theorem frame {P : Regs → σ → Assn} {Q : Outcome → Regs → σ → Assn} (ht : OTri O w p P s Q)
    (R : Assn) : OTri O w p (fun ρ ds => P ρ ds * R) s (fun o ρ ds => Q o ρ ds * R) := by
  intro st ds ω h hf c hpre hd hin hok hw
  obtain ⟨h₁, h₂, c₁, c₂, hd₁₂, rfl, rfl, hP, hR⟩ := hpre
  rw [Heap.disjoint_union_left] at hd
  rw [Heap.union_assoc] at hin
  rw [Heap.addrOkO_union] at hok
  obtain ⟨o, st', ds', k, h', c', hrun, hq, hd', hin', hok', hk⟩ :=
    ht st ds ω h₁ (h₂.union hf) c₁ hP (Heap.disjoint_union_right.mpr ⟨hd₁₂, hd.1⟩) hin hok.1 hw
  rw [Heap.disjoint_union_right] at hd'
  refine ⟨o, st', ds', k, h'.union h₂, c' + c₂, hrun, ?_,
    Heap.disjoint_union_left.mpr ⟨hd'.2, hd.2⟩,
    by rwa [Heap.union_assoc], Heap.addrOkO_union.mpr ⟨hok', hok.2⟩, by omega⟩
  rw [mul_right_comm]
  exact Assn.mul_intro hd'.1 hq hR

theorem frame_left {P : Regs → σ → Assn} {Q : Outcome → Regs → σ → Assn} (ht : OTri O w p P s Q)
    (R : Assn) : OTri O w p (fun ρ ds => R * P ρ ds) s (fun o ρ ds => R * Q o ρ ds) := by
  simpa only [mul_comm R] using ht.frame R

theorem gc_pre {P : Regs → σ → Assn} {Q : Outcome → Regs → σ → Assn} (ht : OTri O w p P s Q) :
    OTri O w p (fun ρ ds => P ρ ds * Assn.gc) s Q :=
  post_gc (ht.frame Assn.gc)

/-- **Consequence** with affine entailment on both sides. -/
theorem conseq {P P' : Regs → σ → Assn} {Q Q' : Outcome → Regs → σ → Assn}
    (ht : OTri O w p P s Q) (hP : ∀ ρ ds, P' ρ ds ≤ P ρ ds * Assn.gc)
    (hQ : ∀ o ρ ds, Q o ρ ds ≤ Q' o ρ ds * Assn.gc) : OTri O w p P' s Q' :=
  post_gc ((gc_pre ht).mono_pre hP |>.mono_post hQ)

theorem drop {P : Regs → σ → Assn} {Q : Outcome → Regs → σ → Assn} {R : Assn}
    (ht : OTri O w p P s Q) (hR : R ≤ Assn.gc) : OTri O w p (fun ρ ds => P ρ ds * R) s Q :=
  (gc_pre ht).mono_pre fun _ _ => Assn.mul_le_mul_of_le le_rfl hR

theorem pure_pre {φ : Prop} {P : Regs → σ → Assn} {Q : Outcome → Regs → σ → Assn}
    (ht : φ → OTri O w p P s Q) : OTri O w p (fun ρ ds => ⌜φ⌝ * P ρ ds) s Q := by
  intro st ds ω h hf c hP
  obtain ⟨hφ, hP⟩ := Assn.pure_mul_apply.mp hP
  exact ht hφ st ds ω h hf c hP

theorem exists_pre {α : Sort*} {P : α → Regs → σ → Assn} {Q : Outcome → Regs → σ → Assn}
    (ht : ∀ x, OTri O w p (P x) s Q) : OTri O w p (fun ρ ds => ⨆ x, P x ρ ds) s Q := by
  intro st ds ω h hf c hP
  obtain ⟨x, hx⟩ := (Assn.iSup_apply _ h c).mp hP
  exact ht x st ds ω h hf c hx

theorem of_regs {P : Regs → σ → Assn} {Q : Outcome → Regs → σ → Assn}
    (ht : ∀ ρ₀, (∀ r, ρ₀ r < 2 ^ w) → OTri O w p (fun ρ ds => ⌜ρ = ρ₀⌝ * P ρ ds) s Q) :
    OTri O w p P s Q := by
  intro st ds ω h hf c hP hd hin hok hw
  exact ht st.regs hw.1 st ds ω h hf c (Assn.pure_mul_apply.mpr ⟨rfl, hP⟩) hd hin hok hw

theorem of_oracle {P : Regs → σ → Assn} {Q : Outcome → Regs → σ → Assn}
    (ht : ∀ ds₀, OTri O w p (fun ρ ds => ⌜ds = ds₀⌝ * P ρ ds) s Q) :
    OTri O w p P s Q := by
  intro st ds ω h hf c hP hd hin hok hw
  exact ht ds st ds ω h hf c (Assn.pure_mul_apply.mpr ⟨rfl, hP⟩) hd hin hok hw

theorem of_bot {Q : Outcome → Regs → σ → Assn} : OTri O w p (fun _ _ => ⊥) s Q :=
  fun _ _ _ _ _ _ h => h.elim

theorem of_wordFact {P : Regs → σ → Assn} {Q : Outcome → Regs → σ → Assn} {φ : Prop}
    (hφ : ∀ ρ ds, WordFact w (P ρ ds) φ) (ht : φ → OTri O w p P s Q) : OTri O w p P s Q := by
  intro st ds ω h hf c hP hd hin hok hw
  exact ht (hφ _ _ h c hP hok.addrOk st.mem hin.of_union_left hw.2) st ds ω h hf c hP hd hin hok hw

theorem of_pointsTo_words {P : Regs → σ → Assn} {Q : Outcome → Regs → σ → Assn} {a v : ℕ}
    (hP : ∀ ρ ds, P ρ ds ≤ (a ↦ v) * ⊤) (ht : a < 2 ^ w → v < 2 ^ w → OTri O w p P s Q) :
    OTri O w p P s Q :=
  of_wordFact (fun ρ ds => ((WordFact.pointsTo a v).mul_right ⊤).of_le (hP ρ ds))
    fun h => ht h.1 h.2

end OTri

/-! ### Expression evaluation outside `isPriv` -/

/-- Expression evaluation under owned cells `H`, guarding loads against `isPriv`. -/
def EvalsToO (isPriv : ℕ → Bool) (w : ℕ) (ρ : Regs) (H : Assn) (e : Expr) (v : ℕ) : Prop :=
  ∀ (st : State) (h : Heap) (c : ℤ), st.regs = ρ → (H * ⊤) h c → h.AddrOkO isPriv w →
    h.In st.mem → e.evalOut w isPriv st = some v

namespace EvalsToO

variable {isPriv : ℕ → Bool} {w : ℕ} {ρ : Regs} {H : Assn}

theorem of_le {H' : Assn} {e : Expr} {v : ℕ} (he : EvalsToO isPriv w ρ H e v) (hle : H' ≤ H * ⊤) :
    EvalsToO isPriv w ρ H' e v := by
  intro st h c hρ hH hok hin
  refine he st h c hρ ?_ hok hin
  have : H' * ⊤ ≤ H * ⊤ * ⊤ := Assn.mul_le_mul_of_le hle le_rfl
  rw [mul_assoc, Assn.top_mul_top] at this
  exact this _ _ hH

theorem mul_right {e : Expr} {v : ℕ} (he : EvalsToO isPriv w ρ H e v) (R : Assn) :
    EvalsToO isPriv w ρ (H * R) e v :=
  he.of_le (Assn.mul_le_mul_of_le le_rfl le_top)

theorem mul_left {e : Expr} {v : ℕ} (he : EvalsToO isPriv w ρ H e v) (R : Assn) :
    EvalsToO isPriv w ρ (R * H) e v := by
  rw [mul_comm]; exact he.mul_right R

theorem pure_credits {φ : Prop} {z : ℤ} {e : Expr} {v : ℕ} (he : φ → EvalsToO isPriv w ρ H e v) :
    EvalsToO isPriv w ρ (⌜φ⌝ * $ z * H) e v := by
  intro st h c hρ hx hok hin
  obtain ⟨h₁, h₂, c₁, c₂, hd, rfl, rfl, hx₁, -⟩ := hx
  have hφ := (Assn.pure_credits_apply.mp hx₁).1
  exact (he hφ).of_le (Assn.pure_credits_le_mul_top φ z H) st _ (c₁ + c₂) hρ
    ⟨h₁, h₂, c₁, c₂, hd, rfl, rfl, hx₁, trivial⟩ hok hin

theorem const {k : ℕ} (hk : k < 2 ^ w) : EvalsToO isPriv w ρ H (.const k) k :=
  fun _ _ _ _ _ _ _ => by simp [Expr.evalOut, hk]

theorem reg (r : ℕ) : EvalsToO isPriv w ρ H (.reg r) (ρ r) :=
  fun _ _ _ hρ _ _ _ => by simp [Expr.evalOut, hρ]

theorem reg_eq {r v : ℕ} (h : ρ r = v) : EvalsToO isPriv w ρ H (.reg r) v := h ▸ reg r

/-- A load of an owned cell `x ↦ v` automatically satisfies `isPriv x = false` via `AddrOkO`. -/
theorem load {a : Expr} {x v : ℕ} (ha : EvalsToO isPriv w ρ H a x) (hx : H ≤ (x ↦ v) * ⊤) :
    EvalsToO isPriv w ρ H (.load a) v := by
  intro st h c hρ hH hok hin
  have hax := ha st h c hρ hH hok hin
  obtain ⟨h₁, h₂, c₁, c₂, hd, rfl, rfl, hH₁, -⟩ := hH
  have hin₁ := ((Heap.in_union hd).mp hin).1
  have hok₁ := (Heap.addrOkO_union.mp hok).1
  obtain ⟨g₁, g₂, d₁, d₂, hdg, rfl, -, ⟨rfl, -⟩, -⟩ := hx _ _ hH₁
  have hcell := Heap.in_single.mp ((Heap.in_union hdg).mp hin₁).1
  have hpriv : isPriv x = false :=
    (Heap.addrOkO_single.mp (Heap.addrOkO_union.mp hok₁).1).2
  simp [Expr.evalOut, hax, hpriv, hcell]

theorem load_pointsTo {a : Expr} {x v : ℕ} {F : Assn} (ha : EvalsToO isPriv w ρ ((x ↦ v) * F) a x) :
    EvalsToO isPriv w ρ ((x ↦ v) * F) (.load a) v :=
  ha.load (Assn.mul_le_mul_of_le le_rfl le_top)

theorem bin {op : BinOp} {a b : Expr} {x y : ℕ} (ha : EvalsToO isPriv w ρ H a x)
    (hb : EvalsToO isPriv w ρ H b y) (hfit : op.eval x y < 2 ^ w) :
    EvalsToO isPriv w ρ H (.bin op a b) (op.eval x y) := by
  intro st h c hρ hH hok hin
  simp [Expr.evalOut, ha st h c hρ hH hok hin, hb st h c hρ hH hok hin, hfit]

theorem add {a b : Expr} {x y : ℕ} (ha : EvalsToO isPriv w ρ H a x) (hb : EvalsToO isPriv w ρ H b y)
    (hfit : x + y < 2 ^ w) : EvalsToO isPriv w ρ H (.bin .add a b) (x + y) :=
  bin (op := .add) ha hb hfit

theorem sub {a b : Expr} {x y : ℕ} (ha : EvalsToO isPriv w ρ H a x) (hb : EvalsToO isPriv w ρ H b y)
    (hfit : x - y < 2 ^ w) : EvalsToO isPriv w ρ H (.bin .sub a b) (x - y) :=
  bin (op := .sub) ha hb hfit

theorem mul {a b : Expr} {x y : ℕ} (ha : EvalsToO isPriv w ρ H a x) (hb : EvalsToO isPriv w ρ H b y)
    (hfit : x * y < 2 ^ w) : EvalsToO isPriv w ρ H (.bin .mul a b) (x * y) :=
  bin (op := .mul) ha hb hfit

theorem lt {a b : Expr} {x y : ℕ} (ha : EvalsToO isPriv w ρ H a x) (hb : EvalsToO isPriv w ρ H b y)
    (hw : 1 < 2 ^ w) : EvalsToO isPriv w ρ H (.bin .lt a b) (if x < y then 1 else 0) :=
  bin (op := .lt) ha hb (by simp only [BinOp.eval]; split_ifs <;> omega)

theorem eq {a b : Expr} {x y : ℕ} (ha : EvalsToO isPriv w ρ H a x) (hb : EvalsToO isPriv w ρ H b y)
    (hw : 1 < 2 ^ w) : EvalsToO isPriv w ρ H (.bin .eq a b) (if x = y then 1 else 0) :=
  bin (op := .eq) ha hb (by simp only [BinOp.eval]; split_ifs <;> omega)

theorem congr_val {e : Expr} {v v' : ℕ} (he : EvalsToO isPriv w ρ H e v) (hv : v = v') :
    EvalsToO isPriv w ρ H e v' := hv ▸ he

theorem eval {e : Expr} {v : ℕ} (he : EvalsToO isPriv w ρ H e v) {st : State} {h : Heap} {c : ℤ}
    (hρ : st.regs = ρ) (hH : H h c) (hok : h.AddrOkO isPriv w) (hin : h.In st.mem) :
    e.evalOut w isPriv st = some v :=
  he st h c hρ (Assn.le_mul_top H h c hH) hok hin

end EvalsToO

/-- `EvalsToO` in the states of a triple (where registers, memory, and owned addresses are words). -/
def EvalsToOW (isPriv : ℕ → Bool) (w : ℕ) (ρ : Regs) (H : Assn) (e : Expr) (v : ℕ) : Prop :=
  ∀ (st : State) (h : Heap) (c : ℤ), st.regs = ρ → WordsOk w st → (H * ⊤) h c →
    h.AddrOkO isPriv w → h.In st.mem → e.evalOut w isPriv st = some v

theorem EvalsToO.words {isPriv : ℕ → Bool} {w : ℕ} {ρ : Regs} {H : Assn} {e : Expr} {v : ℕ}
    (he : EvalsToO isPriv w ρ H e v) : EvalsToOW isPriv w ρ H e v :=
  fun st h c hρ _ hH hok hin => he st h c hρ hH hok hin

namespace EvalsToOW

variable {isPriv : ℕ → Bool} {w : ℕ} {ρ : Regs} {H : Assn}

theorem of_words {e : Expr} {v : ℕ}
    (he : (∀ r, ρ r < 2 ^ w) → WordsOf w H → EvalsToO isPriv w ρ H e v) :
    EvalsToOW isPriv w ρ H e v := by
  intro st h c hρ hw hH hok hin
  exact he (hρ ▸ hw.1) (fun φ hφ => (hφ.mul_right ⊤) h c hH hok.addrOk st.mem hin hw.2)
    st h c hρ hH hok hin

theorem of_le {H' : Assn} {e : Expr} {v : ℕ} (he : EvalsToOW isPriv w ρ H e v)
    (hle : H' ≤ H * ⊤) : EvalsToOW isPriv w ρ H' e v := by
  intro st h c hρ hw hH hok hin
  refine he st h c hρ hw ?_ hok hin
  have : H' * ⊤ ≤ H * ⊤ * ⊤ := Assn.mul_le_mul_of_le hle le_rfl
  rw [mul_assoc, Assn.top_mul_top] at this
  exact this _ _ hH

theorem bin {op : BinOp} {a b : Expr} {x y : ℕ} (ha : EvalsToOW isPriv w ρ H a x)
    (hb : EvalsToOW isPriv w ρ H b y) (hfit : op.eval x y < 2 ^ w) :
    EvalsToOW isPriv w ρ H (.bin op a b) (op.eval x y) := by
  intro st h c hρ hw hH hok hin
  simp [Expr.evalOut, ha st h c hρ hw hH hok hin, hb st h c hρ hw hH hok hin, hfit]

theorem lt {a b : Expr} {x y : ℕ} (ha : EvalsToOW isPriv w ρ H a x)
    (hb : EvalsToOW isPriv w ρ H b y) (hw : 1 < 2 ^ w) :
    EvalsToOW isPriv w ρ H (.bin .lt a b) (if x < y then 1 else 0) :=
  bin (op := .lt) ha hb (by simp only [BinOp.eval]; split_ifs <;> omega)

theorem eval {e : Expr} {v : ℕ} (he : EvalsToOW isPriv w ρ H e v) {st : State} {h : Heap} {c : ℤ}
    (hρ : st.regs = ρ) (hw : WordsOk w st) (hH : H h c) (hok : h.AddrOkO isPriv w)
    (hin : h.In st.mem) : e.evalOut w isPriv st = some v :=
  he st h c hρ hw (Assn.le_mul_top H h c hH) hok hin

end EvalsToOW

/-- Argument-list evaluation outside `isPriv`. -/
def EvalsArgsO (isPriv : ℕ → Bool) (w : ℕ) (ρ : Regs) (H : Assn) (args : List Expr)
    (vs : List ℕ) : Prop :=
  ∀ (st : State) (h : Heap) (c : ℤ), st.regs = ρ → (H * ⊤) h c → h.AddrOkO isPriv w →
    h.In st.mem → evalArgsOut w isPriv st args = some vs

namespace EvalsArgsO

variable {isPriv : ℕ → Bool} {w : ℕ} {ρ : Regs} {H : Assn}

theorem nil : EvalsArgsO isPriv w ρ H [] [] := fun _ _ _ _ _ _ _ => rfl

theorem cons {e : Expr} {es : List Expr} {v : ℕ} {vs : List ℕ} (he : EvalsToO isPriv w ρ H e v)
    (hes : EvalsArgsO isPriv w ρ H es vs) : EvalsArgsO isPriv w ρ H (e :: es) (v :: vs) := by
  intro st h c hρ hH hok hin
  simp [evalArgsOut, he st h c hρ hH hok hin, hes st h c hρ hH hok hin]

theorem of_le {H' : Assn} {args : List Expr} {vs : List ℕ} (ha : EvalsArgsO isPriv w ρ H args vs)
    (hle : H' ≤ H * ⊤) : EvalsArgsO isPriv w ρ H' args vs := by
  intro st h c hρ hH hok hin
  refine ha st h c hρ ?_ hok hin
  have : H' * ⊤ ≤ H * ⊤ * ⊤ := Assn.mul_le_mul_of_le hle le_rfl
  rw [mul_assoc, Assn.top_mul_top] at this
  exact this _ _ hH

theorem eval {args : List Expr} {vs : List ℕ} (ha : EvalsArgsO isPriv w ρ H args vs) {st : State}
    {h : Heap} {c : ℤ} (hρ : st.regs = ρ) (hH : H h c) (hok : h.AddrOkO isPriv w)
    (hin : h.In st.mem) : evalArgsOut w isPriv st args = some vs :=
  ha st h c hρ (Assn.le_mul_top H h c hH) hok hin

end EvalsArgsO

/-! ### Statement rules for `OTri` -/

/-- The oracle postcondition that is `N` on a normal end and `R u` on a return with value `u`. -/
def outcomePostO {σ : Type} (N : Regs → σ → Assn) (R : ℕ → Regs → σ → Assn) :
    Outcome → Regs → σ → Assn
  | .normal, ρ, ds => N ρ ds
  | .returned u, ρ, ds => R u ρ ds

@[simp] theorem outcomePostO_normal {σ : Type} (N : Regs → σ → Assn) (R : ℕ → Regs → σ → Assn)
    (ρ : Regs) (ds : σ) : outcomePostO N R .normal ρ ds = N ρ ds := rfl

@[simp] theorem outcomePostO_returned {σ : Type} (N : Regs → σ → Assn) (R : ℕ → Regs → σ → Assn)
    (u : ℕ) (ρ : Regs) (ds : σ) : outcomePostO N R (.returned u) ρ ds = R u ρ ds := rfl

namespace OTri

variable {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program}

private theorem sub_sub_sub_o (c₀ c k : ℤ) : c₀ - k - (c - k) = c₀ - c := by ring

private theorem in_update_o {x v₀ v : ℕ} {g : Heap} {mem : ℕ → ℕ}
    (hin : ((Heap.single x v₀).union g).In mem) (hd : (Heap.single x v₀).Disjoint g) :
    ((Heap.single x v).union g).In (Function.update mem x v) := by
  have hgx : g x = none := Heap.disjoint_single_left.mp hd
  have hing := ((Heap.in_union hd).mp hin).2
  intro a u ha
  by_cases hax : a = x
  · subst hax
    rw [Heap.union_apply_of_some (Heap.single_apply_self a v)] at ha
    cases ha; simp
  · rw [Heap.union_apply_of_none (Heap.single_apply_of_ne hax)] at ha
    rw [Function.update_of_ne hax]; exact hing a u ha

theorem nop {ρ : Regs} {ds : σ} {c : ℤ} {H : Assn} :
    OTri O w p (fun ρ' ds' => ⌜ρ' = ρ ∧ ds' = ds⌝ * $ c * H) .nop
      (fun o ρ' ds' => ⌜o = .normal ∧ ρ' = ρ ∧ ds' = ds⌝ * $ (c - 1) * H) := by
  intro st ds₀ ω h hf c₀ hpre hd hin hok _
  obtain ⟨⟨rfl, rfl⟩, hH⟩ := Assn.pure_credits_apply.mp hpre
  refine ⟨.normal, st, ds₀, 1, h, c₀ - 1, runsO_nop_iff.mpr ⟨rfl, rfl, rfl, rfl⟩, ?_, hd, hin, hok,
    by push_cast; omega⟩
  exact Assn.le_mul_gc _ _ _
    (Assn.pure_credits_apply.mpr ⟨⟨rfl, rfl, rfl⟩, by rwa [sub_sub_sub_o]⟩)

theorem assign {ρ : Regs} {ds : σ} {c : ℤ} {H : Assn} {r : ℕ} {e : Expr} {v : ℕ}
    (he : EvalsToO O.isPriv w ρ H e v) :
    OTri O w p (fun ρ' ds' => ⌜ρ' = ρ ∧ ds' = ds⌝ * $ c * H) (.assign r e)
      (fun o ρ' ds' => ⌜o = .normal ∧ ρ' = Function.update ρ r v ∧ ds' = ds⌝ *
        $ (c - (e.size + 1)) * H) := by
  intro st ds₀ ω h hf c₀ hpre hd hin hok _
  obtain ⟨⟨rfl, rfl⟩, hH⟩ := Assn.pure_credits_apply.mp hpre
  refine ⟨.normal, { st with regs := Function.update st.regs r v }, ds₀, e.size + 1, h,
    c₀ - (e.size + 1),
    runsO_assign_iff.mpr ⟨v, he.eval rfl hH hok hin.of_union_left, rfl, rfl, rfl, rfl⟩,
    ?_, hd, hin, hok, by push_cast; omega⟩
  exact Assn.le_mul_gc _ _ _
    (Assn.pure_credits_apply.mpr ⟨⟨rfl, rfl, rfl⟩, by rwa [sub_sub_sub_o]⟩)

theorem store {ρ : Regs} {ds : σ} {c : ℤ} {H : Assn} {a e : Expr} {x v₀ v : ℕ}
    (ha : EvalsToO O.isPriv w ρ ((x ↦ v₀) * H) a x)
    (he : EvalsToO O.isPriv w ρ ((x ↦ v₀) * H) e v) :
    OTri O w p (fun ρ' ds' => ⌜ρ' = ρ ∧ ds' = ds⌝ * $ c * ((x ↦ v₀) * H)) (.store a e)
      (fun o ρ' ds' => ⌜o = .normal ∧ ρ' = ρ ∧ ds' = ds⌝ * $ (c - (a.size + e.size + 1)) *
        ((x ↦ v) * H)) := by
  intro st ds₀ ω h hf c₀ hpre hd hin hok _
  obtain ⟨⟨rfl, rfl⟩, hH⟩ := Assn.pure_credits_apply.mp hpre
  have hax := ha.eval rfl hH hok hin.of_union_left
  have hev := he.eval rfl hH hok hin.of_union_left
  obtain ⟨h₁, h₂, c₁, c₂, hd₁₂, rfl, hc, ⟨rfl, rfl⟩, hH₂⟩ := hH
  have hd' := Heap.disjoint_union_left.mp hd
  have hok' := Heap.addrOkO_union.mp hok
  have hokx := Heap.addrOkO_single.mp hok'.1
  have hxg : (h₂.union hf) x = none :=
    Heap.union_eq_none.mpr ⟨Heap.disjoint_single_left.mp hd₁₂, Heap.disjoint_single_left.mp hd'.1⟩
  refine ⟨.normal, { st with mem := Function.update st.mem x v }, ds₀, a.size + e.size + 1,
    (Heap.single x v).union h₂, c₀ - (a.size + e.size + 1),
    runsO_store_iff.mpr ⟨x, v, hax, hev, hokx.2, rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_,
    by push_cast; omega⟩
  · refine Assn.le_mul_gc _ _ _ (Assn.pure_credits_apply.mpr ⟨⟨rfl, rfl, rfl⟩, ?_⟩)
    refine ⟨Heap.single x v, h₂, 0, c₂, Heap.disjoint_single_left.mpr
      (Heap.disjoint_single_left.mp hd₁₂), rfl, ?_, ⟨rfl, rfl⟩, hH₂⟩
    rw [sub_sub_sub_o]; omega
  · exact Heap.disjoint_union_left.mpr
      ⟨Heap.disjoint_single_left.mpr (Heap.disjoint_single_left.mp hd'.1), hd'.2⟩
  · rw [Heap.union_assoc] at hin ⊢
    exact in_update_o hin (Heap.disjoint_single_left.mpr hxg)
  · exact Heap.addrOkO_union.mpr ⟨Heap.addrOkO_single.mpr hokx, hok'.2⟩

theorem rand {ρ : Regs} {ds : σ} {c : ℤ} {H : Assn} {r : ℕ} :
    OTri O w p (fun ρ' ds' => ⌜ρ' = ρ ∧ ds' = ds⌝ * $ c * H) (.rand r)
      (fun o ρ' ds' => ⨆ u, ⌜o = .normal ∧ u < 2 ^ w ∧ ρ' = Function.update ρ r u ∧ ds' = ds⌝ *
        $ (c - 1) * H) := by
  intro st ds₀ ω h hf c₀ hpre hd hin hok _
  obtain ⟨⟨rfl, rfl⟩, hH⟩ := Assn.pure_credits_apply.mp hpre
  refine ⟨.normal,
    { st with regs := Function.update st.regs r (readWord ω st.pos w), pos := st.pos + w }, ds₀,
    1, h, c₀ - 1, runsO_rand_iff.mpr ⟨rfl, rfl, rfl, rfl⟩, ?_, hd, hin, hok, by push_cast; omega⟩
  refine Assn.le_mul_gc _ _ _ ((Assn.iSup_apply _ _ _).mpr ⟨readWord ω st.pos w, ?_⟩)
  exact Assn.pure_credits_apply.mpr ⟨⟨rfl, readWord_lt_o _ _ _, rfl, rfl⟩, by rwa [sub_sub_sub_o]⟩

theorem ret {ρ : Regs} {ds : σ} {c : ℤ} {H : Assn} {e : Expr} {v : ℕ}
    (he : EvalsToO O.isPriv w ρ H e v) :
    OTri O w p (fun ρ' ds' => ⌜ρ' = ρ ∧ ds' = ds⌝ * $ c * H) (.ret e)
      (fun o ρ' ds' => ⌜o = .returned v ∧ ρ' = ρ ∧ ds' = ds⌝ * $ (c - (e.size + 1)) * H) := by
  intro st ds₀ ω h hf c₀ hpre hd hin hok _
  obtain ⟨⟨rfl, rfl⟩, hH⟩ := Assn.pure_credits_apply.mp hpre
  refine ⟨.returned v, st, ds₀, e.size + 1, h, c₀ - (e.size + 1),
    runsO_ret_iff.mpr ⟨v, he.eval rfl hH hok hin.of_union_left, rfl, rfl, rfl, rfl⟩,
    ?_, hd, hin, hok, by push_cast; omega⟩
  exact Assn.le_mul_gc _ _ _
    (Assn.pure_credits_apply.mpr ⟨⟨rfl, rfl, rfl⟩, by rwa [sub_sub_sub_o]⟩)

theorem seq {s t : Stmt} {P : Regs → σ → Assn} {R Q : Outcome → Regs → σ → Assn}
    (h₁ : OTri O w p P s R) (h₂ : OTri O w p (R .normal) t Q)
    (hret : ∀ v ρ ds, R (.returned v) ρ ds ≤ Q (.returned v) ρ ds * Assn.gc) :
    OTri O w p (fun ρ ds => $ 1 * P ρ ds) (.seq s t) Q := by
  intro st ds ω h hf c hpre hd hin hok hw
  have hP := Assn.credits_mul_apply.mp hpre
  obtain ⟨o₁, st₁, ds₁, k₁, h₁', c₁, hrun₁, hq₁, hd₁, hin₁, hok₁, hk₁⟩ :=
    h₁ st ds ω h hf (c - 1) hP hd hin hok hw
  cases o₁ with
  | returned v =>
    refine ⟨.returned v, st₁, ds₁, k₁ + 1, h₁', c₁,
      runsO_seq_iff.mpr (Or.inl ⟨v, k₁, hrun₁, rfl, rfl⟩), ?_, hd₁, hin₁, hok₁, by push_cast; omega⟩
    rw [← Assn.mul_gc_mul_gc]
    exact Assn.mul_le_mul_of_le (hret v _ _) le_rfl _ _ hq₁
  | normal =>
    obtain ⟨o₂, st₂, ds₂, k₂, h₂', c₂, hrun₂, hq₂, hd₂, hin₂, hok₂, hk₂⟩ :=
      h₂.gc_pre st₁ ds₁ ω h₁' hf c₁ hq₁ hd₁ hin₁ hok₁ (RunsO.wordsOk hrun₁ hw).1
    exact ⟨o₂, st₂, ds₂, k₁ + k₂ + 1, h₂', c₂,
      runsO_seq_iff.mpr (Or.inr ⟨st₁, ds₁, k₁, k₂, hrun₁, hrun₂, rfl⟩), hq₂, hd₂, hin₂, hok₂,
      by push_cast; omega⟩

theorem seq_normal {s t : Stmt} {P R : Regs → σ → Assn} {Q : Outcome → Regs → σ → Assn}
    (h₁ : OTri O w p P s fun o ρ ds => ⌜o = .normal⌝ * R ρ ds) (h₂ : OTri O w p R t Q) :
    OTri O w p (fun ρ ds => $ 1 * P ρ ds) (.seq s t) Q := by
  refine seq h₁ (h₂.mono_pre fun ρ ds => ?_) fun v ρ ds => ?_
  · exact Assn.pure_mul_le.mpr fun _ => le_rfl
  · exact Assn.pure_mul_le.mpr fun h => absurd h (by simp)

theorem cond {ρ : Regs} {ds : σ} {c : ℤ} {H : Assn} {e : Expr} {v : ℕ} {s t : Stmt}
    {Q : Outcome → Regs → σ → Assn} (he : EvalsToO O.isPriv w ρ H e v)
    (hs : v ≠ 0 → OTri O w p (fun ρ' ds' => ⌜ρ' = ρ ∧ ds' = ds⌝ * $ (c - (e.size + 1)) * H) s Q)
    (ht : v = 0 → OTri O w p (fun ρ' ds' => ⌜ρ' = ρ ∧ ds' = ds⌝ * $ (c - (e.size + 1)) * H) t Q) :
    OTri O w p (fun ρ' ds' => ⌜ρ' = ρ ∧ ds' = ds⌝ * $ c * H) (.cond e s t) Q := by
  intro st ds₀ ω h hf c₀ hpre hd hin hok hw
  obtain ⟨⟨hρ, hds⟩, hH⟩ := Assn.pure_credits_apply.mp hpre
  have hev := he.eval hρ hH hok hin.of_union_left
  have hpre' : (⌜st.regs = ρ ∧ ds₀ = ds⌝ * $ (c - (e.size + 1)) * H) h (c₀ - (e.size + 1)) :=
    Assn.pure_credits_apply.mpr ⟨⟨hρ, hds⟩, by rwa [sub_sub_sub_o]⟩
  have hbr : OTri O w p (fun ρ' ds' => ⌜ρ' = ρ ∧ ds' = ds⌝ * $ (c - (e.size + 1)) * H)
      (if v = 0 then t else s) Q := by
    by_cases hv : v = 0
    · simpa [hv] using ht hv
    · simpa [hv] using hs hv
  obtain ⟨o, st', ds', k, h', c', hrun, hq, hd', hin', hok', hk⟩ :=
    hbr st ds₀ ω h hf _ hpre' hd hin hok hw
  exact ⟨o, st', ds', e.size + k + 1, h', c', runsO_cond_iff.mpr ⟨v, k, hev, hrun, rfl⟩, hq,
    hd', hin', hok', by push_cast; omega⟩

/-- **The loop rule** for oracle triples with `EvalsToOW`. -/
theorem loop_words {α : Sort*} {e : Expr} {body : Stmt} (μ : α → ℕ) (I : α → Regs → σ → Assn)
    {Q : Outcome → Regs → σ → Assn}
    (hI : ∀ a ρ ds, ∃ v, EvalsToOW O.isPriv w ρ (I a ρ ds) e v ∧
      (v = 0 → $ (-(e.size + 1)) * I a ρ ds ≤ Q .normal ρ ds * Assn.gc) ∧
      (v ≠ 0 → OTri O w p (fun ρ' ds' => ⌜ρ' = ρ ∧ ds' = ds⌝ * $ (-(e.size + 1)) * I a ρ ds) body
        (outcomePostO (fun ρ' ds' => ⨆ b, ⌜μ b < μ a⌝ * I b ρ' ds') fun u => Q (.returned u)))) :
    OTri O w p (fun ρ ds => ⨆ a, I a ρ ds) (.loop e body) Q := by
  suffices H : ∀ n a, μ a = n → OTri O w p (I a) (.loop e body) Q from
    exists_pre fun a => H _ a rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rintro a rfl st ds ω h hf c hIa hd hin hok hw
  obtain ⟨v, hev, hz, hnz⟩ := hI a st.regs ds
  have hval := hev.eval rfl hw hIa hok hin.of_union_left
  have hpay : ($ (-(e.size + 1)) * I a st.regs ds) h (c - (e.size + 1)) :=
    Assn.credits_mul_apply.mpr (by rwa [show c - (e.size + 1) - -(e.size + 1 : ℤ) = c by ring])
  by_cases hv : v = 0
  · subst hv
    exact ⟨.normal, st, ds, e.size + 1, h, c - (e.size + 1),
      runsO_loop_iff.mpr (Or.inl ⟨hval, rfl, rfl, rfl, rfl⟩), hz rfl _ _ hpay, hd, hin, hok,
      by push_cast; omega⟩
  · have hpre : (⌜st.regs = st.regs ∧ ds = ds⌝ * $ (-(e.size + 1)) * I a st.regs ds) h
        (c - (e.size + 1)) := by
      rw [mul_assoc]; exact Assn.pure_mul_apply.mpr ⟨⟨rfl, rfl⟩, hpay⟩
    obtain ⟨o₁, st₁, ds₁, k₁, h₁, c₁, hrun₁, hq₁, hd₁, hin₁, hok₁, hk₁⟩ :=
      hnz hv st ds ω h hf _ hpre hd hin hok hw
    cases o₁ with
    | returned u =>
      exact ⟨.returned u, st₁, ds₁, e.size + k₁ + 1, h₁, c₁,
        runsO_loop_iff.mpr (Or.inr (Or.inl ⟨v, u, k₁, hval, hv, hrun₁, rfl, rfl⟩)), hq₁, hd₁,
        hin₁, hok₁, by push_cast; omega⟩
    | normal =>
      have hnext : OTri O w p (fun ρ ds' => (⨆ b, ⌜μ b < μ a⌝ * I b ρ ds') * Assn.gc)
          (.loop e body) Q :=
        gc_pre (exists_pre fun b => pure_pre fun hlt => ih (μ b) hlt b rfl)
      obtain ⟨o₂, st₂, ds₂, k₂, h₂, c₂, hrun₂, hq₂, hd₂, hin₂, hok₂, hk₂⟩ :=
        hnext st₁ ds₁ ω h₁ hf c₁ hq₁ hd₁ hin₁ hok₁ (RunsO.wordsOk hrun₁ hw).1
      exact ⟨o₂, st₂, ds₂, e.size + k₁ + k₂ + 1, h₂, c₂,
        runsO_loop_iff.mpr (Or.inr (Or.inr ⟨v, st₁, ds₁, k₁, k₂, hval, hv, hrun₁, hrun₂, rfl⟩)),
        hq₂, hd₂, hin₂, hok₂, by push_cast; omega⟩

theorem loop {α : Sort*} {e : Expr} {body : Stmt} (μ : α → ℕ) (I : α → Regs → σ → Assn)
    {Q : Outcome → Regs → σ → Assn}
    (hI : ∀ a ρ ds, ∃ v, EvalsToO O.isPriv w ρ (I a ρ ds) e v ∧
      (v = 0 → $ (-(e.size + 1)) * I a ρ ds ≤ Q .normal ρ ds * Assn.gc) ∧
      (v ≠ 0 → OTri O w p (fun ρ' ds' => ⌜ρ' = ρ ∧ ds' = ds⌝ * $ (-(e.size + 1)) * I a ρ ds) body
        (outcomePostO (fun ρ' ds' => ⨆ b, ⌜μ b < μ a⌝ * I b ρ' ds') fun u => Q (.returned u)))) :
    OTri O w p (fun ρ ds => ⨆ a, I a ρ ds) (.loop e body) Q :=
  loop_words μ I fun a ρ ds => (hI a ρ ds).imp fun _ h => ⟨h.1.words, h.2⟩

theorem loop_nat {e : Expr} {body : Stmt} (I : ℕ → Regs → σ → Assn)
    {Q : Outcome → Regs → σ → Assn}
    (hI : ∀ n ρ ds, ∃ v, EvalsToO O.isPriv w ρ (I n ρ ds) e v ∧
      (v = 0 → $ (-(e.size + 1)) * I n ρ ds ≤ Q .normal ρ ds * Assn.gc) ∧
      (v ≠ 0 → OTri O w p (fun ρ' ds' => ⌜ρ' = ρ ∧ ds' = ds⌝ * $ (-(e.size + 1)) * I n ρ ds) body
        (outcomePostO (fun ρ' ds' => ⨆ m, ⌜m < n⌝ * I m ρ' ds') fun u => Q (.returned u)))) :
    OTri O w p (fun ρ ds => ⨆ n, I n ρ ds) (.loop e body) Q :=
  loop id I hI

theorem of_runs_le {s s' : Stmt} {P : Regs → σ → Assn} {Q : Outcome → Regs → σ → Assn} (d : ℕ)
    (h : OTri O w p P s' Q)
    (hrun : ∀ ω st ds o st' ds' k, RunsO O w p ω s' st ds o st' ds' k →
      ∃ k', RunsO O w p ω s st ds o st' ds' k' ∧ k' ≤ k + d) :
    OTri O w p (fun ρ ds => $ (d : ℤ) * P ρ ds) s Q := by
  intro st ds ω h₀ hf c hpre hd hin hok hw
  obtain ⟨o, st', ds', k, h', c', hr, hq, hd', hin', hok', hk⟩ :=
    h st ds ω h₀ hf (c - d) (Assn.credits_mul_apply.mp hpre) hd hin hok hw
  obtain ⟨k', hr', hk'⟩ := hrun ω st ds o st' ds' k hr
  exact ⟨o, st', ds', k', h', c', hr', hq, hd', hin', hok', by omega⟩

theorem seq_assoc {a b t : Stmt} {P : Regs → σ → Assn} {Q : Outcome → Regs → σ → Assn}
    (h : OTri O w p P (.seq a (.seq b t)) Q) :
    OTri O w p (fun ρ ds => $ ((1 : ℕ) : ℤ) * P ρ ds) (.seq (.seq a b) t) Q := by
  refine of_runs_le 1 h fun ω st ds o st' ds' k hr => ?_
  rcases runsO_seq_iff.mp hr with ⟨v, c₁, hr₁, rfl, rfl⟩ | ⟨st₁, ds₁, c₁, c₂, hr₁, hr₂, rfl⟩
  · exact ⟨c₁ + 1 + 1, runsO_seq_iff.mpr (Or.inl ⟨v, c₁ + 1,
      runsO_seq_iff.mpr (Or.inl ⟨v, c₁, hr₁, rfl, rfl⟩), rfl, rfl⟩), le_rfl⟩
  · rcases runsO_seq_iff.mp hr₂ with ⟨v, c₃, hr₃, rfl, rfl⟩ | ⟨st₂, ds₂, c₃, c₄, hr₃, hr₄, rfl⟩
    · exact ⟨c₁ + c₃ + 1 + 1, runsO_seq_iff.mpr (Or.inl ⟨v, c₁ + c₃ + 1,
        runsO_seq_iff.mpr (Or.inr ⟨st₁, ds₁, c₁, c₃, hr₁, hr₃, rfl⟩), rfl, rfl⟩), by omega⟩
    · exact ⟨c₁ + c₃ + 1 + c₄ + 1, runsO_seq_iff.mpr (Or.inr ⟨st₂, ds₂, c₁ + c₃ + 1, c₄,
        runsO_seq_iff.mpr (Or.inr ⟨st₁, ds₁, c₁, c₃, hr₁, hr₃, rfl⟩), hr₄, rfl⟩), by omega⟩

theorem seq_cond {e : Expr} {s₁ s₂ t : Stmt} {ρ : Regs} {ds : σ} {c : ℤ} {H : Assn} {v : ℕ}
    {Q : Outcome → Regs → σ → Assn} (he : EvalsToO O.isPriv w ρ H e v)
    (h₁ : v ≠ 0 → OTri O w p (fun ρ' ds' => ⌜ρ' = ρ ∧ ds' = ds⌝ * $ (c - (e.size + 1)) * H)
      (.seq s₁ t) Q)
    (h₂ : v = 0 → OTri O w p (fun ρ' ds' => ⌜ρ' = ρ ∧ ds' = ds⌝ * $ (c - (e.size + 1)) * H)
      (.seq s₂ t) Q) :
    OTri O w p (fun ρ' ds' => ⌜ρ' = ρ ∧ ds' = ds⌝ * $ c * H) (.seq (.cond e s₁ s₂) t) Q := by
  intro st ds₀ ω h hf c₀ hpre hd hin hok hw
  obtain ⟨⟨hρ, hds⟩, hH⟩ := Assn.pure_credits_apply.mp hpre
  have hev := he.eval hρ hH hok hin.of_union_left
  have hpre' : (⌜st.regs = ρ ∧ ds₀ = ds⌝ * $ (c - (e.size + 1)) * H) h (c₀ - (e.size + 1)) :=
    Assn.pure_credits_apply.mpr ⟨⟨hρ, hds⟩, by rwa [sub_sub_sub_o]⟩
  have hbr : OTri O w p (fun ρ' ds' => ⌜ρ' = ρ ∧ ds' = ds⌝ * $ (c - (e.size + 1)) * H)
      (.seq (if v = 0 then s₂ else s₁) t) Q := by
    by_cases hv : v = 0
    · simpa [hv] using h₂ hv
    · simpa [hv] using h₁ hv
  obtain ⟨o, st', ds', k, h', c', hrun, hq, hd', hin', hok', hk⟩ :=
    hbr st ds₀ ω h hf _ hpre' hd hin hok hw
  refine ⟨o, st', ds', k + e.size + 1, h', c', ?_, hq, hd', hin', hok', by push_cast; omega⟩
  rcases runsO_seq_iff.mp hrun with ⟨u, k₁, hr₁, rfl, rfl⟩ | ⟨st₁, ds₁, k₁, k₂, hr₁, hr₂, rfl⟩
  · exact runsO_seq_iff.mpr (Or.inl ⟨u, e.size + k₁ + 1, runsO_cond_iff.mpr ⟨v, k₁, hev, hr₁, rfl⟩,
      rfl, by omega⟩)
  · exact runsO_seq_iff.mpr (Or.inr ⟨st₁, ds₁, e.size + k₁ + 1, k₂,
      runsO_cond_iff.mpr ⟨v, k₁, hev, hr₁, rfl⟩, hr₂, by omega⟩)

end OTri

end WordRAM
