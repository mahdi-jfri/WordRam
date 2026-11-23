module

public import WordRAM.Sep.Assn
public import WordRAM.Exec

/-!
# The triple of the separation logic

`Tri w p P s Q` says what statement `s` does to the cells and credits that its pre `P` owns.
From every state whose memory holds the owned cells `h` and any other cells `hf` (the *frame*),
the statement ends; the cells `hf` are as before; the owned cells and the credits left satisfy
the post (with some garbage); and the steps taken plus the credits left are at most the credits
at the start. The pre and the post also see the registers.

Two facts of the machine are part of the triple, so that no specification has to say them:
every register and every memory cell holds a word (`WordsOk`), and every owned address is a word
(`Heap.AddrOk`). The first is kept by every run (`Runs.wordsOk`), so the post of the triple needs
no clause for it.

This file gives the triple, `Runs.wordsOk`, and the structural rules: consequence with the affine
entailment, frame, extraction of pure facts, of `⨆` and of the registers from the pre, and the
word facts (`WordFact`, `Tri.of_wordFact`).
-/

@[expose] public section

open WordRAM.Sep

namespace WordRAM

/-- The registers of the running procedure. -/
abbrev Regs := ℕ → ℕ

/-- Every register and every memory cell holds a word at word size `w`. -/
def WordsOk (w : ℕ) (st : State) : Prop := (∀ r, st.regs r < 2 ^ w) ∧ ∀ a, st.mem a < 2 ^ w

private theorem readWord_lt (ω : ℕ → Bool) (pos w : ℕ) : readWord ω pos w < 2 ^ w := by
  induction w generalizing pos with
  | zero => simp [readWord]
  | succ w ih =>
    have := ih (pos + 1)
    simp only [readWord, pow_succ']
    split_ifs <;> omega

private theorem update_lt {w : ℕ} {f : ℕ → ℕ} (hf : ∀ r, f r < 2 ^ w) {v : ℕ} (hv : v < 2 ^ w)
    (r : ℕ) : ∀ x, Function.update f r v x < 2 ^ w := by
  intro x
  by_cases hx : x = r
  · subst hx; simpa using hv
  · simpa [Function.update_of_ne hx] using hf x

/-- A run keeps every register and every memory cell a word, and the value it returns is a
word. -/
theorem Runs.wordsOk {w : ℕ} {p : Program} {ω : ℕ → Bool} :
    ∀ {k : ℕ} {s : Stmt} {st : State} {o : Outcome} {st' : State},
      Runs w p ω s st o st' k → WordsOk w st → WordsOk w st' ∧ o.value < 2 ^ w := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro s st o st' hrun hw
  have hpos : (0 : ℕ) < 2 ^ w := Nat.two_pow_pos w
  cases s with
  | nop =>
    obtain ⟨rfl, rfl, rfl⟩ := runs_nop_iff.mp hrun
    exact ⟨hw, hpos⟩
  | assign r e =>
    obtain ⟨v, he, rfl, rfl, rfl⟩ := runs_assign_iff.mp hrun
    exact ⟨⟨update_lt hw.1 (Expr.eval_lt hw.1 hw.2 he) r, hw.2⟩, hpos⟩
  | store a e =>
    obtain ⟨x, v, -, he, rfl, rfl, rfl⟩ := runs_store_iff.mp hrun
    exact ⟨⟨hw.1, update_lt hw.2 (Expr.eval_lt hw.1 hw.2 he) x⟩, hpos⟩
  | rand r =>
    obtain ⟨rfl, rfl, rfl⟩ := runs_rand_iff.mp hrun
    exact ⟨⟨update_lt hw.1 (readWord_lt _ _ _) r, hw.2⟩, hpos⟩
  | seq s t =>
    rcases runs_seq_iff.mp hrun with ⟨v, c₁, h₁, rfl, rfl⟩ | ⟨st₁, c₁, c₂, h₁, h₂, rfl⟩
    · exact ih c₁ (by omega) h₁ hw
    · exact ih c₂ (by omega) h₂ (ih c₁ (by omega) h₁ hw).1
  | cond e s t =>
    obtain ⟨v, c₁, -, h₁, rfl⟩ := runs_cond_iff.mp hrun
    exact ih c₁ (by omega) h₁ hw
  | loop e body =>
    rcases runs_loop_iff.mp hrun with ⟨-, rfl, rfl, rfl⟩ | ⟨v, u, c₁, -, -, h₁, rfl, rfl⟩ |
      ⟨v, st₁, c₁, c₂, -, -, h₁, h₂, rfl⟩
    · exact ⟨hw, hpos⟩
    · exact ih c₁ (by omega) h₁ hw
    · exact ih c₂ (by omega) h₂ (ih c₁ (by omega) h₁ hw).1
  | call r f args =>
    obtain ⟨vs, body, o₁, st₁, c₁, hargs, -, h₁, rfl, rfl, rfl⟩ := runs_call_iff.mp hrun
    have hvs := evalArgs_lt hw.1 hw.2 hargs
    have hstart : WordsOk w (startState vs st.mem st.pos) := by
      refine ⟨fun i => ?_, hw.2⟩
      simp only [startState]
      rcases Nat.lt_or_ge i vs.length with hi | hi
      · rw [List.getD_eq_getElem _ _ hi]; exact hvs _ (List.getElem_mem hi)
      · rw [List.getD_eq_default _ _ hi]; exact hpos
    obtain ⟨hw₁, hv₁⟩ := ih c₁ (by omega) h₁ hstart
    exact ⟨⟨update_lt hw.1 hv₁ r, hw₁.2⟩, hpos⟩
  | ret e =>
    obtain ⟨v, he, rfl, rfl, rfl⟩ := runs_ret_iff.mp hrun
    exact ⟨hw, Expr.eval_lt hw.1 hw.2 he⟩

/-- The triple: from every state whose registers satisfy the pre `P` with owned cells `h` and
credits `c`, and whose memory holds `h` and the frame `hf`, the statement `s` ends; the post holds
of the new registers, with some garbage, on new owned cells `h'` and credits `c'`; the frame is
unchanged; and the cost `k` satisfies `k + c' ≤ c`. -/
def Tri (w : ℕ) (p : Program) (P : Regs → Assn) (s : Stmt) (Q : Outcome → Regs → Assn) :
    Prop :=
  ∀ (st : State) (ω : ℕ → Bool) (h hf : Heap) (c : ℤ),
    P st.regs h c → h.Disjoint hf → (h.union hf).In st.mem → h.AddrOk w → WordsOk w st →
    ∃ o st' k h' c', Runs w p ω s st o st' k ∧ (Q o st'.regs * Assn.gc) h' c' ∧
      h'.Disjoint hf ∧ (h'.union hf).In st'.mem ∧ h'.AddrOk w ∧ (k : ℤ) + c' ≤ c

namespace Tri

variable {w : ℕ} {p : Program} {s : Stmt}

/-! ### Consequence -/

/-- Weaken the post. -/
theorem mono_post {P : Regs → Assn} {Q Q' : Outcome → Regs → Assn} (ht : Tri w p P s Q)
    (hQ : ∀ o ρ, Q o ρ ≤ Q' o ρ) : Tri w p P s Q' := by
  intro st ω h hf c hP hd hin hok hw
  obtain ⟨o, st', k, h', c', hrun, hq, rest⟩ := ht st ω h hf c hP hd hin hok hw
  exact ⟨o, st', k, h', c', hrun, Assn.mul_le_mul_of_le (hQ _ _) le_rfl _ _ hq, rest⟩

/-- Strengthen the pre. -/
theorem mono_pre {P P' : Regs → Assn} {Q : Outcome → Regs → Assn} (ht : Tri w p P s Q)
    (hP : ∀ ρ, P' ρ ≤ P ρ) : Tri w p P' s Q :=
  fun st ω h hf c hP' => ht st ω h hf c (hP _ _ _ hP')

/-- Garbage in the post may be left implicit. -/
theorem post_gc {P : Regs → Assn} {Q : Outcome → Regs → Assn}
    (ht : Tri w p P s fun o ρ => Q o ρ * Assn.gc) : Tri w p P s Q := by
  intro st ω h hf c hP hd hin hok hw
  obtain ⟨o, st', k, h', c', hrun, hq, rest⟩ := ht st ω h hf c hP hd hin hok hw
  exact ⟨o, st', k, h', c', hrun, by rwa [Assn.mul_gc_mul_gc] at hq, rest⟩

/-- **The frame rule.** Cells and credits that the statement does not use stay as they are. -/
theorem frame {P : Regs → Assn} {Q : Outcome → Regs → Assn} (ht : Tri w p P s Q) (R : Assn) :
    Tri w p (fun ρ => P ρ * R) s (fun o ρ => Q o ρ * R) := by
  intro st ω h hf c hpre hd hin hok hw
  obtain ⟨h₁, h₂, c₁, c₂, hd₁₂, rfl, rfl, hP, hR⟩ := hpre
  rw [Heap.disjoint_union_left] at hd
  rw [Heap.union_assoc] at hin
  rw [Heap.addrOk_union] at hok
  obtain ⟨o, st', k, h', c', hrun, hq, hd', hin', hok', hk⟩ :=
    ht st ω h₁ (h₂.union hf) c₁ hP (Heap.disjoint_union_right.mpr ⟨hd₁₂, hd.1⟩) hin hok.1 hw
  rw [Heap.disjoint_union_right] at hd'
  refine ⟨o, st', k, h'.union h₂, c' + c₂, hrun, ?_, Heap.disjoint_union_left.mpr ⟨hd'.2, hd.2⟩,
    by rwa [Heap.union_assoc], Heap.addrOk_union.mpr ⟨hok', hok.2⟩, by omega⟩
  rw [mul_right_comm]
  exact Assn.mul_intro hd'.1 hq hR

/-- The frame rule with the frame on the left. -/
theorem frame_left {P : Regs → Assn} {Q : Outcome → Regs → Assn} (ht : Tri w p P s Q)
    (R : Assn) : Tri w p (fun ρ => R * P ρ) s (fun o ρ => R * Q o ρ) := by
  simpa only [mul_comm R] using ht.frame R

/-- Garbage in the pre may be thrown away. -/
theorem gc_pre {P : Regs → Assn} {Q : Outcome → Regs → Assn} (ht : Tri w p P s Q) :
    Tri w p (fun ρ => P ρ * Assn.gc) s Q :=
  post_gc (ht.frame Assn.gc)

/-- **Consequence** with the affine entailment on both sides. -/
theorem conseq {P P' : Regs → Assn} {Q Q' : Outcome → Regs → Assn} (ht : Tri w p P s Q)
    (hP : ∀ ρ, P' ρ ≤ P ρ * Assn.gc) (hQ : ∀ o ρ, Q o ρ ≤ Q' o ρ * Assn.gc) :
    Tri w p P' s Q' :=
  post_gc ((gc_pre ht).mono_pre hP |>.mono_post hQ)

/-- Drop a part of the pre that has no debt. -/
theorem drop {P : Regs → Assn} {Q : Outcome → Regs → Assn} {R : Assn} (ht : Tri w p P s Q)
    (hR : R ≤ Assn.gc) : Tri w p (fun ρ => P ρ * R) s Q :=
  (gc_pre ht).mono_pre fun _ => Assn.mul_le_mul_of_le le_rfl hR

/-! ### Extraction from the pre -/

/-- A pure fact of the pre may be assumed. -/
theorem pure_pre {φ : Prop} {P : Regs → Assn} {Q : Outcome → Regs → Assn}
    (ht : φ → Tri w p P s Q) : Tri w p (fun ρ => ⌜φ⌝ * P ρ) s Q := by
  intro st ω h hf c hP
  obtain ⟨hφ, hP⟩ := Assn.pure_mul_apply.mp hP
  exact ht hφ st ω h hf c hP

/-- A choice made in the pre (`⨆`) may be fixed. -/
theorem exists_pre {α : Sort*} {P : α → Regs → Assn} {Q : Outcome → Regs → Assn}
    (ht : ∀ x, Tri w p (P x) s Q) : Tri w p (fun ρ => ⨆ x, P x ρ) s Q := by
  intro st ω h hf c hP
  obtain ⟨x, hx⟩ := (Assn.iSup_apply _ h c).mp hP
  exact ht x st ω h hf c hx

/-- The registers at the start may be fixed, and they hold words. -/
theorem of_regs {P : Regs → Assn} {Q : Outcome → Regs → Assn}
    (ht : ∀ ρ₀, (∀ r, ρ₀ r < 2 ^ w) → Tri w p (fun ρ => ⌜ρ = ρ₀⌝ * P ρ) s Q) :
    Tri w p P s Q := by
  intro st ω h hf c hP hd hin hok hw
  exact ht st.regs hw.1 st ω h hf c (Assn.pure_mul_apply.mpr ⟨rfl, hP⟩) hd hin hok hw

/-- A pre that never holds gives every triple. -/
theorem of_bot {Q : Outcome → Regs → Assn} : Tri w p (fun _ => ⊥) s Q :=
  fun _ _ _ _ _ h => h.elim

end Tri

/-! ### Word facts -/

/-- `φ` follows from owning cells that satisfy `P`, when the owned addresses and all memory cells
are words. Inside a triple both are true, so `φ` may be assumed (`Tri.of_wordFact`). -/
def WordFact (w : ℕ) (P : Assn) (φ : Prop) : Prop :=
  ∀ h c, P h c → h.AddrOk w → ∀ mem : ℕ → ℕ, h.In mem → (∀ a, mem a < 2 ^ w) → φ

namespace WordFact

variable {w : ℕ}

theorem of_le {P Q : Assn} {φ : Prop} (hle : P ≤ Q) (h : WordFact w Q φ) : WordFact w P φ :=
  fun h' c hP => h h' c (hle _ _ hP)

theorem mono {P : Assn} {φ ψ : Prop} (h : WordFact w P φ) (hφ : φ → ψ) : WordFact w P ψ :=
  fun h' c hP hok mem hin hmem => hφ (h h' c hP hok mem hin hmem)

theorem and {P : Assn} {φ ψ : Prop} (h₁ : WordFact w P φ) (h₂ : WordFact w P ψ) :
    WordFact w P (φ ∧ ψ) :=
  fun h c hP hok mem hin hmem => ⟨h₁ h c hP hok mem hin hmem, h₂ h c hP hok mem hin hmem⟩

theorem mul_right {P : Assn} {φ : Prop} (h : WordFact w P φ) (R : Assn) :
    WordFact w (P * R) φ := by
  rintro _ _ ⟨h₁, h₂, c₁, c₂, hd, rfl, rfl, hP, -⟩ hok mem hin hmem
  exact h h₁ c₁ hP (Heap.addrOk_union.mp hok).1 mem ((Heap.in_union hd).mp hin).1 hmem

theorem mul_left {P : Assn} {φ : Prop} (h : WordFact w P φ) (R : Assn) :
    WordFact w (R * P) φ := by
  rw [mul_comm]; exact h.mul_right R

theorem iSup {α : Sort*} {P : α → Assn} {φ : Prop} (h : ∀ x, WordFact w (P x) φ) :
    WordFact w (⨆ x, P x) φ := by
  intro h' c hP
  obtain ⟨x, hx⟩ := (Assn.iSup_apply _ h' c).mp hP
  exact h x h' c hx

theorem of_true {P : Assn} {φ : Prop} (hφ : φ) : WordFact w P φ := fun _ _ _ _ _ _ _ => hφ

/-- Owning a cell: its address and its contents are words. -/
theorem pointsTo (a v : ℕ) : WordFact w (a ↦ v) (a < 2 ^ w ∧ v < 2 ^ w) := by
  rintro h c ⟨rfl, -⟩ hok mem hin hmem
  exact ⟨Heap.addrOk_single.mp hok, Heap.in_single.mp hin ▸ hmem a⟩

/-- A pure fact is a word fact. -/
theorem pure (φ : Prop) : WordFact w ⌜φ⌝ φ := fun _ _ h _ _ _ _ => h.1

end WordFact

/-- All word facts of `P` hold. Inside a triple this may be assumed (`WordsOf.wordFact` with
`Tri.of_wordFact`), and a word fact `WordFact w P φ` then gives `φ`. -/
def WordsOf (w : ℕ) (P : Assn) : Prop := ∀ φ, WordFact w P φ → φ

/-- Owning `P` gives all its word facts. -/
theorem WordsOf.wordFact {w : ℕ} (P : Assn) : WordFact w P (WordsOf w P) :=
  fun h c hP hok mem hin hmem _ hφ => hφ h c hP hok mem hin hmem

/-- **Word facts inside a triple.** If owning the pre gives `φ`, then `φ` may be assumed. -/
theorem Tri.of_wordFact {w : ℕ} {p : Program} {s : Stmt} {P : Regs → Assn}
    {Q : Outcome → Regs → Assn} {φ : Prop} (hφ : ∀ ρ, WordFact w (P ρ) φ)
    (ht : φ → Tri w p P s Q) : Tri w p P s Q := by
  intro st ω h hf c hP hd hin hok hw
  exact ht (hφ _ h c hP hok st.mem hin.of_union_left hw.2) st ω h hf c hP hd hin hok hw

/-- Owning `a ↦ v` inside a triple: `a` and `v` are words. -/
theorem Tri.of_pointsTo_words {w : ℕ} {p : Program} {s : Stmt} {P : Regs → Assn}
    {Q : Outcome → Regs → Assn} {a v : ℕ} (hP : ∀ ρ, P ρ ≤ (a ↦ v) * ⊤)
    (ht : a < 2 ^ w → v < 2 ^ w → Tri w p P s Q) : Tri w p P s Q :=
  Tri.of_wordFact (fun ρ => ((WordFact.pointsTo a v).mul_right ⊤).of_le (hP ρ))
    fun h => ht h.1 h.2

end WordRAM
