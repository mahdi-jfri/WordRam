module

public import WordRAM.Sep.Spec
public import WordRAM.Sep.Rules
public import WordRAM.Sep.Adequacy

/-!
# Triples that see the position of the random bits

`Tri` holds for every sequence of random bits, and its pre and post cannot speak of the position
of the next bit. To simulate a program that reads random words, we must know where the host is
in the sequence when the guest reads a word, since the guest reads its bits from fixed places of
the host's sequence. So this file gives a triple for one fixed sequence `ω` whose pre and post
see the position: `TriPos w p ω P s Q`, with `P : ℕ → Regs → Assn` and
`Q : Outcome → ℕ → Regs → Assn`, where the `ℕ` is the position.

* The structural rules, and one rule for each statement that the compiler
  (`WordRAM/Wide/Compile.lean`) makes:
  `seq`, `cond`, `loop`, `rand`, and `call` of a procedure with a position specification
  (`MeetsPos`).
* `TriPos.of_tri`: a `Tri` of a statement that does not move the position (`KeepsPosS`) gives a
  `TriPos` with the same position at the end. So every part of the host code that reads no
  random bits is proved with `Tri` and the executor.
* `keepsPos_of_closed`: the procedures of a set whose bodies have no `rand`, and call only
  procedures of the set or procedures that keep the position, keep the position.
-/

@[expose] public section

open WordRAM.Sep

namespace WordRAM.Wide

/-- The triple for the fixed sequence of bits `ω`, with the position of the next bit in the pre
and the post. -/
def TriPos (w : ℕ) (p : Program) (ω : ℕ → Bool) (P : ℕ → Regs → Assn) (s : Stmt)
    (Q : Outcome → ℕ → Regs → Assn) : Prop :=
  ∀ (st : State) (h hf : Heap) (c : ℤ),
    P st.pos st.regs h c → h.Disjoint hf → (h.union hf).In st.mem → h.AddrOk w → WordsOk w st →
    ∃ o st' k h' c', Runs w p ω s st o st' k ∧ (Q o st'.pos st'.regs * Assn.gc) h' c' ∧
      h'.Disjoint hf ∧ (h'.union hf).In st'.mem ∧ h'.AddrOk w ∧ (k : ℤ) + c' ≤ c

/-- The post that is `N` on a normal end and `R u` on a return with value `u`. -/
def outPos (N : ℕ → Regs → Assn) (R : ℕ → ℕ → Regs → Assn) : Outcome → ℕ → Regs → Assn
  | .normal, n, ρ => N n ρ
  | .returned u, n, ρ => R u n ρ

/-- A statement keeps the position: every run of it ends where it started in the sequence. -/
def KeepsPosS (w : ℕ) (p : Program) (s : Stmt) : Prop :=
  ∀ ω st o st' k, Runs w p ω s st o st' k → st'.pos = st.pos

/-- A procedure keeps the position. -/
def KeepsPos (w : ℕ) (p : Program) (f : ℕ) : Prop :=
  ∃ body, p.procs[f]? = some body ∧ KeepsPosS w p body

namespace TriPos

variable {w : ℕ} {p : Program} {ω : ℕ → Bool} {s : Stmt}

/-! ### Structural rules -/

theorem mono_post {P : ℕ → Regs → Assn} {Q Q' : Outcome → ℕ → Regs → Assn}
    (ht : TriPos w p ω P s Q) (hQ : ∀ o n ρ, Q o n ρ ≤ Q' o n ρ) : TriPos w p ω P s Q' := by
  intro st h hf c hP hd hin hok hw
  obtain ⟨o, st', k, h', c', hrun, hq, rest⟩ := ht st h hf c hP hd hin hok hw
  exact ⟨o, st', k, h', c', hrun, Assn.mul_le_mul_of_le (hQ _ _ _) le_rfl _ _ hq, rest⟩

theorem mono_pre {P P' : ℕ → Regs → Assn} {Q : Outcome → ℕ → Regs → Assn}
    (ht : TriPos w p ω P s Q) (hP : ∀ n ρ, P' n ρ ≤ P n ρ) : TriPos w p ω P' s Q :=
  fun st h hf c hP' => ht st h hf c (hP _ _ _ _ hP')

theorem post_gc {P : ℕ → Regs → Assn} {Q : Outcome → ℕ → Regs → Assn}
    (ht : TriPos w p ω P s fun o n ρ => Q o n ρ * Assn.gc) : TriPos w p ω P s Q := by
  intro st h hf c hP hd hin hok hw
  obtain ⟨o, st', k, h', c', hrun, hq, rest⟩ := ht st h hf c hP hd hin hok hw
  exact ⟨o, st', k, h', c', hrun, by rwa [Assn.mul_gc_mul_gc] at hq, rest⟩

/-- **The frame rule.** -/
theorem frame {P : ℕ → Regs → Assn} {Q : Outcome → ℕ → Regs → Assn} (ht : TriPos w p ω P s Q)
    (R : Assn) : TriPos w p ω (fun n ρ => P n ρ * R) s (fun o n ρ => Q o n ρ * R) := by
  intro st h hf c hpre hd hin hok hw
  obtain ⟨h₁, h₂, c₁, c₂, hd₁₂, rfl, rfl, hP, hR⟩ := hpre
  rw [Heap.disjoint_union_left] at hd
  rw [Heap.union_assoc] at hin
  rw [Heap.addrOk_union] at hok
  obtain ⟨o, st', k, h', c', hrun, hq, hd', hin', hok', hk⟩ :=
    ht st h₁ (h₂.union hf) c₁ hP (Heap.disjoint_union_right.mpr ⟨hd₁₂, hd.1⟩) hin hok.1 hw
  rw [Heap.disjoint_union_right] at hd'
  refine ⟨o, st', k, h'.union h₂, c' + c₂, hrun, ?_, Heap.disjoint_union_left.mpr ⟨hd'.2, hd.2⟩,
    by rwa [Heap.union_assoc], Heap.addrOk_union.mpr ⟨hok', hok.2⟩, by omega⟩
  rw [mul_right_comm]
  exact Assn.mul_intro hd'.1 hq hR

theorem gc_pre {P : ℕ → Regs → Assn} {Q : Outcome → ℕ → Regs → Assn}
    (ht : TriPos w p ω P s Q) : TriPos w p ω (fun n ρ => P n ρ * Assn.gc) s Q :=
  post_gc (ht.frame Assn.gc)

/-- **Consequence**, up to garbage on both sides. -/
theorem conseq {P P' : ℕ → Regs → Assn} {Q Q' : Outcome → ℕ → Regs → Assn}
    (ht : TriPos w p ω P s Q) (hP : ∀ n ρ, P' n ρ ≤ P n ρ * Assn.gc)
    (hQ : ∀ o n ρ, Q o n ρ ≤ Q' o n ρ * Assn.gc) : TriPos w p ω P' s Q' :=
  post_gc ((gc_pre ht).mono_pre hP |>.mono_post hQ)

theorem pure_pre {φ : Prop} {P : ℕ → Regs → Assn} {Q : Outcome → ℕ → Regs → Assn}
    (ht : φ → TriPos w p ω P s Q) : TriPos w p ω (fun n ρ => ⌜φ⌝ * P n ρ) s Q := by
  intro st h hf c hP
  obtain ⟨hφ, hP⟩ := Assn.pure_mul_apply.mp hP
  exact ht hφ st h hf c hP

theorem exists_pre {α : Sort*} {P : α → ℕ → Regs → Assn} {Q : Outcome → ℕ → Regs → Assn}
    (ht : ∀ x, TriPos w p ω (P x) s Q) : TriPos w p ω (fun n ρ => ⨆ x, P x n ρ) s Q := by
  intro st h hf c hP
  obtain ⟨x, hx⟩ := (Assn.iSup_apply _ h c).mp hP
  exact ht x st h hf c hx

/-- The position and the registers at the start may be fixed, and the registers hold words. -/
theorem of_start {P : ℕ → Regs → Assn} {Q : Outcome → ℕ → Regs → Assn}
    (ht : ∀ n₀ ρ₀, (∀ r, ρ₀ r < 2 ^ w) →
      TriPos w p ω (fun n ρ => ⌜ρ = ρ₀ ∧ n = n₀⌝ * P n ρ) s Q) : TriPos w p ω P s Q := by
  intro st h hf c hP hd hin hok hw
  exact ht st.pos st.regs hw.1 st h hf c (Assn.pure_mul_apply.mpr ⟨⟨rfl, rfl⟩, hP⟩) hd hin hok hw

/-! ### Statements that keep the position -/

/-- A `Tri` of a statement that keeps the position is a `TriPos` with the position unchanged. -/
theorem of_tri {P : Regs → Assn} {Q : Outcome → Regs → Assn} (ht : Tri w p P s Q)
    (hk : KeepsPosS w p s) (n₀ : ℕ) :
    TriPos w p ω (fun n ρ => ⌜n = n₀⌝ * P ρ) s (fun o n ρ => ⌜n = n₀⌝ * Q o ρ) := by
  intro st h hf c hP hd hin hok hw
  obtain ⟨hn, hP⟩ := Assn.pure_mul_apply.mp hP
  obtain ⟨o, st', k, h', c', hrun, hq, rest⟩ := ht st ω h hf c hP hd hin hok hw
  refine ⟨o, st', k, h', c', hrun, ?_, rest⟩
  rw [mul_assoc]
  exact Assn.pure_mul_apply.mpr ⟨(hk ω st o st' k hrun).trans hn, hq⟩

/-! ### Sequence, conditional, loop -/

/-- A sequence pays one step. -/
theorem seq {t : Stmt} {P : ℕ → Regs → Assn} {R Q : Outcome → ℕ → Regs → Assn}
    (h₁ : TriPos w p ω P s R) (h₂ : TriPos w p ω (R .normal) t Q)
    (hret : ∀ v n ρ, R (.returned v) n ρ ≤ Q (.returned v) n ρ * Assn.gc) :
    TriPos w p ω (fun n ρ => $ 1 * P n ρ) (.seq s t) Q := by
  intro st h hf c hpre hd hin hok hw
  have hP := Assn.credits_mul_apply.mp hpre
  obtain ⟨o₁, st₁, k₁, h₁', c₁, hrun₁, hq₁, hd₁, hin₁, hok₁, hk₁⟩ :=
    h₁ st h hf (c - 1) hP hd hin hok hw
  cases o₁ with
  | returned v =>
    refine ⟨.returned v, st₁, k₁ + 1, h₁', c₁,
      runs_seq_iff.mpr (Or.inl ⟨v, k₁, hrun₁, rfl, rfl⟩), ?_, hd₁, hin₁, hok₁, by push_cast; omega⟩
    rw [← Assn.mul_gc_mul_gc]
    exact Assn.mul_le_mul_of_le (hret v _ _) le_rfl _ _ hq₁
  | normal =>
    obtain ⟨o₂, st₂, k₂, h₂', c₂, hrun₂, hq₂, hd₂, hin₂, hok₂, hk₂⟩ :=
      h₂.gc_pre st₁ h₁' hf c₁ hq₁ hd₁ hin₁ hok₁ (Runs.wordsOk hrun₁ hw).1
    exact ⟨o₂, st₂, k₁ + k₂ + 1, h₂', c₂,
      runs_seq_iff.mpr (Or.inr ⟨st₁, k₁, k₂, hrun₁, hrun₂, rfl⟩), hq₂, hd₂, hin₂, hok₂,
      by push_cast; omega⟩

/-- A sequence whose first part ends normally. -/
theorem seq_normal {t : Stmt} {P R : ℕ → Regs → Assn} {Q : Outcome → ℕ → Regs → Assn}
    (h₁ : TriPos w p ω P s fun o n ρ => ⌜o = .normal⌝ * R n ρ) (h₂ : TriPos w p ω R t Q) :
    TriPos w p ω (fun n ρ => $ 1 * P n ρ) (.seq s t) Q := by
  refine seq h₁ (h₂.mono_pre fun n ρ => ?_) fun v n ρ => ?_
  · exact Assn.pure_mul_le.mpr fun _ => le_rfl
  · exact Assn.pure_mul_le.mpr fun h => absurd h (by simp)

private theorem sub_sub_sub (c₀ c k : ℤ) : c₀ - k - (c - k) = c₀ - c := by ring

/-- A conditional pays for its test and one step. -/
theorem cond {ρ : Regs} {c : ℤ} {H : ℕ → Assn} {e : Expr} {v : ℕ} {t : Stmt}
    {Q : Outcome → ℕ → Regs → Assn} (he : ∀ n, EvalsTo w ρ (H n) e v)
    (hs : v ≠ 0 → TriPos w p ω (fun n ρ' => ⌜ρ' = ρ⌝ * $ (c - (e.size + 1)) * H n) s Q)
    (ht : v = 0 → TriPos w p ω (fun n ρ' => ⌜ρ' = ρ⌝ * $ (c - (e.size + 1)) * H n) t Q) :
    TriPos w p ω (fun n ρ' => ⌜ρ' = ρ⌝ * $ c * H n) (.cond e s t) Q := by
  intro st h hf c₀ hpre hd hin hok hw
  obtain ⟨hρ, hH⟩ := Assn.pure_credits_apply.mp hpre
  have hev := (he st.pos).eval hρ hH hin.of_union_left
  have hpre' : (⌜st.regs = ρ⌝ * $ (c - (e.size + 1)) * H st.pos) h (c₀ - (e.size + 1)) :=
    Assn.pure_credits_apply.mpr ⟨hρ, by rwa [sub_sub_sub]⟩
  have hbr : TriPos w p ω (fun n ρ' => ⌜ρ' = ρ⌝ * $ (c - (e.size + 1)) * H n)
      (if v = 0 then t else s) Q := by
    by_cases hv : v = 0
    · simpa [hv] using ht hv
    · simpa [hv] using hs hv
  obtain ⟨o, st', k, h', c', hrun, hq, hd', hin', hok', hk⟩ :=
    hbr st h hf _ hpre' hd hin hok hw
  exact ⟨o, st', e.size + k + 1, h', c', runs_cond_iff.mpr ⟨v, k, hev, hrun, rfl⟩, hq, hd', hin',
    hok', by push_cast; omega⟩

/-- **The loop rule.** The invariant `I a n ρ` is indexed by `a`, whose measure `μ a` decreases
at each turn; `n` is the position. The test costs `e.size + 1`, paid from the invariant. -/
theorem loop {α : Sort*} {e : Expr} {body : Stmt} (μ : α → ℕ) (I : α → ℕ → Regs → Assn)
    {Q : Outcome → ℕ → Regs → Assn}
    (hI : ∀ a n ρ, ∃ v, EvalsTo w ρ (I a n ρ) e v ∧
      (v = 0 → $ (-(e.size + 1)) * I a n ρ ≤ Q .normal n ρ * Assn.gc) ∧
      (v ≠ 0 → TriPos w p ω (fun n' ρ' => ⌜ρ' = ρ ∧ n' = n⌝ * $ (-(e.size + 1)) * I a n ρ) body
        (outPos (fun n' ρ' => ⨆ b, ⌜μ b < μ a⌝ * I b n' ρ') fun u => Q (.returned u)))) :
    TriPos w p ω (fun n ρ => ⨆ a, I a n ρ) (.loop e body) Q := by
  suffices H : ∀ m a, μ a = m → TriPos w p ω (I a) (.loop e body) Q from
    exists_pre fun a => H _ a rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  rintro a rfl st h hf c hIa hd hin hok hw
  obtain ⟨v, hev, hz, hnz⟩ := hI a st.pos st.regs
  have hval := hev.eval rfl hIa hin.of_union_left
  have hpay : ($ (-(e.size + 1)) * I a st.pos st.regs) h (c - (e.size + 1)) :=
    Assn.credits_mul_apply.mpr (by rwa [show c - (e.size + 1) - -(e.size + 1 : ℤ) = c by ring])
  by_cases hv : v = 0
  · subst hv
    exact ⟨.normal, st, e.size + 1, h, c - (e.size + 1),
      runs_loop_iff.mpr (Or.inl ⟨hval, rfl, rfl, rfl⟩), hz rfl _ _ hpay, hd, hin, hok,
      by push_cast; omega⟩
  · have hpre : (⌜st.regs = st.regs ∧ st.pos = st.pos⌝ * $ (-(e.size + 1)) *
        I a st.pos st.regs) h (c - (e.size + 1)) := by
      rw [mul_assoc]; exact Assn.pure_mul_apply.mpr ⟨⟨rfl, rfl⟩, hpay⟩
    obtain ⟨o₁, st₁, k₁, h₁, c₁, hrun₁, hq₁, hd₁, hin₁, hok₁, hk₁⟩ :=
      hnz hv st h hf _ hpre hd hin hok hw
    cases o₁ with
    | returned u =>
      exact ⟨.returned u, st₁, e.size + k₁ + 1, h₁, c₁,
        runs_loop_iff.mpr (Or.inr (Or.inl ⟨v, u, k₁, hval, hv, hrun₁, rfl, rfl⟩)), hq₁, hd₁,
        hin₁, hok₁, by push_cast; omega⟩
    | normal =>
      have hnext : TriPos w p ω (fun n ρ => (⨆ b, ⌜μ b < μ a⌝ * I b n ρ) * Assn.gc)
          (.loop e body) Q :=
        gc_pre (exists_pre fun b => pure_pre fun hlt => ih (μ b) hlt b rfl)
      obtain ⟨o₂, st₂, k₂, h₂, c₂, hrun₂, hq₂, hd₂, hin₂, hok₂, hk₂⟩ :=
        hnext st₁ h₁ hf c₁ hq₁ hd₁ hin₁ hok₁ (Runs.wordsOk hrun₁ hw).1
      exact ⟨o₂, st₂, e.size + k₁ + k₂ + 1, h₂, c₂,
        runs_loop_iff.mpr (Or.inr (Or.inr ⟨v, st₁, k₁, k₂, hval, hv, hrun₁, hrun₂, rfl⟩)), hq₂,
        hd₂, hin₂, hok₂, by push_cast; omega⟩

/-! ### Random words -/

private theorem readWord_lt' (ω : ℕ → Bool) (pos w : ℕ) : readWord ω pos w < 2 ^ w := by
  induction w generalizing pos with
  | zero => simp [readWord]
  | succ w ih =>
    have := ih (pos + 1)
    simp only [readWord, pow_succ']
    split_ifs <;> omega

/-- `rand` reads the word at the position, and moves the position by `w`. -/
theorem rand {ρ : Regs} {c : ℤ} {H : Assn} {r n₀ : ℕ} :
    TriPos w p ω (fun n ρ' => ⌜ρ' = ρ ∧ n = n₀⌝ * $ c * H) (.rand r)
      (fun o n ρ' => ⌜o = .normal ∧ n = n₀ + w ∧
        ρ' = Function.update ρ r (readWord ω n₀ w)⌝ * $ (c - 1) * H) := by
  intro st h hf c₀ hpre hd hin hok _
  obtain ⟨⟨hρ, hn⟩, hH⟩ := Assn.pure_credits_apply.mp hpre
  subst hρ hn
  refine ⟨.normal,
    { st with regs := Function.update st.regs r (readWord ω st.pos w), pos := st.pos + w }, 1,
    h, c₀ - 1, runs_rand_iff.mpr ⟨rfl, rfl, rfl⟩, ?_, hd, hin, hok, by push_cast; omega⟩
  exact Assn.le_mul_gc _ _ _
    (Assn.pure_credits_apply.mpr ⟨⟨rfl, rfl, rfl⟩, by rwa [sub_sub_sub]⟩)

end TriPos

/-! ### Procedures with a position specification -/

universe u

/-- A specification whose pre and post see the position: `pre x args n` at the start in
position `n`, and `post x args v n` at the end in position `n` with value `v`. -/
structure SpecPos (α : Type u) where
  pre : α → List ℕ → ℕ → Assn
  post : α → List ℕ → ℕ → ℕ → Assn

/-- Procedure `f` meets the position specification `S` for the sequence `ω`. -/
def MeetsPos {α : Type u} (w : ℕ) (p : Program) (ω : ℕ → Bool) (f : ℕ) (S : SpecPos α) : Prop :=
  ∃ body, p.procs[f]? = some body ∧ ∀ x args,
    TriPos w p ω (fun n ρ => ⌜ρ = argRegs args⌝ * S.pre x args n) body
      (fun o n _ => S.post x args o.value n)

/-- **The call rule** for a procedure with a position specification. -/
theorem TriPos.call {α : Type u} {w : ℕ} {p : Program} {ω : ℕ → Bool} {f r : ℕ}
    {args : List Expr} {S : SpecPos α} (hf : MeetsPos w p ω f S) {x : α} {vs : List ℕ}
    {ρ : Regs} {c : ℤ} {F : Assn} (hargs : ∀ n, EvalsArgs w ρ (S.pre x vs n * F) args vs) :
    TriPos w p ω (fun n ρ' => ⌜ρ' = ρ⌝ * $ c * (S.pre x vs n * F)) (.call r f args)
      (fun o n ρ' => ⨆ v, ⌜o = .normal ∧ ρ' = Function.update ρ r v⌝ *
        $ (c - (argsSize args + 1)) * (S.post x vs v n * F)) := by
  intro st h hf' c₀ hpre hd hin hok hw
  obtain ⟨rfl, hH⟩ := Assn.pure_credits_apply.mp hpre
  have hvs := (hargs st.pos).eval rfl hH hin.of_union_left
  obtain ⟨body, hproc, ht⟩ := hf
  obtain ⟨hp, hF, cp, cF, hdpF, rfl, hc, hP, hFF⟩ := hH
  have hd' := Heap.disjoint_union_left.mp hd
  rw [Heap.union_assoc] at hin
  have hok' := Heap.addrOk_union.mp hok
  obtain ⟨o₁, st₁, k₁, h₁, c₁, hrun₁, hq₁, hd₁, hin₁, hok₁, hk₁⟩ :=
    ht x vs (startState vs st.mem st.pos) hp (hF.union hf') cp
      (Assn.pure_mul_apply.mpr ⟨rfl, hP⟩) (Heap.disjoint_union_right.mpr ⟨hdpF, hd'.1⟩) hin
      hok'.1 (wordsOk_startState (evalArgs_lt hw.1 hw.2 hvs) hw.2)
  have hd₁' := Heap.disjoint_union_right.mp hd₁
  refine ⟨.normal, { st₁ with regs := Function.update st.regs r o₁.value },
    argsSize args + k₁ + 1, h₁.union hF, c₁ + cF + (c - (argsSize args + 1)),
    runs_call_iff.mpr ⟨vs, body, o₁, st₁, k₁, hvs, hproc, hrun₁, rfl, rfl, rfl⟩, ?_,
    Heap.disjoint_union_left.mpr ⟨hd₁'.2, hd'.2⟩, by rwa [Heap.union_assoc],
    Heap.addrOk_union.mpr ⟨hok₁, hok'.2⟩, by push_cast; omega⟩
  rw [Assn.iSup_mul, Assn.iSup_apply]
  refine ⟨o₁.value, Assn.pure_credits_mul_gc_apply ⟨rfl, rfl⟩ ?_⟩
  rw [mul_right_comm]
  exact Assn.mul_intro hd₁'.1 hq₁ hFF

/-! ### Keeping the position -/

/-- Every procedure that `s` calls is in the set `S`. -/
def _root_.WordRAM.Stmt.CallsIn (S : Set ℕ) : Stmt → Prop
  | .call _ f _ => f ∈ S
  | .seq s t => s.CallsIn S ∧ t.CallsIn S
  | .cond _ s t => s.CallsIn S ∧ t.CallsIn S
  | .loop _ body => body.CallsIn S
  | _ => True

/-- The procedures of `S` have bodies without `rand` that call only procedures of `S` or of
`K`, and the procedures of `K` keep the position. Then every run of a statement without `rand`
that calls only procedures of `S` or `K` keeps the position. By induction on the cost. -/
theorem runs_keepsPos {w : ℕ} {p : Program} {S K : Set ℕ}
    (hS : ∀ f ∈ S, ∃ body, p.procs[f]? = some body ∧ body.NoRand ∧ body.CallsIn (S ∪ K))
    (hK : ∀ f ∈ K, KeepsPos w p f) :
    ∀ (k : ℕ) (ω : ℕ → Bool) (s : Stmt) (st : State) (o : Outcome) (st' : State),
      Runs w p ω s st o st' k → s.NoRand → s.CallsIn (S ∪ K) → st'.pos = st.pos := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro ω s st o st' hrun hs hc
  cases s with
  | nop => obtain ⟨-, rfl, -⟩ := runs_nop_iff.mp hrun; rfl
  | assign r e => obtain ⟨v, -, -, rfl, -⟩ := runs_assign_iff.mp hrun; rfl
  | store a e => obtain ⟨x, v, -, -, -, rfl, -⟩ := runs_store_iff.mp hrun; rfl
  | ret e => obtain ⟨v, -, -, rfl, -⟩ := runs_ret_iff.mp hrun; rfl
  | rand r => exact absurd hs (by simp [Stmt.NoRand])
  | seq s t =>
    rcases runs_seq_iff.mp hrun with ⟨v, c₁, h₁, -, rfl⟩ | ⟨st₁, c₁, c₂, h₁, h₂, rfl⟩
    · exact ih c₁ (by omega) ω s st _ st' h₁ hs.1 hc.1
    · rw [ih c₂ (by omega) ω t st₁ o st' h₂ hs.2 hc.2, ih c₁ (by omega) ω s st _ st₁ h₁ hs.1 hc.1]
  | cond e s t =>
    obtain ⟨v, c₁, -, h₁, rfl⟩ := runs_cond_iff.mp hrun
    by_cases hv : v = 0
    · simp only [hv, ↓reduceIte] at h₁; exact ih c₁ (by omega) ω t st o st' h₁ hs.2 hc.2
    · simp only [hv, ↓reduceIte] at h₁; exact ih c₁ (by omega) ω s st o st' h₁ hs.1 hc.1
  | loop e b =>
    rcases runs_loop_iff.mp hrun with ⟨-, -, rfl, -⟩ | ⟨v, u, c₁, -, -, h₁, -, rfl⟩ |
      ⟨v, st₁, c₁, c₂, -, -, h₁, h₂, rfl⟩
    · rfl
    · exact ih c₁ (by omega) ω b st _ st' h₁ hs hc
    · rw [ih c₂ (by omega) ω _ st₁ o st' h₂ hs hc, ih c₁ (by omega) ω b st _ st₁ h₁ hs hc]
  | call r f args =>
    obtain ⟨vs, body, o₁, st₁, c₁, -, hproc, h₁, -, rfl, rfl⟩ := runs_call_iff.mp hrun
    show st₁.pos = st.pos
    rcases hc with hf | hf
    · obtain ⟨body', hproc', hnr, hcl⟩ := hS f hf
      rw [hproc] at hproc'; cases hproc'
      exact ih c₁ (by omega) ω body (startState vs st.mem st.pos) o₁ st₁ h₁ hnr hcl
    · obtain ⟨body', hproc', hk'⟩ := hK f hf
      rw [hproc] at hproc'; cases hproc'
      exact hk' ω (startState vs st.mem st.pos) o₁ st₁ c₁ h₁

/-- **Keeping the position.** Under the hypotheses of `runs_keepsPos`, every procedure of `S`
keeps the position. -/
theorem keepsPos_of_closed {w : ℕ} {p : Program} {S K : Set ℕ}
    (hS : ∀ f ∈ S, ∃ body, p.procs[f]? = some body ∧ body.NoRand ∧ body.CallsIn (S ∪ K))
    (hK : ∀ f ∈ K, KeepsPos w p f) : ∀ f ∈ S, KeepsPos w p f := by
  intro f hf
  obtain ⟨body, hproc, hnr, hcl⟩ := hS f hf
  exact ⟨body, hproc, fun ω st o st' k hrun => runs_keepsPos hS hK k ω body st o st' hrun hnr hcl⟩

/-- A statement without `rand` that calls only procedures that keep the position keeps it. -/
theorem keepsPosS_of {w : ℕ} {p : Program} {K : Set ℕ} {s : Stmt} (hs : s.NoRand)
    (hc : s.CallsIn K) (hK : ∀ f ∈ K, KeepsPos w p f) : KeepsPosS w p s := by
  have hS : ∀ f ∈ (∅ : Set ℕ), ∃ body, p.procs[f]? = some body ∧ body.NoRand ∧
      body.CallsIn (∅ ∪ K) := fun f hf => absurd hf (Set.notMem_empty f)
  intro ω st o st' k hrun
  refine runs_keepsPos hS hK k ω s st o st' hrun hs ?_
  rwa [Set.empty_union]

end WordRAM.Wide
