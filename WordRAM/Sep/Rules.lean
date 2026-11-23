module

public import WordRAM.Sep.Eval

/-!
# One rule for each statement

Each rule pays the exact cost of the model (see `exec`) from the credits of the pre. The rules
for single statements have the form

  `Tri w p (fun ρ' => ⌜ρ' = ρ⌝ * $ c * H) s (fun o ρ' => ⌜…⌝ * $ (c - cost) * H')`

with the registers `ρ` fixed, any credits `c`, and the owned cells `H`. A pre of another form is
brought to this one with `Tri.of_regs`, `Tri.exists_pre` and `Tri.conseq`. The rule for `call`
is in `WordRAM/Sep/Spec.lean`, with the specifications of procedures.

* `Tri.nop`, `Tri.assign`, `Tri.store`, `Tri.rand`, `Tri.ret`: single statements.
* `Tri.seq`, `Tri.seq_normal`: a sequence pays one step.
* `Tri.cond`: the branch is chosen by the value of the test.
* `Tri.loop`: a loop with an invariant `I a` whose index `a` has a measure `μ a` that decreases
  at each turn. The invariant holds the credits for all the remaining turns, so there is no
  separate cost argument. In `Tri.loop_words` the value of the test may rest on word facts
  (`EvalsToW`). `Tri.loop_nat` is the form with the measure itself as index.
-/

@[expose] public section

open WordRAM.Sep

namespace WordRAM

/-- The post that is `N` on a normal end and `R u` on a return with value `u`. -/
def outcomePost (N : Regs → Assn) (R : ℕ → Regs → Assn) : Outcome → Regs → Assn
  | .normal, ρ => N ρ
  | .returned u, ρ => R u ρ

@[simp] theorem outcomePost_normal (N : Regs → Assn) (R : ℕ → Regs → Assn) (ρ : Regs) :
    outcomePost N R .normal ρ = N ρ := rfl

@[simp] theorem outcomePost_returned (N : Regs → Assn) (R : ℕ → Regs → Assn) (u : ℕ)
    (ρ : Regs) : outcomePost N R (.returned u) ρ = R u ρ := rfl

namespace Tri

variable {w : ℕ} {p : Program}

private theorem sub_sub_sub (c₀ c k : ℤ) : c₀ - k - (c - k) = c₀ - c := by ring

/-- `nop` costs one step. -/
theorem nop {ρ : Regs} {c : ℤ} {H : Assn} :
    Tri w p (fun ρ' => ⌜ρ' = ρ⌝ * $ c * H) .nop
      (fun o ρ' => ⌜o = .normal ∧ ρ' = ρ⌝ * $ (c - 1) * H) := by
  intro st ω h hf c₀ hpre hd hin hok _
  obtain ⟨rfl, hH⟩ := Assn.pure_credits_apply.mp hpre
  refine ⟨.normal, st, 1, h, c₀ - 1, runs_nop_iff.mpr ⟨rfl, rfl, rfl⟩, ?_, hd, hin, hok,
    by push_cast; omega⟩
  exact Assn.le_mul_gc _ _ _
    (Assn.pure_credits_apply.mpr ⟨⟨rfl, rfl⟩, by rwa [sub_sub_sub]⟩)

/-- An assignment costs the size of its expression plus one. -/
theorem assign {ρ : Regs} {c : ℤ} {H : Assn} {r : ℕ} {e : Expr} {v : ℕ}
    (he : EvalsTo w ρ H e v) :
    Tri w p (fun ρ' => ⌜ρ' = ρ⌝ * $ c * H) (.assign r e)
      (fun o ρ' => ⌜o = .normal ∧ ρ' = Function.update ρ r v⌝ * $ (c - (e.size + 1)) * H) := by
  intro st ω h hf c₀ hpre hd hin hok _
  obtain ⟨rfl, hH⟩ := Assn.pure_credits_apply.mp hpre
  refine ⟨.normal, { st with regs := Function.update st.regs r v }, e.size + 1, h,
    c₀ - (e.size + 1), runs_assign_iff.mpr ⟨v, he.eval rfl hH hin.of_union_left, rfl, rfl, rfl⟩,
    ?_, hd, hin, hok, by push_cast; omega⟩
  exact Assn.le_mul_gc _ _ _
    (Assn.pure_credits_apply.mpr ⟨⟨rfl, rfl⟩, by rwa [sub_sub_sub]⟩)

private theorem in_update {x v₀ v : ℕ} {g : Heap} {mem : ℕ → ℕ}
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

/-- A store needs the cell it writes. It costs the sizes of its two expressions plus one. -/
theorem store {ρ : Regs} {c : ℤ} {H : Assn} {a e : Expr} {x v₀ v : ℕ}
    (ha : EvalsTo w ρ ((x ↦ v₀) * H) a x) (he : EvalsTo w ρ ((x ↦ v₀) * H) e v) :
    Tri w p (fun ρ' => ⌜ρ' = ρ⌝ * $ c * ((x ↦ v₀) * H)) (.store a e)
      (fun o ρ' => ⌜o = .normal ∧ ρ' = ρ⌝ * $ (c - (a.size + e.size + 1)) * ((x ↦ v) * H)) := by
  intro st ω h hf c₀ hpre hd hin hok _
  obtain ⟨rfl, hH⟩ := Assn.pure_credits_apply.mp hpre
  have hax := ha.eval rfl hH hin.of_union_left
  have hev := he.eval rfl hH hin.of_union_left
  obtain ⟨h₁, h₂, c₁, c₂, hd₁₂, rfl, hc, ⟨rfl, rfl⟩, hH₂⟩ := hH
  have hd' := Heap.disjoint_union_left.mp hd
  have hxg : (h₂.union hf) x = none :=
    Heap.union_eq_none.mpr ⟨Heap.disjoint_single_left.mp hd₁₂, Heap.disjoint_single_left.mp hd'.1⟩
  refine ⟨.normal, { st with mem := Function.update st.mem x v }, a.size + e.size + 1,
    (Heap.single x v).union h₂, c₀ - (a.size + e.size + 1),
    runs_store_iff.mpr ⟨x, v, hax, hev, rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_, by push_cast; omega⟩
  · refine Assn.le_mul_gc _ _ _ (Assn.pure_credits_apply.mpr ⟨⟨rfl, rfl⟩, ?_⟩)
    refine ⟨Heap.single x v, h₂, 0, c₂, Heap.disjoint_single_left.mpr
      (Heap.disjoint_single_left.mp hd₁₂), rfl, ?_, ⟨rfl, rfl⟩, hH₂⟩
    rw [sub_sub_sub]; omega
  · exact Heap.disjoint_union_left.mpr
      ⟨Heap.disjoint_single_left.mpr (Heap.disjoint_single_left.mp hd'.1), hd'.2⟩
  · rw [Heap.union_assoc] at hin ⊢
    exact in_update hin (Heap.disjoint_single_left.mpr hxg)
  · have := Heap.addrOk_union.mp hok
    exact Heap.addrOk_union.mpr ⟨Heap.addrOk_single.mpr (Heap.addrOk_single.mp this.1), this.2⟩

private theorem readWord_lt' (ω : ℕ → Bool) (pos w : ℕ) : readWord ω pos w < 2 ^ w := by
  induction w generalizing pos with
  | zero => simp [readWord]
  | succ w ih =>
    have := ih (pos + 1)
    simp only [readWord, pow_succ']
    split_ifs <;> omega

/-- `rand` puts a word, about which nothing else is known, in a register. It costs one step. -/
theorem rand {ρ : Regs} {c : ℤ} {H : Assn} {r : ℕ} :
    Tri w p (fun ρ' => ⌜ρ' = ρ⌝ * $ c * H) (.rand r)
      (fun o ρ' => ⨆ u, ⌜o = .normal ∧ u < 2 ^ w ∧ ρ' = Function.update ρ r u⌝ *
        $ (c - 1) * H) := by
  intro st ω h hf c₀ hpre hd hin hok _
  obtain ⟨rfl, hH⟩ := Assn.pure_credits_apply.mp hpre
  refine ⟨.normal,
    { st with regs := Function.update st.regs r (readWord ω st.pos w), pos := st.pos + w }, 1,
    h, c₀ - 1, runs_rand_iff.mpr ⟨rfl, rfl, rfl⟩, ?_, hd, hin, hok, by push_cast; omega⟩
  refine Assn.le_mul_gc _ _ _ ((Assn.iSup_apply _ _ _).mpr ⟨readWord ω st.pos w, ?_⟩)
  exact Assn.pure_credits_apply.mpr ⟨⟨rfl, readWord_lt' _ _ _, rfl⟩, by rwa [sub_sub_sub]⟩

/-- `ret` ends the procedure with the value of its expression. It costs the size of the
expression plus one. -/
theorem ret {ρ : Regs} {c : ℤ} {H : Assn} {e : Expr} {v : ℕ} (he : EvalsTo w ρ H e v) :
    Tri w p (fun ρ' => ⌜ρ' = ρ⌝ * $ c * H) (.ret e)
      (fun o ρ' => ⌜o = .returned v ∧ ρ' = ρ⌝ * $ (c - (e.size + 1)) * H) := by
  intro st ω h hf c₀ hpre hd hin hok _
  obtain ⟨rfl, hH⟩ := Assn.pure_credits_apply.mp hpre
  refine ⟨.returned v, st, e.size + 1, h, c₀ - (e.size + 1),
    runs_ret_iff.mpr ⟨v, he.eval rfl hH hin.of_union_left, rfl, rfl, rfl⟩, ?_, hd, hin, hok,
    by push_cast; omega⟩
  exact Assn.le_mul_gc _ _ _
    (Assn.pure_credits_apply.mpr ⟨⟨rfl, rfl⟩, by rwa [sub_sub_sub]⟩)

/-- A sequence pays one step. If `s` returns, the sequence returns, so the post of `s` for a
return must give the post of the sequence. -/
theorem seq {s t : Stmt} {P : Regs → Assn} {R Q : Outcome → Regs → Assn} (h₁ : Tri w p P s R)
    (h₂ : Tri w p (R .normal) t Q)
    (hret : ∀ v ρ, R (.returned v) ρ ≤ Q (.returned v) ρ * Assn.gc) :
    Tri w p (fun ρ => $ 1 * P ρ) (.seq s t) Q := by
  intro st ω h hf c hpre hd hin hok hw
  have hP := Assn.credits_mul_apply.mp hpre
  obtain ⟨o₁, st₁, k₁, h₁', c₁, hrun₁, hq₁, hd₁, hin₁, hok₁, hk₁⟩ :=
    h₁ st ω h hf (c - 1) hP hd hin hok hw
  cases o₁ with
  | returned v =>
    refine ⟨.returned v, st₁, k₁ + 1, h₁', c₁,
      runs_seq_iff.mpr (Or.inl ⟨v, k₁, hrun₁, rfl, rfl⟩), ?_, hd₁, hin₁, hok₁, by push_cast; omega⟩
    rw [← Assn.mul_gc_mul_gc]
    exact Assn.mul_le_mul_of_le (hret v _) le_rfl _ _ hq₁
  | normal =>
    obtain ⟨o₂, st₂, k₂, h₂', c₂, hrun₂, hq₂, hd₂, hin₂, hok₂, hk₂⟩ :=
      h₂.gc_pre st₁ ω h₁' hf c₁ hq₁ hd₁ hin₁ hok₁ (Runs.wordsOk hrun₁ hw).1
    exact ⟨o₂, st₂, k₁ + k₂ + 1, h₂', c₂,
      runs_seq_iff.mpr (Or.inr ⟨st₁, k₁, k₂, hrun₁, hrun₂, rfl⟩), hq₂, hd₂, hin₂, hok₂,
      by push_cast; omega⟩

/-- A sequence whose first part ends normally. -/
theorem seq_normal {s t : Stmt} {P R : Regs → Assn} {Q : Outcome → Regs → Assn}
    (h₁ : Tri w p P s fun o ρ => ⌜o = .normal⌝ * R ρ) (h₂ : Tri w p R t Q) :
    Tri w p (fun ρ => $ 1 * P ρ) (.seq s t) Q := by
  refine seq h₁ (h₂.mono_pre fun ρ => ?_) fun v ρ => ?_
  · exact Assn.pure_mul_le.mpr fun _ => le_rfl
  · exact Assn.pure_mul_le.mpr fun h => absurd h (by simp)

/-- A conditional pays for its test and one step, then runs the branch that the value of the
test chooses. -/
theorem cond {ρ : Regs} {c : ℤ} {H : Assn} {e : Expr} {v : ℕ} {s t : Stmt}
    {Q : Outcome → Regs → Assn} (he : EvalsTo w ρ H e v)
    (hs : v ≠ 0 → Tri w p (fun ρ' => ⌜ρ' = ρ⌝ * $ (c - (e.size + 1)) * H) s Q)
    (ht : v = 0 → Tri w p (fun ρ' => ⌜ρ' = ρ⌝ * $ (c - (e.size + 1)) * H) t Q) :
    Tri w p (fun ρ' => ⌜ρ' = ρ⌝ * $ c * H) (.cond e s t) Q := by
  intro st ω h hf c₀ hpre hd hin hok hw
  obtain ⟨hρ, hH⟩ := Assn.pure_credits_apply.mp hpre
  have hev := he.eval hρ hH hin.of_union_left
  have hpre' : (⌜st.regs = ρ⌝ * $ (c - (e.size + 1)) * H) h (c₀ - (e.size + 1)) :=
    Assn.pure_credits_apply.mpr ⟨hρ, by rwa [sub_sub_sub]⟩
  have hbr : Tri w p (fun ρ' => ⌜ρ' = ρ⌝ * $ (c - (e.size + 1)) * H)
      (if v = 0 then t else s) Q := by
    by_cases hv : v = 0
    · simpa [hv] using ht hv
    · simpa [hv] using hs hv
  obtain ⟨o, st', k, h', c', hrun, hq, hd', hin', hok', hk⟩ :=
    hbr st ω h hf _ hpre' hd hin hok hw
  exact ⟨o, st', e.size + k + 1, h', c', runs_cond_iff.mpr ⟨v, k, hev, hrun, rfl⟩, hq, hd', hin',
    hok', by push_cast; omega⟩

/-- **The loop rule.** The invariant `I a ρ` is indexed by `a`, whose measure `μ a` decreases at
each turn. At each test, the value `v` of the test is fixed by the invariant. The test costs
`e.size + 1`, paid from the invariant: on `v = 0` the loop ends and what is left gives the post;
on `v ≠ 0` the body runs, and either ends normally with the invariant at a smaller measure, or
returns with the post. The test is evaluated in the states of the triple, where the
registers, the memory and the owned addresses are words (`EvalsToW`). -/
theorem loop_words {α : Sort*} {e : Expr} {body : Stmt} (μ : α → ℕ) (I : α → Regs → Assn)
    {Q : Outcome → Regs → Assn}
    (hI : ∀ a ρ, ∃ v, EvalsToW w ρ (I a ρ) e v ∧
      (v = 0 → $ (-(e.size + 1)) * I a ρ ≤ Q .normal ρ * Assn.gc) ∧
      (v ≠ 0 → Tri w p (fun ρ' => ⌜ρ' = ρ⌝ * $ (-(e.size + 1)) * I a ρ) body
        (outcomePost (fun ρ' => ⨆ b, ⌜μ b < μ a⌝ * I b ρ') fun u => Q (.returned u)))) :
    Tri w p (fun ρ => ⨆ a, I a ρ) (.loop e body) Q := by
  suffices H : ∀ n a, μ a = n → Tri w p (I a) (.loop e body) Q from
    exists_pre fun a => H _ a rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rintro a rfl st ω h hf c hIa hd hin hok hw
  obtain ⟨v, hev, hz, hnz⟩ := hI a st.regs
  have hval := hev.eval rfl hw hIa hok hin.of_union_left
  have hpay : ($ (-(e.size + 1)) * I a st.regs) h (c - (e.size + 1)) :=
    Assn.credits_mul_apply.mpr (by rwa [show c - (e.size + 1) - -(e.size + 1 : ℤ) = c by ring])
  by_cases hv : v = 0
  · subst hv
    exact ⟨.normal, st, e.size + 1, h, c - (e.size + 1),
      runs_loop_iff.mpr (Or.inl ⟨hval, rfl, rfl, rfl⟩), hz rfl _ _ hpay, hd, hin, hok,
      by push_cast; omega⟩
  · have hpre : (⌜st.regs = st.regs⌝ * $ (-(e.size + 1)) * I a st.regs) h (c - (e.size + 1)) := by
      rw [mul_assoc]; exact Assn.pure_mul_apply.mpr ⟨rfl, hpay⟩
    obtain ⟨o₁, st₁, k₁, h₁, c₁, hrun₁, hq₁, hd₁, hin₁, hok₁, hk₁⟩ :=
      hnz hv st ω h hf _ hpre hd hin hok hw
    cases o₁ with
    | returned u =>
      exact ⟨.returned u, st₁, e.size + k₁ + 1, h₁, c₁,
        runs_loop_iff.mpr (Or.inr (Or.inl ⟨v, u, k₁, hval, hv, hrun₁, rfl, rfl⟩)), hq₁, hd₁,
        hin₁, hok₁, by push_cast; omega⟩
    | normal =>
      have hnext : Tri w p (fun ρ => (⨆ b, ⌜μ b < μ a⌝ * I b ρ) * Assn.gc) (.loop e body) Q :=
        gc_pre (exists_pre fun b => pure_pre fun hlt => ih (μ b) hlt b rfl)
      obtain ⟨o₂, st₂, k₂, h₂, c₂, hrun₂, hq₂, hd₂, hin₂, hok₂, hk₂⟩ :=
        hnext st₁ ω h₁ hf c₁ hq₁ hd₁ hin₁ hok₁ (Runs.wordsOk hrun₁ hw).1
      exact ⟨o₂, st₂, e.size + k₁ + k₂ + 1, h₂, c₂,
        runs_loop_iff.mpr (Or.inr (Or.inr ⟨v, st₁, k₁, k₂, hval, hv, hrun₁, hrun₂, rfl⟩)), hq₂,
        hd₂, hin₂, hok₂, by push_cast; omega⟩

/-- The loop rule with a test that has its value in every state (`EvalsTo`). -/
theorem loop {α : Sort*} {e : Expr} {body : Stmt} (μ : α → ℕ) (I : α → Regs → Assn)
    {Q : Outcome → Regs → Assn}
    (hI : ∀ a ρ, ∃ v, EvalsTo w ρ (I a ρ) e v ∧
      (v = 0 → $ (-(e.size + 1)) * I a ρ ≤ Q .normal ρ * Assn.gc) ∧
      (v ≠ 0 → Tri w p (fun ρ' => ⌜ρ' = ρ⌝ * $ (-(e.size + 1)) * I a ρ) body
        (outcomePost (fun ρ' => ⨆ b, ⌜μ b < μ a⌝ * I b ρ') fun u => Q (.returned u)))) :
    Tri w p (fun ρ => ⨆ a, I a ρ) (.loop e body) Q :=
  loop_words μ I fun a ρ => (hI a ρ).imp fun _ h => ⟨h.1.words, h.2⟩

/-- The loop rule with the measure itself as the index of the invariant. -/
theorem loop_nat {e : Expr} {body : Stmt} (I : ℕ → Regs → Assn) {Q : Outcome → Regs → Assn}
    (hI : ∀ n ρ, ∃ v, EvalsTo w ρ (I n ρ) e v ∧
      (v = 0 → $ (-(e.size + 1)) * I n ρ ≤ Q .normal ρ * Assn.gc) ∧
      (v ≠ 0 → Tri w p (fun ρ' => ⌜ρ' = ρ⌝ * $ (-(e.size + 1)) * I n ρ) body
        (outcomePost (fun ρ' => ⨆ m, ⌜m < n⌝ * I m ρ') fun u => Q (.returned u)))) :
    Tri w p (fun ρ => ⨆ n, I n ρ) (.loop e body) Q :=
  loop id I hI

end Tri

end WordRAM
