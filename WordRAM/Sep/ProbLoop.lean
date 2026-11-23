module

public import WordRAM.Sep.Prob

/-!
# Loops and random words in triples that may fail

* `TriP.loop_nat`: a loop that runs at most `n` more times, by an invariant `I n` whose index is
  the number of turns that may still run. Each turn of the body may fail with probability `δ`,
  so the loop may fail with probability `n * δ`. The rule asks that the body runs only when a
  turn is left: a test that is not `0` needs `n ≠ 0`. Without this condition the rule is false,
  since a body that returns may run once at index `0`. Take `n = 0`, the test `1`, the body
  `r := rand; ret r`, and the post "the returned value is not `0`". The body ends by a return,
  so the invariant after a normal end is never needed, and the body has the bound `δ = 2⁻ʷ` (it
  fails when the word is `0`). Then the loop fails with probability `2⁻ʷ`, which is more than
  `0 * δ`.
* `TriP.rand_seq`: the averaging rule. A random word `u`, then `t`. When `t` fails with
  probability at most `δ u` for each value `u`, the whole fails with probability at most the
  average of `δ u` over the `2 ^ w` words. The word is read from bits before the position at
  which `t` starts, and `t` reads only bits from that position on, so the two are independent.
-/

@[expose] public section

open WordRAM.Sep MeasureTheory

namespace WordRAM

namespace TriP

variable {w : ℕ} {p : Program}

/-- **A loop that runs at most `n` times.** The invariant `I n` holds when at most `n` turns are
left. At each test, the value `v` of the test is fixed by the invariant. On `v = 0` the loop
ends, and what is left gives the post. On `v ≠ 0` a turn is left (`n ≠ 0`), and the body, which
may fail with probability `δ`, either ends normally with the invariant at a smaller index or
returns with the post. The loop fails with probability at most `n * δ`. -/
theorem loop_nat {e : Expr} {body : Stmt} (I : ℕ → Regs → Assn) {Q : Outcome → Regs → Assn}
    {δ : ENNReal}
    (hI : ∀ n ρ, ∃ v, EvalsTo w ρ (I n ρ) e v ∧
      (v = 0 → $ (-(e.size + 1)) * I n ρ ≤ Q .normal ρ * Assn.gc) ∧
      (v ≠ 0 → n ≠ 0 ∧ TriP w p (fun ρ' => ⌜ρ' = ρ⌝ * $ (-(e.size + 1)) * I n ρ) body
        (outcomePost (fun ρ' => ⨆ m, ⌜m < n⌝ * I m ρ') fun u => Q (.returned u)) δ))
    (n : ℕ) : TriP w p (I n) (.loop e body) Q (n * δ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro st h hf c hIn hd hin hok hw
  obtain ⟨v, hev, hz, hnz⟩ := hI n st.regs
  have hval := hev.eval rfl hIn hin.of_union_left
  have hpay : ($ (-(e.size + 1)) * I n st.regs) h (c - (e.size + 1)) :=
    Assn.credits_mul_apply.mpr (by rwa [show c - (e.size + 1) - -(e.size + 1 : ℤ) = c by ring])
  by_cases hv : v = 0
  · -- The loop ends at once, on every sequence.
    subst hv
    exact coins_not_endsOk_of_forall (fun ω => ⟨.normal, st, e.size + 1, h, c - (e.size + 1),
      runs_loop_iff.mpr (Or.inl ⟨hval, rfl, rfl, rfl⟩), hz rfl _ _ hpay, hd, hin, hok,
      by push_cast; omega⟩) _
  · -- One turn of the body, then the loop from a smaller index.
    obtain ⟨hn, hbody⟩ := hnz hv
    have hpre : (⌜st.regs = st.regs⌝ * $ (-(e.size + 1)) * I n st.regs) h
        (c - (e.size + 1)) := by
      rw [mul_assoc]; exact Assn.pure_mul_apply.mpr ⟨rfl, hpay⟩
    have hnext : TriP w p (fun ρ => (⨆ m, ⌜m < n⌝ * I m ρ) * Assn.gc) (.loop e body) Q
        (((n - 1 : ℕ) : ENNReal) * δ) :=
      gc_pre (exists_pre fun m => pure_pre fun hlt =>
        (ih m hlt).mono_bound (by gcongr; omega))
    calc coins {ω | ¬ EndsOk w p ω (.loop e body) Q st hf c}
        ≤ δ + ((n - 1 : ℕ) : ENNReal) * δ := by
          refine coins_not_endsOk_bind
            (R := outcomePost (fun ρ' => ⨆ m, ⌜m < n⌝ * I m ρ') fun u => Q (.returned u)) hw
            (hbody st h hf _ hpre hd hin hok hw) hnext ?_ ?_
          · intro ω u st₁ k₁ hrun h₁ c₁ hq hd₁ hin₁ hok₁ hk
            exact ⟨.returned u, st₁, e.size + k₁ + 1, h₁, c₁,
              runs_loop_iff.mpr (Or.inr (Or.inl ⟨v, u, k₁, hval, hv, hrun, rfl, rfl⟩)), hq, hd₁,
              hin₁, hok₁, by push_cast; omega⟩
          · rintro ω st₁ k₁ c₁ hrun hk ⟨o₂, st₂, k₂, h₂, c₂, hrun₂, hq₂, hd₂, hin₂, hok₂, hk₂⟩
            exact ⟨o₂, st₂, e.size + k₁ + k₂ + 1, h₂, c₂,
              runs_loop_iff.mpr (Or.inr (Or.inr ⟨v, st₁, k₁, k₂, hval, hv, hrun, hrun₂, rfl⟩)),
              hq₂, hd₂, hin₂, hok₂, by push_cast; omega⟩
      _ = n * δ := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
          rw [Nat.succ_sub_one]
          push_cast
          ring

/-- The loop rule with the invariant taken at any index up to `n`. -/
theorem loop_le {e : Expr} {body : Stmt} (I : ℕ → Regs → Assn) {Q : Outcome → Regs → Assn}
    {δ : ENNReal}
    (hI : ∀ n ρ, ∃ v, EvalsTo w ρ (I n ρ) e v ∧
      (v = 0 → $ (-(e.size + 1)) * I n ρ ≤ Q .normal ρ * Assn.gc) ∧
      (v ≠ 0 → n ≠ 0 ∧ TriP w p (fun ρ' => ⌜ρ' = ρ⌝ * $ (-(e.size + 1)) * I n ρ) body
        (outcomePost (fun ρ' => ⨆ m, ⌜m < n⌝ * I m ρ') fun u => Q (.returned u)) δ))
    (n : ℕ) : TriP w p (fun ρ => ⨆ m, ⌜m ≤ n⌝ * I m ρ) (.loop e body) Q (n * δ) :=
  exists_pre fun m => pure_pre fun hm => (loop_nat I hI m).mono_bound (by gcongr)

private theorem wordsOk_update {st : State} (hw : WordsOk w st) (r : ℕ) {u : ℕ}
    (hu : u < 2 ^ w) (q : ℕ) :
    WordsOk w { st with regs := Function.update st.regs r u, pos := q } := by
  refine ⟨fun x => ?_, hw.2⟩
  by_cases hx : x = r
  · subst hx; simpa using hu
  · simpa [Function.update_of_ne hx] using hw.1 x

/-- **Averaging over a random word.** A random word in register `r`, then `t`. For each word `u`,
`t` started with `u` in `r` fails with probability at most `δ u`. Then the whole fails with
probability at most the average of `δ u`. The cost `2` is `1` for `rand` and `1` for the
sequence. For several random words, use the rule once for each: the bound of `t` may itself be
an average. -/
theorem rand_seq {ρ : Regs} {c : ℤ} {H : Assn} {r : ℕ} {t : Stmt} {Q : Outcome → Regs → Assn}
    {δ : ℕ → ENNReal}
    (ht : ∀ u < 2 ^ w,
      TriP w p (fun ρ' => ⌜ρ' = Function.update ρ r u⌝ * $ (c - 2) * H) t Q (δ u)) :
    TriP w p (fun ρ' => ⌜ρ' = ρ⌝ * $ c * H) (.seq (.rand r) t) Q
      ((2 ^ w : ENNReal)⁻¹ * ∑ u ∈ Finset.range (2 ^ w), δ u) := by
  intro st h hf c₀ hpre hd hin hok hw
  obtain ⟨hρ, hH⟩ := Assn.pure_credits_apply.mp hpre
  -- The state after `rand` when the word is `u`.
  let stu : ℕ → State := fun u =>
    { st with regs := Function.update st.regs r u, pos := st.pos + w }
  let A : ℕ → Set (ℕ → Bool) := fun u => {ω | readWord ω st.pos w = u}
  let B : ℕ → Set (ℕ → Bool) := fun u => {ω | ¬ EndsOk w p ω t Q (stu u) hf (c₀ - 2)}
  have hsub : {ω | ¬ EndsOk w p ω (.seq (.rand r) t) Q st hf c₀} ⊆
      ⋃ u ∈ Finset.range (2 ^ w), A u ∩ B u := by
    intro ω hω
    have hω : ¬ EndsOk w p ω (.seq (.rand r) t) Q st hf c₀ := hω
    refine Set.mem_iUnion₂.mpr ⟨readWord ω st.pos w, Finset.mem_range.mpr (readWord_lt _ _ _),
      rfl, fun hend => hω ?_⟩
    obtain ⟨o, st', k, h', c', hrun, hq, hd', hin', hok', hk⟩ := hend
    exact ⟨o, st', 1 + k + 1, h', c', runs_seq_iff.mpr (Or.inr ⟨stu (readWord ω st.pos w), 1, k,
      runs_rand_iff.mpr ⟨rfl, rfl, rfl⟩, hrun, rfl⟩), hq, hd', hin', hok', by push_cast; omega⟩
  calc coins {ω | ¬ EndsOk w p ω (.seq (.rand r) t) Q st hf c₀}
      ≤ coins (⋃ u ∈ Finset.range (2 ^ w), A u ∩ B u) := measure_mono hsub
    _ ≤ ∑ u ∈ Finset.range (2 ^ w), coins (A u ∩ B u) := measure_biUnion_finset_le _ _
    _ = ∑ u ∈ Finset.range (2 ^ w), (2 ^ w : ENNReal)⁻¹ * coins (B u) := by
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [coins_inter_eq_mul_lt_ge (st.pos + w) ?_ (dependsOn_not_endsOk t Q (stu u) hf _),
          coins_readWord_eq _ _ _ (Finset.mem_range.mp hu)]
        intro ω₁ ω₂ heq
        show (readWord ω₁ st.pos w = u) = (readWord ω₂ st.pos w = u)
        rw [readWord_congr fun i _ hi => heq i hi]
    _ ≤ ∑ u ∈ Finset.range (2 ^ w), (2 ^ w : ENNReal)⁻¹ * δ u := by
        gcongr with u hu
        have hu' := Finset.mem_range.mp hu
        refine ht u hu' (stu u) h hf (c₀ - 2) (Assn.pure_credits_apply.mpr ⟨?_, ?_⟩) hd hin hok
          (wordsOk_update hw r hu' _)
        · simp only [stu, hρ]
        · rwa [sub_sub_sub_cancel_right]
    _ = (2 ^ w : ENNReal)⁻¹ * ∑ u ∈ Finset.range (2 ^ w), δ u := (Finset.mul_sum _ _ _).symm

/-- Averaging with a set of bad words: when `t` holds for every sequence outside the words `u`
with `bad u`, the whole fails with probability at most the number of bad words over `2 ^ w`. -/
theorem rand_seq_bad {ρ : Regs} {c : ℤ} {H : Assn} {r : ℕ} {t : Stmt}
    {Q : Outcome → Regs → Assn} (bad : ℕ → Prop) [DecidablePred bad]
    (ht : ∀ u < 2 ^ w, ¬ bad u →
      Tri w p (fun ρ' => ⌜ρ' = Function.update ρ r u⌝ * $ (c - 2) * H) t Q) :
    TriP w p (fun ρ' => ⌜ρ' = ρ⌝ * $ c * H) (.seq (.rand r) t) Q
      ((((Finset.range (2 ^ w)).filter bad).card : ENNReal) / 2 ^ w) := by
  refine (rand_seq (δ := fun u => if bad u then 1 else 0) fun u hu => ?_).mono_bound
    (le_of_eq ?_)
  · by_cases hb : bad u
    · simp only [hb, ite_true]; exact of_one_le le_rfl
    · simp only [hb, ite_false]; exact of_tri (ht u hu hb)
  · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one,
      div_eq_mul_inv, mul_comm]

end TriP

end WordRAM
