module

public import WordRAM.Sep.OracleProb

/-!
# Loops and random words in oracle triples that may fail

Mirrors `WordRAM/Sep/ProbLoop.lean` for `OTriP`:

* `OTriP.loop_nat` and `OTriP.loop_le`: a loop running at most `n` turns where each turn may fail
  with probability at most `δ` fails with probability at most `n * δ`.
* `OTriP.rand_seq` and `OTriP.rand_seq_bad`: averaging over a random word `u < 2 ^ w` drawn into
  register `r` before running `t`.
-/

@[expose] public section

open WordRAM.Sep MeasureTheory

namespace WordRAM

namespace OTriP

variable {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program}

/-- **A loop that runs at most `n` times under an oracle.** -/
theorem loop_nat {e : Expr} {body : Stmt} (I : ℕ → Regs → σ → Assn)
    {Q : Outcome → Regs → σ → Assn} {δ : ENNReal}
    (hI : ∀ n ρ ds, ∃ v, EvalsToO O.isPriv w ρ (I n ρ ds) e v ∧
      (v = 0 → $ (-(e.size + 1)) * I n ρ ds ≤ Q .normal ρ ds * Assn.gc) ∧
      (v ≠ 0 → n ≠ 0 ∧
        OTriP O w p (fun ρ' ds' => ⌜ρ' = ρ ∧ ds' = ds⌝ * $ (-(e.size + 1)) * I n ρ ds) body
          (outcomePostO (fun ρ' ds' => ⨆ m, ⌜m < n⌝ * I m ρ' ds') fun u => Q (.returned u)) δ))
    (n : ℕ) : OTriP O w p (I n) (.loop e body) Q (n * δ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro st ds h hf c hIn hd hin hok hw
  obtain ⟨v, hev, hz, hnz⟩ := hI n st.regs ds
  have hval := hev.eval rfl hIn hok hin.of_union_left
  have hpay : ($ (-(e.size + 1)) * I n st.regs ds) h (c - (e.size + 1)) :=
    Assn.credits_mul_apply.mpr (by rwa [show c - (e.size + 1) - -(e.size + 1 : ℤ) = c by ring])
  by_cases hv : v = 0
  · subst hv
    exact coins_not_oEndsOk_of_forall (fun ω => ⟨.normal, st, ds, e.size + 1, h, c - (e.size + 1),
      runsO_loop_iff.mpr (Or.inl ⟨hval, rfl, rfl, rfl, rfl⟩), hz rfl _ _ hpay, hd, hin, hok,
      by push_cast; omega⟩) _
  · obtain ⟨hn, hbody⟩ := hnz hv
    have hpre : (⌜st.regs = st.regs ∧ ds = ds⌝ * $ (-(e.size + 1)) * I n st.regs ds) h
        (c - (e.size + 1)) := by
      rw [mul_assoc]; exact Assn.pure_mul_apply.mpr ⟨⟨rfl, rfl⟩, hpay⟩
    have hnext : OTriP O w p (fun ρ ds' => (⨆ m, ⌜m < n⌝ * I m ρ ds') * Assn.gc) (.loop e body) Q
        (((n - 1 : ℕ) : ENNReal) * δ) :=
      gc_pre (exists_pre fun m => pure_pre fun hlt =>
        (ih m hlt).mono_bound (by gcongr; omega))
    calc coins {ω | ¬ OEndsOk O w p ω (.loop e body) Q st ds hf c}
        ≤ δ + ((n - 1 : ℕ) : ENNReal) * δ := by
          refine coins_not_oEndsOk_bind
            (R := outcomePostO (fun ρ' ds' => ⨆ m, ⌜m < n⌝ * I m ρ' ds')
              fun u => Q (.returned u)) hw
            (hbody st ds h hf _ hpre hd hin hok hw) hnext ?_ ?_
          · intro ω u st₁ ds₁ k₁ hrun h₁ c₁ hq hd₁ hin₁ hok₁ hk
            exact ⟨.returned u, st₁, ds₁, e.size + k₁ + 1, h₁, c₁,
              runsO_loop_iff.mpr (Or.inr (Or.inl ⟨v, u, k₁, hval, hv, hrun, rfl, rfl⟩)), hq, hd₁,
              hin₁, hok₁, by push_cast; omega⟩
          · rintro ω st₁ ds₁ k₁ c₁ hrun hk
              ⟨o₂, st₂, ds₂, k₂, h₂, c₂, hrun₂, hq₂, hd₂, hin₂, hok₂, hk₂⟩
            exact ⟨o₂, st₂, ds₂, e.size + k₁ + k₂ + 1, h₂, c₂,
              runsO_loop_iff.mpr (Or.inr (Or.inr ⟨v, st₁, ds₁, k₁, k₂, hval, hv, hrun, hrun₂, rfl⟩)),
              hq₂, hd₂, hin₂, hok₂, by push_cast; omega⟩
      _ = n * δ := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
          rw [Nat.succ_sub_one]
          push_cast
          ring

/-- The loop rule with the invariant taken at any index up to `n`. -/
theorem loop_le {e : Expr} {body : Stmt} (I : ℕ → Regs → σ → Assn)
    {Q : Outcome → Regs → σ → Assn} {δ : ENNReal}
    (hI : ∀ n ρ ds, ∃ v, EvalsToO O.isPriv w ρ (I n ρ ds) e v ∧
      (v = 0 → $ (-(e.size + 1)) * I n ρ ds ≤ Q .normal ρ ds * Assn.gc) ∧
      (v ≠ 0 → n ≠ 0 ∧
        OTriP O w p (fun ρ' ds' => ⌜ρ' = ρ ∧ ds' = ds⌝ * $ (-(e.size + 1)) * I n ρ ds) body
          (outcomePostO (fun ρ' ds' => ⨆ m, ⌜m < n⌝ * I m ρ' ds') fun u => Q (.returned u)) δ))
    (n : ℕ) : OTriP O w p (fun ρ ds => ⨆ m, ⌜m ≤ n⌝ * I m ρ ds) (.loop e body) Q (n * δ) :=
  exists_pre fun m => pure_pre fun hm => (loop_nat I hI m).mono_bound (by gcongr)

private theorem wordsOk_update {st : State} (hw : WordsOk w st) (r : ℕ) {u : ℕ}
    (hu : u < 2 ^ w) (q : ℕ) :
    WordsOk w { st with regs := Function.update st.regs r u, pos := q } := by
  refine ⟨fun x => ?_, hw.2⟩
  by_cases hx : x = r
  · subst hx; simpa using hu
  · simpa [Function.update_of_ne hx] using hw.1 x

/-- **Averaging over a random word under an oracle.** -/
theorem rand_seq {ρ : Regs} {ds : σ} {c : ℤ} {H : Assn} {r : ℕ} {t : Stmt}
    {Q : Outcome → Regs → σ → Assn} {δ : ℕ → ENNReal}
    (ht : ∀ u < 2 ^ w,
      OTriP O w p (fun ρ' ds' => ⌜ρ' = Function.update ρ r u ∧ ds' = ds⌝ * $ (c - 2) * H)
        t Q (δ u)) :
    OTriP O w p (fun ρ' ds' => ⌜ρ' = ρ ∧ ds' = ds⌝ * $ c * H) (.seq (.rand r) t) Q
      ((2 ^ w : ENNReal)⁻¹ * ∑ u ∈ Finset.range (2 ^ w), δ u) := by
  intro st ds₀ h hf c₀ hpre hd hin hok hw
  obtain ⟨⟨hρ, hds⟩, hH⟩ := Assn.pure_credits_apply.mp hpre
  let stu : ℕ → State := fun u =>
    { st with regs := Function.update st.regs r u, pos := st.pos + w }
  let A : ℕ → Set (ℕ → Bool) := fun u => {ω | readWord ω st.pos w = u}
  let B : ℕ → Set (ℕ → Bool) := fun u => {ω | ¬ OEndsOk O w p ω t Q (stu u) ds₀ hf (c₀ - 2)}
  have hsub : {ω | ¬ OEndsOk O w p ω (.seq (.rand r) t) Q st ds₀ hf c₀} ⊆
      ⋃ u ∈ Finset.range (2 ^ w), A u ∩ B u := by
    intro ω hω
    have hω : ¬ OEndsOk O w p ω (.seq (.rand r) t) Q st ds₀ hf c₀ := hω
    refine Set.mem_iUnion₂.mpr ⟨readWord ω st.pos w, Finset.mem_range.mpr (readWord_lt _ _ _),
      rfl, fun hend => hω ?_⟩
    obtain ⟨o, st', ds', k, h', c', hrun, hq, hd', hin', hok', hk⟩ := hend
    exact ⟨o, st', ds', 1 + k + 1, h', c',
      runsO_seq_iff.mpr (Or.inr ⟨stu (readWord ω st.pos w), ds₀, 1, k,
        runsO_rand_iff.mpr ⟨rfl, rfl, rfl, rfl⟩, hrun, rfl⟩),
      hq, hd', hin', hok', by push_cast; omega⟩
  calc coins {ω | ¬ OEndsOk O w p ω (.seq (.rand r) t) Q st ds₀ hf c₀}
      ≤ coins (⋃ u ∈ Finset.range (2 ^ w), A u ∩ B u) := measure_mono hsub
    _ ≤ ∑ u ∈ Finset.range (2 ^ w), coins (A u ∩ B u) := measure_biUnion_finset_le _ _
    _ = ∑ u ∈ Finset.range (2 ^ w), (2 ^ w : ENNReal)⁻¹ * coins (B u) := by
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [coins_inter_eq_mul_lt_ge (st.pos + w) ?_
            (dependsOn_not_oEndsOk O w p t Q (stu u) ds₀ hf _),
          coins_readWord_eq _ _ _ (Finset.mem_range.mp hu)]
        intro ω₁ ω₂ heq
        show (readWord ω₁ st.pos w = u) = (readWord ω₂ st.pos w = u)
        rw [readWord_congr fun i _ hi => heq i hi]
    _ ≤ ∑ u ∈ Finset.range (2 ^ w), (2 ^ w : ENNReal)⁻¹ * δ u := by
        gcongr with u hu
        have hu' := Finset.mem_range.mp hu
        refine ht u hu' (stu u) ds₀ h hf (c₀ - 2) (Assn.pure_credits_apply.mpr ⟨?_, ?_⟩)
          hd hin hok (wordsOk_update hw r hu' _)
        · exact ⟨by simp only [stu, hρ], hds⟩
        · rwa [sub_sub_sub_cancel_right]
    _ = (2 ^ w : ENNReal)⁻¹ * ∑ u ∈ Finset.range (2 ^ w), δ u := (Finset.mul_sum _ _ _).symm

/-- Averaging with a set of bad words under an oracle. -/
theorem rand_seq_bad {ρ : Regs} {ds : σ} {c : ℤ} {H : Assn} {r : ℕ} {t : Stmt}
    {Q : Outcome → Regs → σ → Assn} (bad : ℕ → Prop) [DecidablePred bad]
    (ht : ∀ u < 2 ^ w, ¬ bad u →
      OTri O w p (fun ρ' ds' => ⌜ρ' = Function.update ρ r u ∧ ds' = ds⌝ * $ (c - 2) * H) t Q) :
    OTriP O w p (fun ρ' ds' => ⌜ρ' = ρ ∧ ds' = ds⌝ * $ c * H) (.seq (.rand r) t) Q
      ((((Finset.range (2 ^ w)).filter bad).card : ENNReal) / 2 ^ w) := by
  refine (rand_seq (δ := fun u => if bad u then 1 else 0) fun u hu => ?_).mono_bound
    (le_of_eq ?_)
  · by_cases hb : bad u
    · simp only [hb, ite_true]; exact of_one_le le_rfl
    · simp only [hb, ite_false]; exact of_otri (ht u hu hb)
  · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one,
      div_eq_mul_inv, mul_comm]

end OTriP

end WordRAM
