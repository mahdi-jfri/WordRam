module

public import WordRAMCslib.Prob.Driven
public import WordRAM.Coins
import WordRAMCslib.Prob.Rejection

/-!
# Distribution law and word-count tail bound for driven runs

Connects `drivenRun` under `WordRAM.coins` to `Cslib.WordRAM.evalRand` and `WordRAMCslib.cslibProb`
via `drivenWeight`: `c = 1` gives `cslibProb_eq_coins` and `iSup_cslibProb_eq_coins`; `c = 4 / 3`
gives the exponential word-count tail bound `cslibProb_le_words_add_pow`.
-/

public section

namespace WordRAMCslib

open MeasureTheory Cslib.WordRAM

section
variable {B : Basis} {r : ℕ}

/-- Event that a `T`-step driven run reads `m` words and lands in `A`. -/
private def drivenEvent (w : ℕ) (p : Program B r) (T : ℕ) (cfg : RandCfg r)
    (pos m : ℕ) (A : Set (RandCfg r)) : Set (ℕ → Bool) :=
  {ω | ∃ cfg' q, drivenRun w p T (cfg, pos) ω = some (cfg', q) ∧
    drivenWords w p T (cfg, pos) ω = some m ∧ cfg' ∈ A}

/-- Generating-function weight `∑' m, c ^ m * coins (drivenEvent ... m A)`. -/
private noncomputable def drivenWeight (w : ℕ) (p : Program B r) (c : ENNReal) (T : ℕ)
    (cfg : RandCfg r) (pos : ℕ) (A : Set (RandCfg r)) : ENNReal :=
  ∑' m : ℕ, c ^ m * WordRAM.coins (drivenEvent w p T cfg pos m A)

private theorem dependsOn_drivenEvent (w : ℕ) (p : Program B r) (T : ℕ) (cfg : RandCfg r)
    (pos m : ℕ) (A : Set (RandCfg r)) :
    DependsOn (· ∈ drivenEvent w p T cfg pos m A) (Set.Ico pos (pos + m * w)) := fun _ _ heq =>
  propext
    ⟨fun ⟨c, q, hr, hm, hA⟩ =>
        let ⟨hr', hm'⟩ := driven_congr_Ico ⟨hr, hm⟩ heq
        ⟨c, q, hr', hm', hA⟩,
      fun ⟨c, q, hr, hm, hA⟩ =>
        let ⟨hr', hm'⟩ := driven_congr_Ico ⟨hr, hm⟩ fun _ h => (heq _ h).symm
        ⟨c, q, hr', hm', hA⟩⟩

private theorem measurableSet_drivenEvent (w : ℕ) (p : Program B r) (T : ℕ) (cfg : RandCfg r)
    (pos m : ℕ) (A : Set (RandCfg r)) :
    MeasurableSet (drivenEvent w p T cfg pos m A) :=
  WordRAM.measurableSet_of_dependsOn_finite (Set.finite_Ico ..) (dependsOn_drivenEvent ..)

private theorem pairwise_disjoint_drivenEvent (w : ℕ) (p : Program B r) (T : ℕ) (cfg : RandCfg r)
    (pos : ℕ) (A : Set (RandCfg r)) :
    Pairwise fun m₁ m₂ =>
      Disjoint (drivenEvent w p T cfg pos m₁ A) (drivenEvent w p T cfg pos m₂ A) :=
  fun _ _ hne => Set.disjoint_left.mpr fun _ ⟨_, _, _, h₁, _⟩ ⟨_, _, _, h₂, _⟩ =>
    hne (Option.some.inj (h₁.symm.trans h₂))

variable {w : ℕ} {p : Program B r}

private theorem drivenWeight_zero (c : ENNReal) (cfg : RandCfg r) (pos : ℕ)
    (A : Set (RandCfg r)) :
    drivenWeight w p c 0 cfg pos A = A.indicator 1 cfg := by
  rw [drivenWeight, tsum_eq_single 0 fun m hm => by simp [drivenEvent, drivenWords, Ne.symm hm]]
  by_cases hA : cfg ∈ A <;> simp [drivenEvent, drivenWords, hA]

private theorem drivenWeight_succ_det {c : ENNReal} {T : ℕ} {cfg cfg₁ : RandCfg r} {pos : ℕ}
    (A : Set (RandCfg r))
    (hst : ∀ ω, drivenStep w p (cfg, pos) ω = some (cfg₁, pos))
    (hsw : ∀ ω, drivenStepWords w p (cfg, pos) ω = some 0) :
    drivenWeight w p c (T + 1) cfg pos A = drivenWeight w p c T cfg₁ pos A :=
  tsum_congr fun m => congrArg (c ^ m * WordRAM.coins ·) <| Set.ext fun ω => by
    simp only [drivenEvent, Set.mem_ofPred_eq, drivenRun_succ, drivenWords, hst ω, hsw ω, zero_add]
    cases drivenWords w p T (cfg₁, pos) ω <;> simp

private theorem drivenWeight_succ_rand {c : ENNReal} {T : ℕ} {s : State r} {pos : ℕ}
    {dst src : Fin r} (hp : p[s.pc]? = some (.rand dst src)) (hfit : Fits w (s.data.regs src))
    (A : Set (RandCfg r)) :
    drivenWeight w p c (T + 1) (.running s) pos A =
      ∑ u : Fin (s.data.regs src + 1), ∑' j : ℕ, c ^ (j + 1) *
        WordRAM.coins {ω | rejIndex w (s.data.regs src) ω pos = some j ∧
          WordRAM.readWord ω (pos + j * w) w % (s.data.regs src + 1) = u.val} *
        drivenWeight w p c T (.running ⟨s.pc + 1, s.data.set dst u.val⟩) (pos + (j + 1) * w) A := by
  let k := s.data.regs src
  let nextCfg (u : ℕ) : RandCfg r := .running ⟨s.pc + 1, s.data.set dst u⟩
  let Erej (j : ℕ) (u : Fin (k + 1)) :=
    {ω | rejIndex w k ω pos = some j ∧ WordRAM.readWord ω (pos + j * w) w % (k + 1) = u.val}
  let Etail (j : ℕ) (u : Fin (k + 1)) (m₂ : ℕ) :=
    drivenEvent w p T (nextCfg u.val) (pos + (j + 1) * w) m₂ A
  let F (m : ℕ) (q : ℕ × Fin (k + 1) × ℕ) :=
    ⋃ (_ : q.1 + 1 + q.2.2 = m), Erej q.1 q.2.1 ∩ Etail q.1 q.2.1 q.2.2
  have hstep : ∀ m, WordRAM.coins (drivenEvent w p (T + 1) (.running s) pos m A) =
      ∑' q : ℕ × Fin (k + 1) × ℕ,
        if q.1 + 1 + q.2.2 = m then
          WordRAM.coins (Erej q.1 q.2.1) * WordRAM.coins (Etail q.1 q.2.1 q.2.2)
        else 0 := fun m => by
    have hev : drivenEvent w p (T + 1) (.running s) pos m A = ⋃ q, F m q := by
      ext ω
      simp only [drivenEvent, Set.mem_ofPred_eq, Set.mem_iUnion, Prod.exists, F, exists_prop]
      refine ⟨fun ⟨c, q, hr, hw, hA⟩ => ?_,
        fun ⟨j, u, m₂, hm, ⟨hrej, hmod⟩, c, q, hr, hw, hA⟩ => ?_⟩
      · obtain ⟨j, m₂, hrej, hm, hr, hw⟩ := (driven_succ_rand_iff hp hfit).mp ⟨hr, hw⟩
        exact ⟨j, ⟨_, Nat.mod_lt _ (Nat.succ_pos _)⟩, m₂, hm, ⟨hrej, rfl⟩, c, q, hr, hw, hA⟩
      · have h := (driven_succ_rand_iff hp hfit).mpr ⟨j, m₂, hrej, hm, hmod ▸ hr, hmod ▸ hw⟩
        exact ⟨c, q, h.1, h.2, hA⟩
    have hdisj : Pairwise fun p₁ p₂ => Disjoint (F m p₁) (F m p₂) :=
      fun ⟨j₁, u₁, m₁⟩ ⟨j₂, u₂, m₂⟩ hne =>
        Set.disjoint_left.mpr fun _ h₁ h₂ => hne <| by
          simp only [F, Set.mem_iUnion, exists_prop] at h₁ h₂
          rcases h₁ with ⟨_, ⟨hj₁, hu₁⟩, _, _, _, hm₁, _⟩
          rcases h₂ with ⟨_, ⟨hj₂, hu₂⟩, _, _, _, hm₂, _⟩
          cases Option.some.inj (hj₁.symm.trans hj₂)
          cases Fin.ext (hu₁.symm.trans hu₂)
          exact Prod.ext rfl (Prod.ext rfl (Option.some.inj (hm₁.symm.trans hm₂)))
    have hmeas : ∀ q, MeasurableSet (F m q) := fun _ =>
      MeasurableSet.iUnion fun _ =>
        (WordRAM.measurableSet_of_dependsOn_finite (Set.finite_Ico ..)
          (dependsOn_rejIndex_and_mod ..)).inter (measurableSet_drivenEvent ..)
    rw [hev, measure_iUnion hdisj hmeas]
    refine tsum_congr fun ⟨j, u, m₂⟩ => by
      by_cases hm : j + 1 + m₂ = m <;>
        simp only [F, hm, ↓reduceIte, Set.iUnion_true, Set.iUnion_false, measure_empty]
      exact WordRAM.coins_inter_eq_mul_lt_ge (pos + (j + 1) * w)
        ((dependsOn_rejIndex_and_mod w k pos j u.val).mono fun _ (h : _ ∈ Set.Ico _ _) => h.2)
        ((dependsOn_drivenEvent w p T (nextCfg u.val) (pos + (j + 1) * w) m₂ A).mono
          fun _ (h : _ ∈ Set.Ico _ _) => h.1)
  unfold drivenWeight
  simp_rw [hstep, ← ENNReal.tsum_mul_left, mul_ite, mul_zero]
  rw [tsum_comm]
  simp_rw [tsum_ite_eq', tsum_prod']
  rw [tsum_comm, tsum_fintype]
  exact Finset.sum_congr rfl fun u _ => tsum_congr fun j =>
    tsum_congr fun _ => by dsimp only [Erej, Etail, nextCfg, k]; rw [pow_add]; ring

/-- At `c = 1`, `drivenWeight` agrees with `runRand` evaluated as an outer measure. -/
private theorem drivenWeight_one_eq_evalRand (T : ℕ) (cfg : RandCfg r) (pos : ℕ)
    (A : Set (RandCfg r)) :
    ((runRand w p T cfg).eval).toOuterMeasure A = drivenWeight w p 1 T cfg pos A := by
  induction T generalizing cfg pos with
  | zero =>
    rw [runRand_zero, Cslib.ProbComp.eval_pure, PMF.toOuterMeasure_pure_apply, drivenWeight_zero]
    simp [Set.indicator]
  | succ T ih =>
    rcases drivenStep_det_or_rand (w := w) (p := p) cfg pos with
      ⟨cfg₁, hst, hsw, hsr⟩ | ⟨s, dst, src, rfl, hpc, hfit⟩
    · rw [runRand_succ, hsr, pure_bind, drivenWeight_succ_det A hst hsw, ih]
    · rw [drivenWeight_succ_rand hpc hfit A, runRand_succ, stepRand_rand_of_fits hpc hfit,
        bind_assoc]
      simp only [pure_bind, Cslib.ProbComp.eval_bind, Cslib.ProbComp.eval_unifFin,
        PMF.toOuterMeasure_bind_apply, tsum_fintype,
        Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp_rw [one_pow, one_mul, ← ih, ENNReal.tsum_mul_right,
        (tsum_coins_rejIndex_and_mod_and_pow hfit u.isLt pos).1]

/-- Exponential moment bound on the number of words read by a `T`-step driven run. -/
private theorem drivenWeight_four_thirds_le (T : ℕ) (cfg : RandCfg r) (pos : ℕ) :
    drivenWeight w p ((4 : ENNReal) / 3) T cfg pos Set.univ ≤ (2 : ENNReal) ^ T := by
  induction T generalizing cfg pos with
  | zero => simp [drivenWeight_zero]
  | succ T ih =>
    rcases drivenStep_det_or_rand (w := w) (p := p) cfg pos with
      ⟨cfg₁, hst, hsw, -⟩ | ⟨s, dst, src, rfl, hpc, hfit⟩
    · rw [drivenWeight_succ_det Set.univ hst hsw]
      exact le_trans (ih cfg₁ pos) (by gcongr; norm_num; omega)
    · rw [drivenWeight_succ_rand hpc hfit Set.univ]
      refine le_trans (Finset.sum_le_sum fun u _ =>
          ((tsum_le_tsum fun j => mul_le_mul_right (ih _ _) _).trans_eq
            ENNReal.tsum_mul_right).trans
          (mul_le_mul_left (tsum_coins_rejIndex_and_mod_and_pow hfit u.isLt pos).2 _)) ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
        mul_left_comm, ENNReal.mul_inv_cancel (by positivity) (by simp), mul_one, pow_succ']
end

/-- `cslibProb w p input T S` is the `WordRAM.coins`-probability that `drivenRun` halts in `S`. -/
theorem cslibProb_eq_coins {r : ℕ} (w : ℕ) (p : Program .standard r) (input : List ℕ)
    (T pos : ℕ) (S : Set (List ℕ)) :
    cslibProb w p input T S = WordRAM.coins {ω | ∃ cfg q,
      drivenRun w p T (.running (.init input), pos) ω = some (cfg, q) ∧
        ∃ l ∈ S, HaltedWith w l cfg} := by
  let A : Set (RandCfg r) := {cfg | ∃ l ∈ S, HaltedWith w l cfg}
  have hsum : cslibProb w p input T S =
      ∑' m, WordRAM.coins (drivenEvent w p T (.running (.init input)) pos m A) := by
    simpa [drivenWeight, cslibProb, evalRand, A] using
      drivenWeight_one_eq_evalRand (w := w) (p := p) T _ pos A
  rw [hsum, ← measure_iUnion (pairwise_disjoint_drivenEvent ..)
    fun _ => measurableSet_drivenEvent ..]
  congr 1
  ext ω
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, drivenEvent, A]
  refine ⟨fun ⟨_, c, q, hr, _, hA⟩ => ⟨c, q, hr, hA⟩, fun ⟨c, q, hr, hA⟩ => ?_⟩
  obtain ⟨m, hm, _⟩ := drivenRun_pos_eq_add_words hr
  exact ⟨m, c, q, hr, hm, hA⟩

/-- `⨆ T, cslibProb w p input T S` is the probability of halting at some finite step `T` in `S`. -/
theorem iSup_cslibProb_eq_coins {r : ℕ} (w : ℕ) (p : Program .standard r) (input : List ℕ)
    (pos : ℕ) (S : Set (List ℕ)) :
    (⨆ T, cslibProb w p input T S) = WordRAM.coins {ω | ∃ T cfg q,
      drivenRun w p T (.running (.init input), pos) ω = some (cfg, q) ∧
        ∃ l ∈ S, HaltedWith w l cfg} := by
  let H (T : ℕ) := {ω | ∃ cfg q,
    drivenRun w p T (.running (.init input), pos) ω = some (cfg, q) ∧ ∃ l ∈ S, HaltedWith w l cfg}
  have hmono : Monotone H := fun _ _ hT _ ⟨cfg, q, hrun, l, hlS, h⟩ => by
    rcases cfg with _ | ⟨v, d⟩ | _ <;>
      first | exact ⟨_, q, drivenRun_halted_mono hrun hT, l, hlS, h⟩ | cases h
  rw [show {ω | ∃ T cfg q, drivenRun w p T (.running (.init input), pos) ω = some (cfg, q) ∧
      ∃ l ∈ S, HaltedWith w l cfg} = ⋃ T, H T by ext; simp [H], hmono.measure_iUnion]
  exact iSup_congr fun T => cslibProb_eq_coins w p input T pos S

/-- Restricting `cslibProb` to runs reading at most `3 * (T + t)` words loses at most `2⁻¹ ^ t`. -/
theorem cslibProb_le_words_add_pow {r : ℕ} (w : ℕ) (p : Program .standard r) (input : List ℕ)
    (T t pos : ℕ) (S : Set (List ℕ)) :
    cslibProb w p input T S ≤ WordRAM.coins {ω | ∃ cfg m,
        drivenRun w p T (.running (.init input), pos) ω = some (cfg, pos + m * w) ∧
        drivenWords w p T (.running (.init input), pos) ω = some m ∧ m ≤ 3 * (T + t) ∧
        ∃ l ∈ S, HaltedWith w l cfg} + (2⁻¹ : ENNReal) ^ t := by
  set M := 3 * (T + t)
  let A : Set (RandCfg r) := {cfg | ∃ l ∈ S, HaltedWith w l cfg}
  let E (m : ℕ) := drivenEvent w p T (.running (.init input)) pos m A
  have h1 : (1 : ENNReal) ≤ (2⁻¹ : ENNReal) * ((4 : ENNReal) / 3) ^ 3 := by
    have hnn : (1 : NNReal) ≤ 2⁻¹ * (4 / 3) ^ 3 := by
      rw [div_pow, inv_mul_eq_div, div_div, le_div_iff₀ (by norm_num)]
      norm_num
    simpa [ENNReal.coe_div] using ENNReal.coe_le_coe.mpr hnn
  have h43 : (1 : ENNReal) ≤ (4 : ENNReal) / 3 :=
    (ENNReal.le_div_iff_mul_le (.inl (by norm_num)) (.inl (by simp))).mpr (by norm_num)
  calc cslibProb w p input T S
    _ = ∑' m, WordRAM.coins (E m) := by
        simpa [drivenWeight, cslibProb, evalRand, A, E] using
          drivenWeight_one_eq_evalRand (w := w) (p := p) T (.running (.init input)) pos A
    _ ≤ (∑' m, WordRAM.coins (⋃ (_ : m ≤ M), E m)) +
        (2⁻¹ : ENNReal) ^ (T + t) *
          drivenWeight w p ((4 : ENNReal) / 3) T (.running (.init input)) pos Set.univ := by
        rw [drivenWeight, ← ENNReal.tsum_mul_left, ← tsum_add]
        refine tsum_le_tsum fun m => if hm : m ≤ M then by simp [hm] else by
          simp only [hm, Set.iUnion_false, measure_empty, zero_add]
          have hpow : (1 : ENNReal) ≤ (2⁻¹ : ENNReal) ^ (T + t) * ((4 : ENNReal) / 3) ^ m :=
            ((one_le_pow₀ (n := T + t) h1).trans_eq (by rw [mul_pow, ← pow_mul])).trans
              (mul_le_mul_right (pow_le_pow_right₀ h43 (by omega : 3 * (T + t) ≤ m)) _)
          have hsub : E m ⊆ drivenEvent w p T (.running (.init input)) pos m Set.univ :=
            fun _ ⟨c, q, hr, hw, _⟩ => ⟨c, q, hr, hw, trivial⟩
          simpa [mul_assoc] using mul_le_mul' hpow (measure_mono hsub)
    _ ≤ _ := by
        refine add_le_add ?_
          ((mul_le_mul_right (drivenWeight_four_thirds_le (w := w) (p := p) T _ pos) _).trans_eq
            (by rw [pow_add, mul_right_comm, ← mul_pow,
              ENNReal.inv_mul_cancel (by simp) (by simp), one_pow, one_mul]))
        have hdisj : Pairwise fun m₁ m₂ =>
            Disjoint (⋃ (_ : m₁ ≤ M), E m₁) (⋃ (_ : m₂ ≤ M), E m₂) :=
          fun _ _ h => (pairwise_disjoint_drivenEvent w p T _ pos A h).mono
            (Set.iUnion_subset fun _ => le_rfl) (Set.iUnion_subset fun _ => le_rfl)
        rw [← measure_iUnion (f := fun m => ⋃ (_ : m ≤ M), E m) hdisj
          fun m => MeasurableSet.iUnion fun _ => measurableSet_drivenEvent w p T _ pos m A]
        refine measure_mono fun ω hω => by
          rcases Set.mem_iUnion.mp hω with ⟨m, hω⟩
          rcases Set.mem_iUnion.mp hω with ⟨hm, cfg, q, hr, hw, hA⟩
          obtain ⟨m', hm', rfl⟩ := drivenRun_pos_eq_add_words hr
          cases Option.some.inj (hw.symm.trans hm')
          exact ⟨cfg, m, hr, hw, hm, hA⟩

end WordRAMCslib
