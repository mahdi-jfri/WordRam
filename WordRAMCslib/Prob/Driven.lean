module

public import WordRAMCslib.Defs
public import WordRAM.Contract
import WordRAMCslib.Prob.Rejection

/-!
# Driven runs of randomized cslib-frontier word RAMs

Deterministic operational semantics (`drivenStep`, `drivenRun`) and word counts (`drivenStepWords`,
`drivenWords`) for flat `Cslib.WordRAM.Program B r` driven by `ω : ℕ → Bool` via `rejIndex`.
-/

public section

namespace WordRAMCslib

open Cslib.WordRAM

/-- One step of `p` at word size `w`, answering `rand` by rejection sampling on `ω` from `pos`. -/
@[expose] noncomputable def drivenStep {B : Basis} {r : ℕ} (w : ℕ) (p : Program B r) :
    RandCfg r × ℕ → (ℕ → Bool) → Option (RandCfg r × ℕ)
  | (.running s, pos), ω => match p[s.pc]? with
    | some (.rand dst src) =>
      if Fits w (s.data.regs src) then match rejIndex w (s.data.regs src) ω pos with
        | some j =>
          let v := WordRAM.readWord ω (pos + j * w) w % (s.data.regs src + 1)
          some (.running ⟨s.pc + 1, s.data.set dst v⟩, pos + (j + 1) * w)
        | none => none
      else some (.faulted, pos)
    | _ => some (.ofOutcome s.data (step w p s), pos)
  | (cfg, pos), _ => some (cfg, pos)

/-- Clocked `T`-step driven execution of `p` at word size `w` on bit stream `ω`. -/
@[expose] noncomputable def drivenRun {B : Basis} {r : ℕ} (w : ℕ) (p : Program B r) :
    ℕ → RandCfg r × ℕ → (ℕ → Bool) → Option (RandCfg r × ℕ)
  | 0, x, _ => some x
  | T + 1, x, ω => match drivenStep w p x ω with
    | some x' => drivenRun w p T x' ω
    | none => none

/-- Number of `w`-bit words read by one driven step. -/
@[expose] noncomputable def drivenStepWords {B : Basis} {r : ℕ} (w : ℕ) (p : Program B r) :
    RandCfg r × ℕ → (ℕ → Bool) → Option ℕ
  | (.running s, pos), ω => match p[s.pc]? with
    | some (.rand _ src) =>
      if Fits w (s.data.regs src) then (rejIndex w (s.data.regs src) ω pos).map (· + 1) else some 0
    | _ => some 0
  | (_, _), _ => some 0

/-- Total number of `w`-bit words read by a `T`-step driven run. -/
@[expose] noncomputable def drivenWords {B : Basis} {r : ℕ} (w : ℕ) (p : Program B r) :
    ℕ → RandCfg r × ℕ → (ℕ → Bool) → Option ℕ
  | 0, _, _ => some 0
  | T + 1, x, ω => match drivenStep w p x ω, drivenStepWords w p x ω with
    | some x', some m₁ => (drivenWords w p T x' ω).map (m₁ + ·)
    | _, _ => none

variable {B : Basis} {r w : ℕ} {p : Program B r} {s : State r} {pos : ℕ} {ω : ℕ → Bool}

/-- Any non-`rand` instruction executes deterministically without advancing `pos`. -/
theorem drivenStep_eq_ofOutcome_of_ne_rand (h : ∀ dst src, p[s.pc]? ≠ some (.rand dst src)) :
    drivenStep w p (.running s, pos) ω = some (.ofOutcome s.data (step w p s), pos) := by
  rcases hpc : p[s.pc]? with _ | (_ | _ | _ | _ | ⟨dst, src⟩) <;>
    first | exact absurd hpc (h _ _) | simp only [drivenStep, hpc]

/-- Driven step at an `op` instruction that succeeds. -/
theorem drivenStep_op {o : Op B r} {x : Data r}
    (hp : p[s.pc]? = some (.op o)) (h : o.eval w s.data = some x) :
    drivenStep w p (.running s, pos) ω = some (.running ⟨s.pc + 1, x⟩, pos) := by
  rw [drivenStep_eq_ofOutcome_of_ne_rand (by simp [hp]), step_op hp h]
  rfl

/-- Driven step at an `op` instruction that faults. -/
theorem drivenStep_op_fault {o : Op B r}
    (hp : p[s.pc]? = some (.op o)) (h : o.eval w s.data = none) :
    drivenStep w p (.running s, pos) ω = some (.faulted, pos) := by
  rw [drivenStep_eq_ofOutcome_of_ne_rand (by simp [hp]), step_op_fault hp h]
  rfl

/-- Driven step at a `jump` instruction. -/
theorem drivenStep_jump {t : ℕ} (hp : p[s.pc]? = some (.jump t)) :
    drivenStep w p (.running s, pos) ω = some (.running ⟨t, s.data⟩, pos) := by
  rw [drivenStep_eq_ofOutcome_of_ne_rand (by simp [hp]), step_jump hp]
  rfl

/-- Driven step at a `branch` instruction. -/
theorem drivenStep_branch {c : Cond r} {t : ℕ} (hp : p[s.pc]? = some (.branch c t)) :
    drivenStep w p (.running s, pos) ω =
      some (.running ⟨if c.Holds s.data then t else s.pc + 1, s.data⟩, pos) := by
  rw [drivenStep_eq_ofOutcome_of_ne_rand (by simp [hp]), step_branch hp]
  rfl

/-- Driven step at a `halt` instruction. -/
theorem drivenStep_halt {i : Fin r} (hp : p[s.pc]? = some (.halt i)) :
    drivenStep w p (.running s, pos) ω = some (.halted (s.data.regs i) s.data, pos) := by
  rw [drivenStep_eq_ofOutcome_of_ne_rand (by simp [hp]), step_halt hp]
  rfl

/-- Driven step at a `rand` instruction whose bound fits in `w` bits. -/
theorem drivenStep_rand_of_fits {dst src : Fin r}
    (hp : p[s.pc]? = some (.rand dst src)) (hfit : Fits w (s.data.regs src)) :
    drivenStep w p (.running s, pos) ω = match rejIndex w (s.data.regs src) ω pos with
      | some j =>
        some (.running ⟨s.pc + 1, s.data.set dst
          (WordRAM.readWord ω (pos + j * w) w % (s.data.regs src + 1))⟩, pos + (j + 1) * w)
      | none => none := by
  simp only [drivenStep, hp, hfit, ↓reduceIte]

/-- Driven step at a `rand` instruction whose bound overflows `w` bits. -/
theorem drivenStep_rand_of_not_fits {dst src : Fin r}
    (hp : p[s.pc]? = some (.rand dst src)) (hfit : ¬Fits w (s.data.regs src)) :
    drivenStep w p (.running s, pos) ω = some (.faulted, pos) := by
  simp only [drivenStep, hp, hfit, ↓reduceIte]

/-- Every configuration either takes a deterministic 0-word step or executes a fitting `rand`. -/
theorem drivenStep_det_or_rand (cfg : RandCfg r) (pos : ℕ) :
    (∃ cfg₁, (∀ ω, drivenStep w p (cfg, pos) ω = some (cfg₁, pos)) ∧
        (∀ ω, drivenStepWords w p (cfg, pos) ω = some 0) ∧ stepRand w p cfg = pure cfg₁) ∨
      (∃ s dst src,
        cfg = .running s ∧ p[s.pc]? = some (.rand dst src) ∧ Fits w (s.data.regs src)) := by
  rcases cfg with s | ⟨v, d⟩ | _
  · rcases hpc : p[s.pc]? with _ | (_ | _ | _ | _ | ⟨dst, src⟩)
    case some.rand =>
      exact if hfit : Fits w (s.data.regs src) then .inr ⟨s, dst, src, rfl, hpc, hfit⟩
        else .inl ⟨.faulted, fun _ => drivenStep_rand_of_not_fits hpc hfit,
          fun _ => by simp [drivenStepWords, hpc, hfit], stepRand_rand_of_not_fits hpc hfit⟩
    all_goals exact .inl ⟨.ofOutcome s.data (step w p s),
      fun _ => drivenStep_eq_ofOutcome_of_ne_rand (by simp [hpc]),
      fun _ => by simp [drivenStepWords, hpc], stepRand_eq_ofOutcome_of_ne_rand (by simp [hpc])⟩
  · exact .inl ⟨.halted v d, fun _ => rfl, fun _ => rfl, stepRand_halted v d⟩
  · exact .inl ⟨.faulted, fun _ => rfl, fun _ => rfl, stepRand_faulted⟩

/-- Zero-step driven run returns the starting state unchanged. -/
@[simp] theorem drivenRun_zero (x : RandCfg r × ℕ) (ω : ℕ → Bool) :
    drivenRun w p 0 x ω = some x := rfl

/-- Unfolding lemma for one step of `drivenRun`. -/
theorem drivenRun_succ (T : ℕ) (x : RandCfg r × ℕ) (ω : ℕ → Bool) :
    drivenRun w p (T + 1) x ω = match drivenStep w p x ω with
      | some x' => drivenRun w p T x' ω
      | none => none := rfl

/-- A halted configuration stays fixed for any number of steps. -/
@[simp] theorem drivenRun_halted (T v : ℕ) (d : Data r) (pos : ℕ) (ω : ℕ → Bool) :
    drivenRun w p T (.halted v d, pos) ω = some (.halted v d, pos) := by
  induction T with
  | zero => rfl
  | succ _ ih => exact ih

/-- A faulted configuration stays fixed for any number of steps. -/
@[simp] theorem drivenRun_faulted (T pos : ℕ) (ω : ℕ → Bool) :
    drivenRun w p T (.faulted, pos) ω = some (.faulted, pos) := by
  induction T with
  | zero => rfl
  | succ _ ih => exact ih

/-- Driven runs compose additively in the step count. -/
theorem drivenRun_add (T₁ T₂ : ℕ) (x : RandCfg r × ℕ) (ω : ℕ → Bool) :
    drivenRun w p (T₁ + T₂) x ω = (drivenRun w p T₁ x ω).bind (drivenRun w p T₂ · ω) := by
  induction T₁ generalizing x with
  | zero => simp
  | succ T₁ ih =>
    rw [Nat.succ_add, drivenRun_succ, drivenRun_succ]
    cases drivenStep w p x ω with
    | none => rfl
    | some x' => exact ih x'

/-- Once a driven run halts, additional steps leave configuration and position fixed. -/
theorem drivenRun_halted_mono {T T' : ℕ} {x : RandCfg r × ℕ} {ω : ℕ → Bool}
    {v : ℕ} {d : Data r} {q : ℕ}
    (h : drivenRun w p T x ω = some (.halted v d, q)) (hT : T ≤ T') :
    drivenRun w p T' x ω = some (.halted v d, q) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hT
  rw [drivenRun_add, h, Option.bind_some, drivenRun_halted]

/-- One-step characterization of `drivenRun` and `drivenWords` at a fitting `rand` instruction. -/
theorem driven_succ_rand_iff {T : ℕ} {cfg' : RandCfg r} {q m : ℕ} {dst src : Fin r}
    (hp : p[s.pc]? = some (.rand dst src)) (hfit : Fits w (s.data.regs src)) :
    (drivenRun w p (T + 1) (.running s, pos) ω = some (cfg', q) ∧
      drivenWords w p (T + 1) (.running s, pos) ω = some m) ↔
    ∃ j m₂, rejIndex w (s.data.regs src) ω pos = some j ∧ j + 1 + m₂ = m ∧
      let x' := (.running ⟨s.pc + 1, s.data.set dst
        (WordRAM.readWord ω (pos + j * w) w % (s.data.regs src + 1))⟩, pos + (j + 1) * w)
      drivenRun w p T x' ω = some (cfg', q) ∧ drivenWords w p T x' ω = some m₂ := by
  simp only [drivenRun_succ, drivenWords, drivenStep_rand_of_fits hp hfit, drivenStepWords,
    hp, hfit, ↓reduceIte]
  cases rejIndex w (s.data.regs src) ω pos <;> simp [Option.map_eq_some_iff]
  grind

/-- A `T`-step driven run ends at `pos + m * w` where `m` is `drivenWords`. -/
theorem drivenRun_pos_eq_add_words {T : ℕ} {cfg cfg' : RandCfg r} {pos q : ℕ} {ω : ℕ → Bool}
    (h : drivenRun w p T (cfg, pos) ω = some (cfg', q)) :
    ∃ m, drivenWords w p T (cfg, pos) ω = some m ∧ q = pos + m * w := by
  induction T generalizing cfg pos with
  | zero => cases h; exact ⟨0, rfl, by omega⟩
  | succ T ih =>
    rcases drivenStep_det_or_rand (w := w) (p := p) cfg pos with
      ⟨cfg₁, hst, hsw, -⟩ | ⟨s, dst, src, rfl, hpc, hfit⟩
    · simp only [drivenRun_succ, hst] at h
      obtain ⟨m, hm, hq⟩ := ih h
      exact ⟨m, by simp [drivenWords, hst, hsw, hm], hq⟩
    · rw [drivenRun_succ, drivenStep_rand_of_fits hpc hfit] at h
      cases hrej : rejIndex w (s.data.regs src) ω pos with
      | none => simp [hrej] at h
      | some j =>
        simp only [hrej] at h
        obtain ⟨m₂, hm₂, hq⟩ := ih h
        refine ⟨_, ((driven_succ_rand_iff hpc hfit).mpr ⟨j, m₂, hrej, rfl, h, hm₂⟩).2, ?_⟩
        rw [hq]
        ring

/-- Driven execution preserves `RandCfg.Bounded w`. -/
theorem drivenRun_bounded {T : ℕ} {cfg cfg' : RandCfg r} {pos q : ℕ} {ω : ℕ → Bool}
    (hcfg : cfg.Bounded w) (h : drivenRun w p T (cfg, pos) ω = some (cfg', q)) :
    cfg'.Bounded w := by
  refine runRand_bounded (B := B) (p := p) hcfg (?_ : cfg' ∈ (runRand w p T cfg).support)
  clear hcfg
  induction T generalizing cfg pos with
  | zero => cases h; rw [runRand_zero]; rfl
  | succ T ih =>
    rcases drivenStep_det_or_rand (w := w) (p := p) cfg pos with
      ⟨cfg₁, hst, -, hsr⟩ | ⟨s, dst, src, rfl, hpc, hfit⟩
    · simp only [drivenRun_succ, hst] at h
      rw [runRand_succ, hsr, pure_bind]
      exact ih h
    · rw [drivenRun_succ, drivenStep_rand_of_fits hpc hfit] at h
      cases hrej : rejIndex w (s.data.regs src) ω pos with
      | none => simp [hrej] at h
      | some j =>
        simp only [hrej] at h
        rw [runRand_succ, stepRand_rand_of_fits hpc hfit, bind_assoc]
        exact Cslib.OracleComp.mem_supportWith_bind_iff.mpr
          ⟨⟨_, Nat.mod_lt _ (Nat.succ_pos _)⟩, Cslib.ProbComp.mem_support_unifFin _ _, ih h⟩

/-- A driven run reading `m` words from `pos` depends only on the bits in `[pos, pos + m * w)`. -/
theorem driven_congr_Ico {T : ℕ} {cfg cfg' : RandCfg r} {pos q m : ℕ} {ω ω' : ℕ → Bool}
    (hrun : drivenRun w p T (cfg, pos) ω = some (cfg', q) ∧
      drivenWords w p T (cfg, pos) ω = some m)
    (h : Set.EqOn ω ω' (Set.Ico pos (pos + m * w))) :
    drivenRun w p T (cfg, pos) ω' = some (cfg', q) ∧
      drivenWords w p T (cfg, pos) ω' = some m := by
  induction T generalizing cfg pos m with
  | zero => exact hrun
  | succ T ih =>
    rcases drivenStep_det_or_rand (w := w) (p := p) cfg pos with
      ⟨cfg₁, hst, hsw, -⟩ | ⟨s, dst, src, rfl, hpc, hfit⟩
    · simp only [drivenRun_succ, drivenWords, hst, hsw, zero_add,
        Option.map_eq_some_iff] at hrun ⊢
      obtain ⟨hr, m₂, hwt, rfl⟩ := hrun
      obtain ⟨hr', hw'⟩ := ih ⟨hr, hwt⟩ h
      exact ⟨hr', m₂, hw', rfl⟩
    · rw [driven_succ_rand_iff hpc hfit] at hrun ⊢
      obtain ⟨j, m₂, hrej, rfl, hr, hw⟩ := hrun
      have hsub₁ : Set.Ico pos (pos + (j + 1) * w) ⊆ Set.Ico pos (pos + (j + 1 + m₂) * w) :=
        Set.Ico_subset_Ico_right (Nat.add_le_add_left (Nat.mul_le_mul_right w (by omega)) pos)
      have ⟨hrej', hmod⟩ :=
        ((dependsOn_rejIndex_and_mod w (s.data.regs src) pos j _ (x := ω) (y := ω'))
          (h.mono hsub₁)).mp ⟨hrej, rfl⟩
      have hsub₂ : Set.Ico (pos + (j + 1) * w) (pos + (j + 1) * w + m₂ * w) ⊆
          Set.Ico pos (pos + (j + 1 + m₂) * w) :=
        Set.Ico_subset_Ico (by omega) (by rw [add_assoc, ← add_mul])
      obtain ⟨hr', hw'⟩ := ih ⟨hr, hw⟩ (h.mono hsub₂)
      exact ⟨j, m₂, hrej', rfl, hmod.symm ▸ hr', hmod.symm ▸ hw'⟩

end WordRAMCslib
