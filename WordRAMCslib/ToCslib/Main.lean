module

public import WordRAMCslib.Defs
public import WordRAMCslib.ToCslib.Sim
public import WordRAM.Derec.Main
import WordRAMCslib.ToCslib.Back
import WordRAMCslib.Prob.DrivenExecRuns
import WordRAM.Coins
import WordRAM.ProbRuns
import WordRAM.Entry

/-!
# Simulation theorems from `WordRAM` to `Cslib.WordRAM`

Proves the four `WordRAM`-to-`Cslib.WordRAM` theorems of `WordRAMCslib/Statements.lean`:
deterministic programs without recursion (`det_toCslib_proof`) and with bounded stack depth
(`det_toCslib_depth_proof` via `WordRAM.derec_runsToD`), and randomized programs without recursion
(`rand_toCslib_proof`) and with bounded stack depth (`rand_toCslib_depth_proof` via
`WordRAM.derec_probD`).
-/

@[expose] public section

namespace WordRAMCslib.ToCslib

open WordRAM MeasureTheory

/-! ## Random-bit independence, measure preservation, and cost arithmetic -/

private theorem execD_congr_omega {w : ℕ} {P : Program} (hdet : P.IsDeterministic)
    {ω ω' : ℕ → Bool} {d fuel : ℕ} {s : Stmt} (hs : s.NoRand) {st : WordRAM.State} :
    execD w P ω d fuel s st = execD w P ω' d fuel s st := by
  induction fuel generalizing d s st with
  | zero => rfl
  | succ fuel ih =>
    cases s with
    | nop | assign _ _ | store _ _ | ret _ => rfl
    | rand _ => exact hs.elim
    | seq s t =>
      simp only [execD, ih hs.1]
      split <;> [rfl; rfl; rw [ih hs.2]]
    | cond e s t =>
      simp only [execD]
      cases e.eval w st with
      | none => rfl
      | some _ => dsimp; split_ifs <;> simp [ih hs.1, ih hs.2]
    | loop e b =>
      simp only [execD]
      cases e.eval w st with
      | none => rfl
      | some _ =>
        dsimp
        split_ifs
        · rfl
        · rw [ih (s := b) hs]
          split <;> [rfl; rfl; rw [ih (s := .loop e b) hs]]
    | call _ g args =>
      cases d with
      | zero => rfl
      | succ d =>
        simp only [execD]
        cases evalArgs w st args with
        | none => rfl
        | some _ =>
          cases h : P.procs[g]? with
          | none => rfl
          | some body =>
            dsimp only
            rw [ih (hdet body (List.mem_of_getElem? h))]

private theorem runsToD_congr_omega {w : ℕ} {P : Program} (hdet : P.IsDeterministic)
    {D : ℕ} {input : List ℕ} {ω ω' : ℕ → Bool} {out : List ℕ} {cost : ℕ}
    (h : RunsToD w P D input ω out cost) : RunsToD w P D input ω' out cost :=
  let ⟨f, hf⟩ := h
  ⟨f, by
    unfold runD at hf ⊢
    rwa [execD_congr_omega hdet (ω' := ω') (s := .call 0 0 [.const input.length]) trivial] at hf⟩

private theorem coins_preimage_subBits_runsTo (w : ℕ) (P : Program) (input : List ℕ)
    (E : List ℕ → ℕ → Prop) :
    WordRAM.coins
        (WordRAM.subBits (w + 1) w 0 ⁻¹'
          {ω | ∃ out cost, RunsTo w P input ω out cost ∧ E out cost}) =
      WordRAM.coins {ω | ∃ out cost, RunsTo w P input ω out cost ∧ E out cost} := by
  set A : Set (ℕ → Bool) := {ω | ∃ out cost, RunsTo w P input ω out cost ∧ E out cost}
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · by_cases hne : ∃ ω, ω ∈ A
    · obtain ⟨_, out, cost, hrun₀, hE⟩ := hne
      obtain ⟨o, st, hrun, hout⟩ := runsTo_iff_exists_runs.mp hrun₀
      obtain ⟨_, _⟩ := hrun.exists_pos_eq
      rw [Set.eq_univ_of_forall (s := A) fun _ =>
          ⟨out, cost,
            runsTo_iff_exists_runs.mpr ⟨o, st, hrun.congr_bits fun _ h1 h2 => by omega, hout⟩,
            hE⟩,
        Set.preimage_univ]
    · rw [Set.eq_empty_of_forall_notMem (s := A) fun ω h => hne ⟨ω, h⟩, Set.preimage_empty]
  · rw [← Measure.map_apply (WordRAM.measurable_subBits (w + 1) w 0)
        (WordRAM.measurableSet_runsTo w P input E),
      WordRAM.coins_map_subBits 0 hw (Nat.le_succ w)]

private theorem step_mul_le (K A B C t s c : ℕ) (hc : c ≤ A * t + B * s + C) :
    K * (c + 1) ≤ K * (A + B + C + 1) * (t + s + 1) := by
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (by nlinarith)

private theorem words_succ {w : ℕ} {input : List ℕ} (h : ∀ v ∈ input, v < 2 ^ w) :
    ∀ v ∈ input, v < 2 ^ (w + 1) :=
  fun v hv => lt_trans (h v hv) (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self w))

/-! ## Deterministic simulation theorems -/

private theorem compileProgram_correct {P : Program} (hrec : P.IsNonRecursive)
    {w : ℕ} {input : List ℕ} (hwords : ∀ v ∈ input, v < 2 ^ w) {out : List ℕ} {cost : ℕ}
    (hrun : RunsTo w P input (fun _ => false) out cost) :
    ∃ n, Cslib.WordRAM.ExecutesList (w + 1) (compileProgram .det P) (.init input) out n ∧
      n ≤ stepFactor P * (cost + 1) := by
  obtain ⟨y, _, n, hdrv, hn, hout, hfit⟩ :=
    compileProgramCode_correct (mode := .det) (ω' := fun _ => false) hrec hwords hrun
  exact ⟨n + 1,
    hout ▸ (drivenExec_to_exec (compileProgramCode_isRandFree P) hdrv).executesList
      (regZero P) (hout ▸ hfit),
    hn⟩

/-- **Deterministic, from our model to theirs, without recursion.** -/
theorem det_toCslib_proof (P : WordRAM.Program) (hdet : P.IsDeterministic)
    (hrec : P.IsNonRecursive) :
    ∃ (r : ℕ) (Q : Cslib.WordRAM.Program .standard r) (K : ℕ),
      Q.IsRandFree ∧ ¬Q.ReadsWidth ∧
      ∀ (w : ℕ) (input : List ℕ), (∀ v ∈ input, v < 2 ^ w) →
        ∀ (ω : ℕ → Bool) (out : List ℕ) (cost : ℕ), WordRAM.RunsTo w P input ω out cost →
          ∃ n, Cslib.WordRAM.ExecutesList (w + 1) Q (.init input) out n ∧
            n ≤ K * (cost + 1) :=
  ⟨numRegs P, compileProgram .det P, stepFactor P,
   compileProgram_isRandFree P, compileProgram_not_readsWidth P,
   fun _ _ hwords _ _ _ hrun =>
     compileProgram_correct hrec hwords (runsToD_congr_omega hdet (hrec.runsToD hrun)).runsTo⟩

/-- **Deterministic, from our model to theirs, with recursion.** -/
theorem det_toCslib_depth_proof (P : WordRAM.Program) (hdet : P.IsDeterministic) :
    ∃ (r : ℕ) (Q : Cslib.WordRAM.Program .standard r) (K F W : ℕ),
      Q.IsRandFree ∧ ¬Q.ReadsWidth ∧
      ∀ w, W ≤ w → ∀ (input : List ℕ), (∀ v ∈ input, v < 2 ^ w) → ∀ D, F * D ≤ 2 ^ w →
        ∀ (ω : ℕ → Bool) (out : List ℕ) (cost : ℕ), WordRAM.RunsToD w P D input ω out cost →
          ∃ n, Cslib.WordRAM.ExecutesList (w + 2) Q (.init input) out n ∧
            n ≤ K * (cost + input.length + out.length + 1) := by
  obtain ⟨H, hH, A, B, C, F, W, hsim⟩ := WordRAM.derec_runsToD P
  refine ⟨numRegs H, compileProgram .det H, stepFactor H * (A + B + C + 1), F, W,
    compileProgram_isRandFree H, compileProgram_not_readsWidth H,
    fun w hw input hwords D hD _ out cost hrunD => ?_⟩
  obtain ⟨costH, hrunH, hcostH⟩ :=
    hsim w hw input hwords D hD (fun _ => false) out cost (runsToD_congr_omega hdet hrunD)
  obtain ⟨n, hexec, hn⟩ := compileProgram_correct hH (words_succ hwords) hrunH
  exact ⟨n, hexec, le_trans hn (by
    simpa [Nat.add_assoc] using
      step_mul_le (stepFactor H) A B C cost (input.length + out.length) costH hcostH)⟩

/-! ## Randomized simulation theorems -/

private theorem rand_toCslib_time {P : Program} (hrec : P.IsNonRecursive) (w : ℕ)
    (input : List ℕ) (hwords : ∀ v ∈ input, v < 2 ^ w) (S : Set (List ℕ)) (T : ℕ) :
    wramProb w P input (fun out cost => out ∈ S ∧ cost ≤ T) ≤
      cslibProb (w + 1) (compileProgram .rand P) input (stepFactor P * (T + 1)) S := by
  rw [wramProb, compileProgram, cslibProb_program_eq_coins (w + 1) (compileProgramCode .rand P)
      (regZero P) input (stepFactor P * (T + 1)) 0 S, ← coins_preimage_subBits_runsTo]
  refine measure_mono fun ω' ⟨out, cost, hrun, houtS, hcost⟩ => ?_
  obtain ⟨y, m', n, hdrv, hn, hout, hfit⟩ :=
    compileProgramCode_correct (mode := .rand) hrec hwords hrun
  exact ⟨y, m' * (w + 1), n, le_trans hn (Nat.mul_le_mul_left _ (by omega)),
    hdrv, out, houtS, hout, hfit⟩

/-- **Randomized, from our model to theirs, without recursion.** -/
theorem rand_toCslib_proof (P : WordRAM.Program) (hrec : P.IsNonRecursive) :
    ∃ (r : ℕ) (Q : Cslib.WordRAM.Program .standard r) (K : ℕ),
      ∀ (w : ℕ) (input : List ℕ), (∀ v ∈ input, v < 2 ^ w) →
        (∀ S : Set (List ℕ),
          ⨆ T, cslibProb (w + 1) Q input T S = wramProb w P input fun out _ => out ∈ S) ∧
        (∀ (S : Set (List ℕ)) (T : ℕ),
          wramProb w P input (fun out cost => out ∈ S ∧ cost ≤ T) ≤
            cslibProb (w + 1) Q input (K * (T + 1)) S) := by
  refine ⟨numRegs P, compileProgram .rand P, stepFactor P,
    fun w input hwords => ⟨fun S => ?_, rand_toCslib_time hrec w input hwords⟩⟩
  rw [wramProb, compileProgram,
    iSup_cslibProb_program_eq_coins (w + 1) (compileProgramCode .rand P) (regZero P) input 0 S,
    ← coins_preimage_subBits_runsTo]
  congr 1
  ext ω'
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  refine ⟨fun ⟨_, _, _, hdrv, l, hlS, hout, _⟩ => ?_, fun ⟨out, _, hrun, houtS⟩ => ?_⟩
  · obtain ⟨cost, hrun⟩ := compileProgramCode_rand_back hrec hwords hdrv hout
    exact ⟨l, cost, hrun, hlS⟩
  · obtain ⟨y, m', n, hdrv, _, hout, hfit⟩ :=
      compileProgramCode_correct (mode := .rand) hrec hwords hrun
    exact ⟨y, m' * (w + 1), n, hdrv, out, houtS, hout, hfit⟩

/-- **Randomized, from our model to theirs, with recursion.** -/
theorem rand_toCslib_depth_proof (P : WordRAM.Program) :
    ∃ (r : ℕ) (Q : Cslib.WordRAM.Program .standard r) (K F W : ℕ),
      ∀ w, W ≤ w → ∀ (input : List ℕ), (∀ v ∈ input, v < 2 ^ w) → ∀ D, F * D ≤ 2 ^ w →
        ∀ (S : Set (List ℕ)) (T L : ℕ),
          WordRAM.coins {ω | ∃ out cost, WordRAM.RunsToD w P D input ω out cost ∧
              out ∈ S ∧ out.length ≤ L ∧ cost ≤ T} ≤
            cslibProb (w + 2) Q input (K * (T + input.length + L + 1)) S := by
  obtain ⟨H, hH, A, B, C, F, W, hprob⟩ := WordRAM.derec_probD P
  refine ⟨numRegs H, compileProgram .rand H, stepFactor H * (A + B + C + 1), F, W,
    fun w hw input hwords D hD S T L => ?_⟩
  set T' : ℕ := A * T + B * (input.length + L) + C
  calc WordRAM.coins {ω | ∃ out cost, WordRAM.RunsToD w P D input ω out cost ∧
          out ∈ S ∧ out.length ≤ L ∧ cost ≤ T}
      ≤ WordRAM.coins {ω | ∃ y k cost, RunsTo (w + 1) H input ω y cost ∧
          (y ∈ S ∧ y.length ≤ L ∧ k ≤ T) ∧ cost ≤ A * k + B * (input.length + y.length) + C} :=
        hprob w hw input hwords D hD _
    _ ≤ wramProb (w + 1) H input (fun y cost => y ∈ S ∧ cost ≤ T') :=
        measure_mono fun ω ⟨y, k, cost, hrunH, ⟨hyS, hylen, hkT⟩, hcostH⟩ =>
          ⟨y, cost, hrunH, hyS, le_trans hcostH (by
            have := Nat.mul_le_mul_left A hkT
            have := Nat.mul_le_mul_left B (show input.length + y.length ≤ input.length + L by omega)
            omega)⟩
    _ ≤ cslibProb (w + 2) (compileProgram .rand H) input (stepFactor H * (T' + 1)) S :=
        rand_toCslib_time hH (w + 1) input (words_succ hwords) S T'
    _ ≤ cslibProb (w + 2) (compileProgram .rand H) input
          (stepFactor H * (A + B + C + 1) * (T + input.length + L + 1)) S := by
        rw [compileProgram, cslibProb_program_eq_coins (pos := 0),
          cslibProb_program_eq_coins (pos := 0)]
        exact measure_mono fun ω ⟨y, q', n, hn, hdrv, hl⟩ =>
          ⟨y, q', n, le_trans hn (by
            simpa [Nat.add_assoc] using
              step_mul_le (stepFactor H) A B C T (input.length + L) T' le_rfl),
           hdrv, hl⟩

end WordRAMCslib.ToCslib
