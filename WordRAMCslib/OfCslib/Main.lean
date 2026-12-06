module

public import WordRAMCslib.Defs
public import WordRAM.Space
public import CslibFrontier.Computability.WordRAM.ListOutput
import WordRAM.ProbRuns
import WordRAMCslib.OfCslib.Width
import WordRAMCslib.OfCslib.Sim
import WordRAMCslib.OurLib.WordMask
import WordRAMCslib.OurLib.RejSample
import WordRAMCslib.Prob.Law

/-!
# Simulating `Cslib.WordRAM` in `WordRAM`

Lifts the single-step correspondence `dispatch_step_spec` of `WordRAMCslib.OfCslib.Sim` to
multi-step forward and backward loop simulations (`runs_simLoop_fwd` and `exec_simLoop_bwd`),
yielding the three main simulation theorems from `Cslib.WordRAM` to `WordRAM`:
`det_ofCslib`, `det_ofCslib_width`, and `rand_ofCslib`.
-/

public section

namespace WordRAMCslib.OfCslib

open MeasureTheory WordRAM
open Cslib.WordRAM (Fits)

/-! ## Forward and backward loop simulation -/

/-- Forward simulation of `simLoop`: a halting `T`-step `drivenRun` reading `m` words produces a
returning run of `simLoop` with the same output list and bit position. -/
private theorem runs_simLoop_fwd {r w : ℕ} {p : Program} {useRand : Bool}
    {Q : Cslib.WordRAM.Program .standard r} {T : ℕ} {s : Cslib.WordRAM.State r}
    {v : ℕ} {d : Cslib.WordRAM.Data r} {l : List ℕ} {st : State} {q m : ℕ} {ω : ℕ → Bool}
    (hrun : drivenRun w Q T (.running s, st.pos) ω = some (.halted v d, q))
    (hq : q = st.pos + m * w) (hhalt : HaltedWith w l (.halted v d))
    (hinv : SimInv s st) (hb : s.data.Bounded w)
    (hwidth : ¬Q.ReadsWidth ∨ st.regs rWidth = w) (hw : minWidth Q ≤ w)
    (hRand : m = 0 ∨
      (useRand = true ∧ p.procs[3]? = some OurLib.rejSample ∧ st.regs rMask = 2 ^ w - 1)) :
    ∃ st' c, Runs w p ω (simLoop useRand Q) st (.returned l.length) st' c ∧
      st'.pos = q ∧ ListAt st'.mem 0 l ∧
      c ≤ (4 * Q.length + 27) * T + 31 * m + 15 * l.length := by
  have hlen_lt := (minWidth_spec hw).1
  have h1 : 1 < 2 ^ w := by omega
  have hw1 : 1 ≤ w := by unfold minWidth at hw; omega
  induction T generalizing s st m with
  | zero =>
    simp only [drivenRun_zero, Option.some.injEq, Prod.mk.injEq] at hrun
    cases hrun.1
  | succ T ih =>
    rw [drivenRun_succ] at hrun
    have hspec := dispatch_step_spec (p := p) (useRand := useRand) (ω := ω) hinv hb hwidth hw
      (fun dst src hget => hRand.resolve_left fun hm0 => by
        cases hrej : rejIndex w (s.data.regs src) ω st.pos with
        | none => simp [drivenStep_rand_of_fits hget (hb.1 src), hrej] at hrun
        | some j =>
          simp only [drivenStep_rand_of_fits hget (hb.1 src), hrej] at hrun
          obtain ⟨m₂, -, hq₂⟩ := drivenRun_pos_eq_add_words hrun
          nlinarith)
    rcases hstep : drivenStep w Q (.running s, st.pos) ω with _ | ⟨s₁ | ⟨v₁, d₁⟩ | _, pos₁⟩ <;>
      simp only [hstep] at hrun hspec
    · cases hrun
    · have hb₁ : s₁.data.Bounded w := drivenRun_bounded (cfg := .running s) hb
        (by simp [drivenRun_succ, hstep] :
          drivenRun w Q 1 (.running s, st.pos) ω = some (.running s₁, pos₁))
      obtain ⟨st₁, c₁, m₁, hbody, hinv₁, hwm₁, hpos₁, hpos_eq, hc₁⟩ := hspec
      obtain ⟨m₂, -, hq₂⟩ := drivenRun_pos_eq_add_words hrun
      have hm_eq : m = m₁ + m₂ := Nat.eq_of_mul_eq_mul_right hw1 (by rw [add_mul]; omega)
      obtain ⟨st', c₂, hloop, hpos', hlist, hc₂⟩ :=
        ih (hpos₁ ▸ hrun) (hpos₁ ▸ hq₂) hinv₁ hb₁ (by rwa [hwm₁.1])
          (hRand.imp (fun h0 => by omega) (fun ⟨a, b, c⟩ => ⟨a, b, hwm₁.2.trans c⟩))
      exact ⟨st', 1 + c₁ + c₂ + 1,
        runs_loop_iff.mpr
          (Or.inr (Or.inr ⟨1, st₁, c₁, c₂, by simp [Expr.eval, h1], one_ne_zero,
            hbody, hloop, rfl⟩)),
        hpos', hlist, by nlinarith⟩
    · simp only [drivenRun_halted, Option.some.injEq, Prod.mk.injEq,
        Cslib.WordRAM.RandCfg.halted.injEq] at hrun
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hrun
      obtain ⟨i, hget, rfl, rfl, rfl⟩ := hspec
      have hpc_lt := (List.getElem?_eq_some_iff.mp hget).1
      obtain ⟨st', c_ext, hext, hpos', hlist, hc_ext⟩ :=
        runs_extractOut (p := p) (ω := ω) hinv hhalt.1 hhalt.2 h1
      exact ⟨st', 1 + (c_ext + 4 * (s.pc - 0 + 1)) + 1,
        runs_loop_iff.mpr (Or.inr (Or.inl ⟨1, l.length, _,
          by simp [Expr.eval, h1], one_ne_zero,
          (runs_dispatch_iff (useRand := useRand) (ins := Q)
            (by omega) h1 hinv.pc (Nat.zero_le _)).mpr
            (by simpa [hget, compileInstr] using hext),
          rfl, rfl⟩)),
        hpos', hlist, by simp only [Nat.sub_zero]; nlinarith⟩
    · simp only [drivenRun_faulted, Option.some.injEq, Prod.mk.injEq] at hrun
      cases hrun.1

/-- The randomized simulating `WordRAM.Program` for `Q`. -/
private def randProg {r : ℕ} (c : ℕ) (isLin : Bool)
    (Q : Cslib.WordRAM.Program .standard r) : Program :=
  ⟨[.seq (.seq (setWidthStmt c isLin) (.call rMask 2 [.reg rWidth])) (simLoop true Q),
    computeBitLen, OurLib.wordMask, OurLib.rejSample]⟩

/-- Backward simulation of `simLoop true Q`: any terminating `exec` corresponds to a halting
`drivenRun` whose output fits in `w` bits and matches memory `0, …`. -/
private theorem exec_simLoop_bwd {r w c : ℕ} {isLin : Bool}
    {Q : Cslib.WordRAM.Program .standard r} {ω : ℕ → Bool}
    (hw : minWidth Q ≤ w) {f : ℕ} {s : Cslib.WordRAM.State r} {st : State}
    {o : Outcome} {st' : State} {c_loop : ℕ}
    (hinv : SimInv s st) (hb : s.data.Bounded w) (hwr : st.regs rWidth = w)
    (hmk : st.regs rMask = 2 ^ w - 1)
    (hexec : exec w (randProg c isLin Q) ω f (simLoop true Q) st = some (o, st', c_loop)) :
    ∃ T v d q, drivenRun w Q T (.running s, st.pos) ω = some (.halted v d, q) ∧
      let l := Cslib.WordRAM.outputList d.mem v
      o = .returned l.length ∧ Fits w (v + l.length) ∧ ListAt st'.mem 0 l := by
  let P := randProg c isLin Q
  have hlen_lt := (minWidth_spec hw).1
  have h1 : 1 < 2 ^ w := by omega
  induction f generalizing s st o st' c_loop with
  | zero => simp [exec] at hexec
  | succ f ih =>
    simp only [simLoop, exec, Expr.eval, h1, ↓reduceIte, one_ne_zero] at hexec
    rcases hbody : exec w P ω f (dispatch true 0 Q) st with _ | ⟨o₁, st₁, c₁⟩
    · simp [P, hbody] at hexec
    · have hbody_runs : Runs w P ω (dispatch true 0 Q) st o₁ st₁ c₁ := ⟨f, hbody⟩
      have hspec := dispatch_step_spec (p := P) (useRand := true) (ω := ω) hinv hb
        (Or.inr hwr) hw (fun _ _ _ => ⟨rfl, by rfl, hmk⟩)
      rcases hstep : drivenStep w Q (.running s, st.pos) ω with _ | ⟨s₁ | ⟨v, d⟩ | _, pos₁⟩ <;>
        simp only [hstep] at hspec
      · exact absurd hbody_runs (hspec (by rfl) _ _ _)
      · have hb₁ : s₁.data.Bounded w := drivenRun_bounded (cfg := .running s) hb
          (by simp [drivenRun_succ, hstep] :
            drivenRun w Q 1 (.running s, st.pos) ω = some (.running s₁, pos₁))
        obtain ⟨st₁', _, _, hfwd_run, hinv₁, hwm₁, hpos₁, -, -⟩ := hspec
        obtain ⟨rfl, rfl, -⟩ := hbody_runs.det hfwd_run
        simp only [P, hbody] at hexec
        rcases hl : exec w P ω f (simLoop true Q) st₁ with _ | ⟨o₂, st₂, c₂⟩
        · simp [simLoop] at hl
          simp [P, hl] at hexec
        · simp only [simLoop] at hl
          simp only [P, hl, Option.some.injEq, Prod.mk.injEq] at hexec
          obtain ⟨rfl, rfl, -⟩ := hexec
          obtain ⟨T, v, d, q, hdr, ho, hfit_out, hlist⟩ :=
            ih hinv₁ hb₁ (hwm₁.1.trans hwr) (hwm₁.2.trans hmk) hl
          exact ⟨T + 1, v, d, q, by rw [drivenRun_succ, hstep, ← hpos₁]; exact hdr,
            ho, hfit_out, hlist⟩
      · obtain ⟨i, hget, rfl, rfl, -⟩ := hspec
        obtain ⟨_, -, hext⟩ := by
          simpa [hget] using
            (runs_dispatch_iff (ins := Q) (by omega) h1 hinv.pc (Nat.zero_le _)).mp hbody_runs
        obtain ⟨rfl, hfit_out, hlist⟩ := extractOut_inv hinv (hb.1 i) h1 hext
        simp only [P, hbody, Option.some.injEq, Prod.mk.injEq] at hexec
        obtain ⟨rfl, rfl, -⟩ := hexec
        exact ⟨1, s.data.regs i, s.data, st.pos,
          by simp [drivenRun_succ, drivenStep_halt hget], rfl, hfit_out, hlist⟩
      · exact absurd hbody_runs (hspec (by rfl) _ _ _)

/-! ## Main simulation theorems -/

/-- Lift a deterministic `Cslib.WordRAM.ExecutesList` run to a zero-bit `drivenRun`. -/
private theorem drivenRun_of_executesList {r w : ℕ} {Q : Cslib.WordRAM.Program .standard r}
    {input out : List ℕ} {n : ℕ}
    (hexec : Cslib.WordRAM.ExecutesList w Q (.init input) out n) :
    ∃ v d, drivenRun w Q n (.running (.init input), 0) (fun _ => false) = some (.halted v d, 0) ∧
      HaltedWith w out (.halted v d) := by
  obtain ⟨t, _, v, hruns, hhalt, hout, hfit, rfl⟩ := hexec
  refine ⟨v, t.data, ?_, hout, hfit⟩
  generalize Cslib.WordRAM.State.init input = s at hruns
  induction hruns using Relation.RelatesInSteps.head_induction_on with
  | hrefl =>
    simp [drivenRun_succ,
      drivenStep_eq_ofOutcome_of_ne_rand (w := w) (p := Q) (s := t) (pos := 0)
        (ω := fun _ => false) (fun _ _ h => by simp [Cslib.WordRAM.step, h] at hhalt),
      hhalt, Cslib.WordRAM.RandCfg.ofOutcome]
  | @hhead s₀ s₁ k hnext _ ih =>
    simpa [drivenRun_succ,
      drivenStep_eq_ofOutcome_of_ne_rand (w := w) (p := Q) (s := s₀) (pos := 0)
        (ω := fun _ => false)
        (fun _ _ h => by simp [Cslib.WordRAM.Next, Cslib.WordRAM.step, h] at hnext),
      show Cslib.WordRAM.step w Q s₀ = .next s₁ from hnext,
      Cslib.WordRAM.RandCfg.ofOutcome] using ih

/-- **Deterministic simulation, from `Cslib.WordRAM` to `WordRAM`, without reading the word
size.** -/
theorem det_ofCslib {r : ℕ} (Q : Cslib.WordRAM.Program .standard r) (hwidth : ¬Q.ReadsWidth) :
    ∃ (P : Program) (K W : ℕ), P.IsDeterministic ∧ P.IsNonRecursive ∧
      ∀ w, W ≤ w → ∀ (input : List ℕ), Cslib.WordRAM.InputFits w input →
        ∀ (out : List ℕ) (n : ℕ), Cslib.WordRAM.ExecutesList w Q (.init input) out n →
          ∃ cost, (∀ ω, RunsTo w P input ω out cost) ∧ cost ≤ K * (n + out.length + 1) := by
  let P : Program := ⟨[simLoop false Q]⟩
  refine ⟨P, 4 * Q.length + 29, minWidth Q,
    fun s hs => by rw [List.mem_singleton] at hs; subst hs; exact simLoop_noRand Q,
    isNonRecursive_of_helpers (simLoop_calls Q) (by simp),
    fun w hw input hfits out n hexec => ?_⟩
  obtain ⟨v, d, hdr, hhalt⟩ := drivenRun_of_executesList hexec
  obtain ⟨st', c, hrun, hpos', hlist, hc⟩ :=
    runs_simLoop_fwd (p := P) (useRand := false) hdr (m := 0) (by simp [startState]) hhalt
      (simInv_startState input) (Cslib.WordRAM.Data.Bounded.init hfits)
      (Or.inl hwidth) hw (Or.inl rfl)
  exact ⟨c + 2,
    fun ω => runsTo_of_entry (by rfl) hfits.1
      (hrun.congr_bits fun _ h1 h2 => by omega) rfl hlist,
    by nlinarith⟩

/-- **Deterministic simulation, from `Cslib.WordRAM` to `WordRAM`, for programs that may read
`w`.** -/
theorem det_ofCslib_width {r : ℕ} (Q : Cslib.WordRAM.Program .standard r) (c : ℕ)
    (ws : List ℕ → ℕ) (hws : ws = WordRAM.wordSize c ∨ ws = WordRAM.linearWordSize c) :
    ∃ (P : Program) (K W : ℕ), P.IsDeterministic ∧ P.IsNonRecursive ∧
      ∀ (input : List ℕ), W ≤ ws input → Cslib.WordRAM.InputFits (ws input) input →
        ∀ (out : List ℕ) (n : ℕ), Cslib.WordRAM.ExecutesList (ws input) Q (.init input) out n →
          ∃ cost, (∀ ω, RunsTo (ws input) P input ω out cost) ∧
            cost ≤ K * (n + input.length + out.length + Nat.log 2 (ws input) + 1) := by
  obtain ⟨isLin, hws'⟩ :
      ∃ isLin : Bool, ws = if isLin then WordRAM.linearWordSize c else WordRAM.wordSize c :=
    hws.elim (⟨false, ·⟩) (⟨true, ·⟩)
  let P : Program := ⟨[.seq (setWidthStmt c isLin) (simLoop false Q), computeBitLen]⟩
  refine ⟨P, 4 * Q.length + 128, minWidth Q,
    fun s hs => by
      rcases (by simpa [P] using hs : s = _ ∨ s = _) with rfl | rfl
      · exact ⟨⟨trivial, trivial⟩, simLoop_noRand Q⟩
      · exact computeBitLen_noRand,
    isNonRecursive_of_helpers
      (fun j hc => by
        rcases hc with (rfl | h1) | h2
        · omega
        · exact h1.elim
        · exact simLoop_calls Q j h2)
      (by simp [computeBitLen_not_calls]),
    fun input hw hfits out n hexec => ?_⟩
  have hw1 : 1 ≤ ws input := by unfold minWidth at hw; omega
  obtain ⟨c_w, hpro, hc_w⟩ :=
    runs_setWidth hws' (p := P) (ω := fun _ => false) (by rfl) hw1 hfits
  obtain ⟨v, d, hdr, hhalt⟩ := drivenRun_of_executesList hexec
  have hinv₁ :=
    (simInv_startState (r := r) input).setAux (k := rWidth)
      (by decide) (by decide) rWidth_lt (ws input)
  obtain ⟨st', c_s, hsim, hpos', hlist, hc_s⟩ :=
    runs_simLoop_fwd (p := P) (useRand := false) hdr (m := 0) (by simp [startState]) hhalt hinv₁
      (Cslib.WordRAM.Data.Bounded.init hfits) (Or.inr (by simp)) hw (Or.inl rfl)
  exact ⟨(c_w + c_s + 1) + 2,
    fun ω => runsTo_of_entry (by rfl) hfits.1
      ((runs_seq' hpro hsim).congr_bits fun _ h1 h2 => by omega) rfl hlist,
    by nlinarith⟩

/-- **Randomized simulation, from `Cslib.WordRAM` to `WordRAM`.** -/
theorem rand_ofCslib {r : ℕ} (Q : Cslib.WordRAM.Program .standard r) (c : ℕ)
    (ws : List ℕ → ℕ) (hws : ws = WordRAM.wordSize c ∨ ws = WordRAM.linearWordSize c) :
    ∃ (P : Program) (K W : ℕ), P.IsNonRecursive ∧
      ∀ (input : List ℕ), W ≤ ws input → Cslib.WordRAM.InputFits (ws input) input →
        (∀ S : Set (List ℕ),
          wramProb (ws input) P input (fun out _ => out ∈ S) =
            ⨆ T, cslibProb (ws input) Q input T S) ∧
        (∀ (S : Set (List ℕ)) (T t : ℕ),
          cslibProb (ws input) Q input T S ≤
            wramProb (ws input) P input
                (fun out cost => out ∈ S ∧
                  cost ≤ K * (T + t + input.length + out.length + Nat.log 2 (ws input) + 1)) +
              2⁻¹ ^ t) := by
  obtain ⟨isLin, hws'⟩ :
      ∃ isLin : Bool, ws = if isLin then WordRAM.linearWordSize c else WordRAM.wordSize c :=
    hws.elim (⟨false, ·⟩) (⟨true, ·⟩)
  refine ⟨randProg c isLin Q, 4 * Q.length + 148, minWidth Q,
    isNonRecursive_of_helpers
      (fun j hc => by
        rcases hc with ((rfl | h1) | rfl) | h3
        · omega
        · exact h1.elim
        · omega
        · exact simLoop_calls Q j h3)
      (by simp [computeBitLen_not_calls, OurLib.wordMask_calls, OurLib.rejSample_calls]),
    fun input hw hfits => ?_⟩
  set w := ws input
  have hw1 : 1 ≤ w := by unfold minWidth at hw; omega
  let P := randProg c isLin Q
  let st₀ := startState [input.length] (initMem input) 0
  let st₁ := { st₀ with regs := Function.update st₀.regs rWidth w }
  let st₂ := { st₁ with regs := Function.update st₁.regs rMask (2 ^ w - 1) }
  have hinv₂ : SimInv (r := r) (.init input) st₂ :=
    ((simInv_startState input).setAux (k := rWidth) (by decide) (by decide) rWidth_lt w).setAux
      (k := rMask) (by decide) (by decide) rLen_lt _
  have hpro : ∀ ω, ∃ c_p,
      Runs w P ω (.seq (setWidthStmt c isLin) (.call rMask 2 [.reg rWidth])) st₀ .normal st₂ c_p ∧
      c_p ≤ 90 * (input.length + Nat.log 2 w + 1) + 23 := fun ω => by
    obtain ⟨c_w, hw_run, hc_w⟩ := runs_setWidth hws' (p := P) (ω := ω) (by rfl) hw1 hfits
    obtain ⟨o₁, st₁', c_m, hm_run, hval₁, hmem₁, hpos₁, hc_m⟩ :=
      OurLib.wordMask_runs (p := P) (f := 2) (w := w) (by rfl) ω hw1 le_rfl
        (fun a => (Cslib.WordRAM.Data.Bounded.init (r := 0) hfits).2 (a + 1))
    change c_w ≤ 90 * (input.length + Nat.log 2 w + 1) + 7 at hc_w
    refine ⟨c_w + (1 + c_m + 1) + 1,
      runs_seq' hw_run (runs_call_iff.mpr ⟨[w], OurLib.wordMask, o₁, st₁', c_m,
        by simp [evalArgs, Expr.eval, w], by rfl, hm_run, rfl, ?_,
        by simp [argsSize, Expr.size]⟩),
      by omega⟩
    cases st₁'
    simp only [State.mk.injEq, st₂, st₁] at *
    exact ⟨hmem₁.symm, by simp [hval₁, st₀, w], hpos₁.symm⟩
  have hfwd : ∀ {ω T cfg q l},
      drivenRun w Q T (.running (.init input), 0) ω = some (cfg, q) → HaltedWith w l cfg →
      ∃ m cost, drivenWords w Q T (.running (.init input), 0) ω = some m ∧
        RunsTo w P input ω l cost ∧
        cost ≤ 90 * (input.length + Nat.log 2 w + 1) + (4 * Q.length + 27) * T +
          31 * m + 15 * l.length + 28 := by
    intro ω T cfg q l hrun hhalt
    rcases cfg with _ | ⟨v, d⟩ | _
    · exact hhalt.elim
    · obtain ⟨m, hm, hq⟩ := drivenRun_pos_eq_add_words hrun
      obtain ⟨c_p, hp_run, hc_p⟩ := hpro _
      obtain ⟨st', c_s, hsim, -, hlist, hc_s⟩ :=
        runs_simLoop_fwd (p := P) (useRand := true) hrun hq hhalt hinv₂
          (Cslib.WordRAM.Data.Bounded.init hfits) (Or.inr (by simp [st₂, st₁])) hw
          (Or.inr ⟨rfl, by rfl, by simp [st₂]⟩)
      exact ⟨m, (c_p + c_s + 1) + 2, hm,
        runsTo_of_entry (by rfl) hfits.1 (runs_seq' hp_run hsim) rfl hlist, by omega⟩
    · exact hhalt.elim
  refine ⟨fun S => ?_, fun S T t => ?_⟩
  · rw [wramProb, iSup_cslibProb_eq_coins w Q input 0 S]
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨out, _, hrun, houtS⟩
      obtain ⟨_, _, hcall_top, hout_eq⟩ := runsTo_iff_exists_runs.mp hrun
      obtain ⟨vs, _, _, _, _, hargs_top, hproc0, hmain, -, rfl, -⟩ := runs_call_iff.mp hcall_top
      have hlen_in : input.length < 2 ^ w := hfits.1
      simp only [evalArgs, Expr.eval, hlen_in, ↓reduceIte, Option.some.injEq,
        randProg, List.getElem?_cons_zero] at hargs_top hproc0
      rcases hargs_top with rfl
      rcases hproc0 with rfl
      simp only [Function.update_self] at hout_eq
      obtain ⟨_, hp_run, -⟩ := hpro ω
      obtain ⟨_, ⟨f, hf⟩⟩ := runs_seq_inv_of hmain hp_run
      obtain ⟨T, v, d, q, hdr, ho, hfit_out, hlist⟩ :=
        exec_simLoop_bwd hw hinv₂ (Cslib.WordRAM.Data.Bounded.init hfits)
          (by simp [st₂, st₁]) (by simp [st₂]) hf
      have hl_eq : Cslib.WordRAM.outputList d.mem v = out := by
        rw [← hout_eq, ho]
        exact List.ext_getElem (by simp [Outcome.value]) fun i hi _ => by
          simpa using (hlist i hi).symm
      exact ⟨T, .halted v d, q, hdr, out, houtS, hl_eq, hl_eq ▸ hfit_out⟩
    · rintro ⟨T, cfg, q, hdr, l, hlS, hhalt⟩
      obtain ⟨_, cost, -, hrun, -⟩ := hfwd hdr hhalt
      exact ⟨l, cost, hrun, hlS⟩
  · refine le_trans (cslibProb_le_words_add_pow w Q input T t 0 S) (add_le_add ?_ le_rfl)
    rw [wramProb]
    refine measure_mono ?_
    rintro ω ⟨cfg, m, hdr, hm, hmle, l, hlS, hhalt⟩
    obtain ⟨m', cost, hm', hrun, hcost⟩ := hfwd hdr hhalt
    have : m' = m := Option.some.inj (hm'.symm.trans hm)
    exact ⟨l, cost, hrun, hlS, by subst this; nlinarith⟩

end WordRAMCslib.OfCslib
