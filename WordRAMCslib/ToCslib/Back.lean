module

public import WordRAMCslib.ToCslib.Sim
import WordRAMCslib.Prob.DrivenExecRuns
import WordRAM.Entry

/-!
# Converse simulation for randomized `WordRAM`-to-`Cslib.WordRAM` compilation

Proves `compileProgramCode_rand_back`: whenever `compileProgramCode .rand P` terminates under
`DrivenExec` on tape `ω'` with list output `l`, the source `WordRAM` program `P` terminates on
`subBits (w + 1) w 0 ω'` with the same output `l`. Uses `DrivenExec.unique`, inversion of word
checks, and strong induction on the `DrivenExec` step count.
-/

@[expose] public section

namespace WordRAMCslib.ToCslib

open WordRAM
open Cslib.WordRAM (Data Exec Cond Op Code Fits)

private theorem drivenExec_codeFault_false {P : Program} {w : ℕ} {ω : ℕ → Bool}
    {x y : Data (numRegs P)} {q q' n : ℕ} (hbound : x.regs (regBound P) = 2 ^ w)
    (h : DrivenExec (w + 1) ω (codeFault P) (x, q) (y, q') n) : False := by
  obtain ⟨hop, _, _⟩ := h.inv_op
  simp only [Op.eval_bin, Cslib.WordRAM.BinOp.eval, hbound, Data.put_eq_some] at hop
  have hfit : 2 ^ w + 2 ^ w < 2 ^ (w + 1) := hop.1
  rw [pow_succ] at hfit
  omega

private theorem drivenExec_checkWord_inv {P : Program} {w : ℕ} {ω : ℕ → Bool}
    {r : Fin (numRegs P)} {x y : Data (numRegs P)} {q q' n : ℕ}
    (hbound : x.regs (regBound P) = 2 ^ w)
    (h : DrivenExec (w + 1) ω (checkWord P r) (x, q) (y, q') n) :
    x.regs r < 2 ^ w ∧ y = x ∧ q' = q := by
  rcases h.inv_branch with ⟨hcond, _, hpos, _⟩ | ⟨_, _, hneg, _⟩
  · obtain ⟨hy, hq, _⟩ := hpos.unique (drivenExec_of_exec (exec_codeNop P (w + 1) x))
    exact ⟨by simpa [Cond.holds_lt, hbound] using hcond, hy, hq⟩
  · exact (drivenExec_codeFault_false hbound hneg).elim

private theorem checkWord_temp_inv {P : Program} {w t v q q' n : ℕ} {ω : ℕ → Bool}
    {d y : Data (numRegs P)} (ht : t < progBound P) (hbd : d.regs (regBound P) = 2 ^ w)
    (h : DrivenExec (w + 1) ω (checkWord P (tempReg P t)) (d.set (tempReg P t) v, q) (y, q') n) :
    v < 2 ^ w := by
  have hbd' : (d.set (tempReg P t) v).regs (regBound P) = 2 ^ w := by
    rw [regs_set_ne _ _ _ _ (by rw [tempReg_val P ht]; unfold tempBase retBase; simp; omega), hbd]
  simpa using (drivenExec_checkWord_inv hbd' h).1

private theorem compileExpr_of_eval {P : Program} {f w t q q' n : ℕ} {ω : ℕ → Bool} {e : Expr}
    {st : WordRAM.State} {o : WordRAM.Outcome} {x y : Data (numRegs P)} (hf : f < procCount P)
    (hb : t + exprBound e ≤ progBound P) (hrel : Rel .rand w P f st o x) (v : ℕ)
    (hv : e.eval w st = some v)
    (h : DrivenExec (w + 1) ω (compileExpr .rand P f e t) (x, q) (y, q') n) :
    ∃ v, e.eval w st = some v ∧ y.regs (tempReg P t) = v ∧ y.mem = x.mem ∧
      Below (tempBase P + t) x y ∧ q' = q := by
  obtain ⟨_, _, hex, _, hval, hmem, hfr⟩ := compileExpr_correct (t := t) hf hb hrel hv
  obtain ⟨rfl, rfl, _⟩ := h.unique (drivenExec_of_exec hex)
  exact ⟨v, hv, hval, hmem, hfr, rfl⟩

private theorem compileExpr_back {P : Program} {f w : ℕ} {ω : ℕ → Bool} {e : Expr}
    {t q q' n : ℕ} {st : WordRAM.State} {o : WordRAM.Outcome} {x y : Data (numRegs P)}
    (hf : f < procCount P) (hb : t + exprBound e ≤ progBound P) (hrel : Rel .rand w P f st o x)
    (h : DrivenExec (w + 1) ω (compileExpr .rand P f e t) (x, q) (y, q') n) :
    ∃ v, e.eval w st = some v ∧ y.regs (tempReg P t) = v ∧ y.mem = x.mem ∧
      Below (tempBase P + t) x y ∧ q' = q := by
  induction e generalizing t x y q q' n with
  | const k =>
    have ht_lt : t < progBound P := by simp only [exprBound] at hb; omega
    obtain ⟨_, _, _, _, h1, h2, _⟩ := h.inv_seq
    obtain ⟨ho1, _, _⟩ := h1.inv_op
    simp only [Op.eval_const, Data.put_eq_some] at ho1
    rcases ho1 with ⟨_, rfl⟩
    exact compileExpr_of_eval hf hb hrel k
      (by simp [Expr.eval, checkWord_temp_inv ht_lt (hrel.const.bound rfl) h2]) h
  | reg r =>
    exact compileExpr_of_eval hf hb hrel (st.regs r) rfl h
  | load a ih =>
    simp only [exprBound] at hb
    obtain ⟨_, _, _, _, h1, _, _⟩ := h.inv_seq
    obtain ⟨addr, ha, _, _, _, _⟩ := ih (by omega) hrel h1
    exact compileExpr_of_eval hf (by simp only [exprBound]; omega) hrel (st.mem addr)
      (by simp [Expr.eval, ha]) h
  | bin op a b iha ihb =>
    simp only [exprBound] at hb
    have ha1 := one_le_exprBound a
    have ht_lt : t < progBound P := by omega
    obtain ⟨d2, q2, _, _, h12, h34, _⟩ := h.inv_seq
    obtain ⟨d1, q1, _, _, h1, h2, _⟩ := h12.inv_seq
    obtain ⟨d3, q3, _, _, h3, h4, _⟩ := h34.inv_seq
    obtain ⟨va, ha, hval1, hmem1, hfr1, rfl⟩ := iha (by omega) hrel h1
    have hrel1 := hrel.of_below hf hmem1 (hfr1.mono (by omega))
    obtain ⟨vb, hb', hval2, _, hfr2, rfl⟩ := ihb (by omega) hrel1 h2
    have hval1' : d2.regs (tempReg P t) = va := by
      rw [hfr2 _ (by rw [tempReg_val P ht_lt]; omega), hval1]
    have hd3 : d3 = d2.set (tempReg P t) (op.eval va vb) := by
      cases hcop : toCslibBinOp op with
      | some cop =>
        simp only [compileBinCore, hcop] at h3
        obtain ⟨ho3, _, _⟩ := h3.inv_op
        simp only [Op.eval_bin, hval1', hval2, toCslibBinOp_eval hcop, Data.put_eq_some] at ho3
        exact ho3.2.symm
      | none =>
        have hfit : Fits (w + 1) (op.eval va vb) := by
          cases op <;> simp [toCslibBinOp] at hcop <;> simp only [WordRAM.BinOp.eval] <;>
            split_ifs <;>
            first
            | exact Cslib.WordRAM.fits_one (Nat.succ_ne_zero w)
            | exact Cslib.WordRAM.fits_zero (w + 1)
        obtain ⟨_, _, hex3⟩ := exec_compileBinCore hval1' hval2 hfit
        exact (h3.unique (drivenExec_of_exec hex3)).1
    subst hd3
    have hbd2 : d2.regs (regBound P) = 2 ^ w := by
      rw [hfr2 _ (by unfold tempBase retBase; simp; omega), hrel1.const.bound rfl]
    exact compileExpr_of_eval hf (by simp only [exprBound]; omega) hrel (op.eval va vb)
      (by simp [Expr.eval, ha, hb', checkWord_temp_inv ht_lt hbd2 h4]) h

private theorem compileExpr0_back {P : Program} {f w q q' n : ℕ} {ω : ℕ → Bool} {e : Expr}
    {st : WordRAM.State} {o : WordRAM.Outcome} {x y : Data (numRegs P)} (hf : f < procCount P)
    (hb : exprBound e ≤ progBound P) (hrel : Rel .rand w P f st o x)
    (h : DrivenExec (w + 1) ω (compileExpr .rand P f e 0) (x, q) (y, q') n) :
    ∃ v, e.eval w st = some v ∧ y.regs (tempReg P 0) = v ∧ Rel .rand w P f st o y ∧ q' = q := by
  obtain ⟨v, hv, ht0, hmem, hfr, rfl⟩ := compileExpr_back (t := 0) hf (by omega) hrel h
  exact ⟨v, hv, ht0, hrel.of_below hf hmem (hfr.mono (by omega)), rfl⟩

private theorem compileArgs_back {P : Program} {f g w : ℕ} {ω : ℕ → Bool} {args : List Expr}
    {i k q q' n : ℕ} {st : WordRAM.State} {o : WordRAM.Outcome} {x y : Data (numRegs P)}
    (hfg : f < g) (hg : g < procCount P) (hik : i + k ≤ progBound P) (hlen : args.length ≤ k)
    (hb : argsBound args ≤ progBound P) (hrel : Rel .rand w P f st o x)
    (h : DrivenExec (w + 1) ω (compileArgs .rand P f g args i k) (x, q) (y, q') n) :
    ∃ vs, evalArgs w st args = some vs := by
  induction k generalizing args i x y q q' n with
  | zero =>
    cases args with
    | nil => exact ⟨[], rfl⟩
    | cons _ _ => simp at hlen
  | succ k ih =>
    cases args with
    | nil => exact ⟨[], rfl⟩
    | cons e es =>
      simp only [argsBound, List.length_cons] at hlen hb
      obtain ⟨_, _, _, _, h1, h2, _⟩ := h.inv_seq
      obtain ⟨_, _, _, _, h1a, h1b, _⟩ := h1.inv_seq
      obtain ⟨v, hv, _, hrel1, _⟩ := compileExpr0_back (lt_trans hfg hg) (by omega) hrel h1a
      obtain ⟨ho, _, _⟩ := h1b.inv_op
      simp only [Op.eval_copy, Option.some.injEq] at ho
      subst ho
      obtain ⟨vs, hvs⟩ :=
        ih (i := i + 1) (by omega) (by omega) (by omega) (hrel1.set_other hfg hg (by omega)) h2
      exact ⟨v :: vs, by simp [evalArgs, hv, hvs]⟩

private theorem compileStmt_back {P : Program} (hrec : P.IsNonRecursive) {w : ℕ}
    {ω' : ℕ → Bool} :
    ∀ n, ∀ {d f m q' : ℕ} {s : Stmt} {st : WordRAM.State} {x y : Data (numRegs P)},
      f < P.procs.length → P.procs.length - f ≤ d + 1 → (∀ g, s.Calls g → f < g) →
      stmtBound s ≤ progBound P → Rel .rand w P f st .normal x → st.pos = m * w →
      DrivenExec (w + 1) ω' (compileStmtAux .rand P (compileProcAt .rand P d) f s)
        (x, m * (w + 1)) (y, q') n →
      ∃ o st' c, Runs w P (subBits (w + 1) w 0 ω') s st o st' c := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro d f m q' s st x y hf hd hcalls hb hrel hpos h
    have hB2 := two_le_progBound P
    have hfc : f < procCount P := lt_of_lt_of_le hf (Nat.le_max_right 1 _)
    cases s with
    | nop => exact ⟨.normal, st, 1, runs_nop_iff.mpr ⟨rfl, rfl, rfl⟩⟩
    | rand _ => exact ⟨.normal, _, 1, runs_rand_iff.mpr ⟨rfl, rfl, rfl⟩⟩
    | assign _ e =>
      simp only [stmtBound] at hb
      obtain ⟨_, _, _, _, h1, _, _⟩ := h.inv_seq
      obtain ⟨v, hv, _, _, _⟩ := compileExpr0_back hfc (by omega) hrel h1
      exact ⟨.normal, _, _, runs_assign_iff.mpr ⟨v, hv, rfl, rfl, rfl⟩⟩
    | store a e =>
      simp only [stmtBound] at hb
      have ha1 := one_le_exprBound a
      obtain ⟨_, _, _, _, h1, h234, _⟩ := h.inv_seq
      obtain ⟨_, _, _, _, h2, _, _⟩ := h234.inv_seq
      obtain ⟨addr, ha, _, hrel1, _⟩ := compileExpr0_back hfc (by omega) hrel h1
      obtain ⟨val, he, _, _, _, _⟩ := compileExpr_back (t := 1) hfc (by omega) hrel1 h2
      exact ⟨.normal, _, _, runs_store_iff.mpr ⟨addr, val, ha, he, rfl, rfl, rfl⟩⟩
    | ret e =>
      simp only [stmtBound] at hb
      obtain ⟨_, _, _, _, h1, _, _⟩ := h.inv_seq
      obtain ⟨v, hv, _, _, _⟩ := compileExpr0_back hfc hb hrel h1
      exact ⟨.returned v, st, _, runs_ret_iff.mpr ⟨v, hv, rfl, rfl, rfl⟩⟩
    | seq s t =>
      simp only [stmtBound] at hb
      have hsc : ∀ g, s.Calls g → f < g := fun g hg => hcalls g (Or.inl hg)
      obtain ⟨d1, _, n1, n2, h1, h2, hn⟩ := h.inv_seq
      have := drivenExec_pos h2
      obtain ⟨o1, st1, c1, hruns1⟩ := ih n1 (by omega) hf hd hsc (by omega) hrel hpos h1
      cases o1 with
      | returned v =>
        exact ⟨.returned v, st1, c1 + 1, runs_seq_iff.mpr (Or.inl ⟨v, c1, hruns1, rfl, rfl⟩)⟩
      | normal =>
        obtain ⟨_, m1, _, hf1, _, hrel1, _, hpos1⟩ :=
          compileStmt_correct (mode := .rand) hrec hf hd hsc (by omega) hrel (fun _ => hpos) hruns1
        obtain ⟨rfl, rfl, _⟩ := h1.unique hf1
        obtain ⟨nt, ht_exec, hnt⟩ :=
          h2.inv_branch_pos (by simp [Cond.holds_eq, hrel1.retFlag, hrel1.const.zero])
        obtain ⟨o2, st2, c2, hruns2⟩ :=
          ih nt (by omega) hf hd (fun g hg => hcalls g (Or.inr hg)) (by omega)
            hrel1 (hpos1 rfl) ht_exec
        exact ⟨o2, st2, c1 + c2 + 1,
          runs_seq_iff.mpr (Or.inr ⟨st1, c1, c2, hruns1, hruns2, rfl⟩)⟩
    | cond e s t =>
      simp only [stmtBound] at hb
      obtain ⟨d1, _, n1, n2, h1, h2, hn⟩ := h.inv_seq
      obtain ⟨v, hv, ht0, hrel1, rfl⟩ := compileExpr0_back hfc (by omega) hrel h1
      by_cases hv0 : v = 0
      · obtain ⟨nt, ht_exec, hnt⟩ :=
          h2.inv_branch_pos (by simp [Cond.holds_eq, ht0, hrel1.const.zero, hv0])
        obtain ⟨o2, st2, c2, hruns2⟩ :=
          ih nt (by omega) hf hd (fun g hg => hcalls g (Or.inr hg)) (by omega) hrel1 hpos ht_exec
        exact ⟨o2, st2, _, runs_cond_iff.mpr ⟨v, c2, hv, by simpa [hv0] using hruns2, rfl⟩⟩
      · obtain ⟨ns, hs_exec, hns⟩ :=
          h2.inv_branch_neg (by simp [Cond.holds_eq, ht0, hrel1.const.zero, hv0])
        obtain ⟨o2, st2, c2, hruns2⟩ :=
          ih ns (by omega) hf hd (fun g hg => hcalls g (Or.inl hg)) (by omega) hrel1 hpos hs_exec
        exact ⟨o2, st2, _, runs_cond_iff.mpr ⟨v, c2, hv, by simpa [hv0] using hruns2, rfl⟩⟩
    | loop e body =>
      simp only [stmtBound] at hb
      obtain ⟨d0, q0, n0, nL, h0, hL, hn⟩ := h.inv_seq
      obtain ⟨hconst0, hrel0, _⟩ := exec_temp0_one hfc hrel
      obtain ⟨rfl, rfl, hn0⟩ := h0.unique (drivenExec_of_exec hconst0)
      rcases hL.inv_loop with ⟨hc, _, _, _⟩ | ⟨_, _, _, nb, nr, hb_all, hrest, hnL⟩
      · exact (hc (by simp [Cond.holds_lt, hrel0.const.zero])).elim
      · obtain ⟨d1, _, ne, nbr, hexpr, hbr, hnb⟩ := hb_all.inv_seq
        obtain ⟨v, he, ht0, hrel1, rfl⟩ := compileExpr0_back hfc (by omega) hrel0 hexpr
        by_cases hv : v = 0
        · subst hv
          exact ⟨.normal, st, _, runs_loop_iff.mpr (Or.inl ⟨he, rfl, rfl, rfl⟩)⟩
        · obtain ⟨nbf, hbf, hnbr⟩ :=
            hbr.inv_branch_pos (by simp [Cond.holds_lt, hrel1.const.zero, ht0]; omega)
          obtain ⟨d2, _, nbody, nsub, hbody, hsub, hnbf⟩ := hbf.inv_seq
          obtain ⟨o1, st1, c1, hruns1⟩ :=
            ih nbody (by omega) (s := body) hf hd hcalls (by omega) hrel1 hpos hbody
          cases o1 with
          | returned u =>
            exact ⟨.returned u, st1, _,
              runs_loop_iff.mpr (Or.inr (Or.inl ⟨v, u, c1, he, hv, hruns1, rfl, rfl⟩))⟩
          | normal =>
            obtain ⟨_, m1, _, hfb, _, hrel2, _, hpos1⟩ :=
              compileStmt_correct (mode := .rand) (s := body) hrec hf hd hcalls (by omega)
                hrel1 (fun _ => hpos) hruns1
            obtain ⟨rfl, rfl, _⟩ := hbody.unique hfb
            obtain ⟨hosub, rfl, hnsub⟩ := hsub.inv_op
            simp only [Op.eval_bin, Cslib.WordRAM.BinOp.eval, hrel2.const.one, hrel2.retFlag,
              Nat.sub_zero, Data.put_eq_some] at hosub
            rcases hosub with ⟨_, rfl⟩
            obtain ⟨o2, st2, c2, hruns2⟩ :=
              ih (1 + nr) (by omega) hf hd hcalls (by simp only [stmtBound]; exact hb)
                hrel2 (hpos1 rfl) ((drivenExec_of_exec (exec_temp0_one hfc hrel2).1).seq hrest)
            exact ⟨o2, st2, _,
              runs_loop_iff.mpr (Or.inr (Or.inr ⟨v, st1, c1, c2, he, hv, hruns1, hruns2, rfl⟩))⟩
    | call r g args =>
      simp only [stmtBound] at hb
      by_cases hg : g < P.procs.length
      · simp only [compileStmtAux, hg, not_true_eq_false, and_false, ↓reduceIte] at h
        have hfg_lt : f < g := hcalls g rfl
        have hgc : g < procCount P := lt_of_lt_of_le hg (Nat.le_max_right 1 _)
        obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
        have hproc : P.procs[g]? = some P.procs[g] := List.getElem?_eq_getElem hg
        obtain ⟨d2, _, n2, n34, h2, h34, hn⟩ := h.inv_seq
        obtain ⟨_, _, n3, _, h3, _, hn34⟩ := h34.inv_seq
        obtain ⟨vs, hargs_eval⟩ :=
          compileArgs_back hfg_lt hgc (Nat.zero_add _).le
            (le_trans (argsLen_le_bound args) (by omega)) (by omega) hrel h2
        obtain ⟨_, _, hex2, _, hrel_c, _⟩ :=
          compileArgs_call hfg_lt hgc (by omega) hrel hargs_eval
        obtain ⟨rfl, rfl, _⟩ := h2.unique (drivenExec_of_exec hex2)
        have := drivenExec_pos h2
        obtain ⟨o1, st1, c1, hruns1⟩ :=
          ih n3 (by omega) (d := d') (st := startState vs st.mem st.pos) hg (by omega)
            (fun h hh => hrec g _ hproc h hh) (stmtBound_le_progBound hproc) hrel_c hpos
            (by simpa [compileProcAt, hproc] using h3)
        exact ⟨.normal, _, _,
          runs_call_iff.mpr ⟨vs, P.procs[g], o1, st1, c1, hargs_eval, hproc, hruns1, rfl, rfl, rfl⟩⟩
      · simp only [compileStmtAux, hg, not_false_eq_true, and_self, ↓reduceIte] at h
        exact (drivenExec_codeFault_false (hrel.const.bound rfl) h).elim

/-- **Converse simulation for `compileProgramCode .rand P`.** -/
theorem compileProgramCode_rand_back {P : Program} (hrec : P.IsNonRecursive) {w q' n : ℕ}
    {ω' : ℕ → Bool} {input l : List ℕ} (hwords : ∀ v ∈ input, v < 2 ^ w)
    {y : Data (numRegs P)}
    (h : DrivenExec (w + 1) ω' (compileProgramCode .rand P) (.init input, 0) (y, q') n)
    (hout : Cslib.WordRAM.outputList y.mem (y.regs (regZero P)) = l) :
    ∃ cost, RunsTo w P input (subBits (w + 1) w 0 ω') l cost := by
  have hcode := h
  unfold compileProgramCode at h
  obtain ⟨d2, _, _, _, hinit, hrest, _⟩ := h.inv_seq
  obtain ⟨_, _, _, hex_init, hlen2, hbd2, hrel2_of⟩ := exec_programInit .rand P w input hwords
  obtain ⟨rfl, rfl, _⟩ := hinit.unique (drivenExec_of_exec hex_init)
  obtain ⟨_, _, _, _, hchk, hrest2, _⟩ := hrest.inv_seq
  obtain ⟨_, _, n0, _, hproc0, _, _⟩ := hrest2.inv_seq
  obtain ⟨hlen_lt, rfl, rfl⟩ := drivenExec_checkWord_inv (hbd2 rfl) hchk
  rw [hlen2] at hlen_lt
  have hrel2 := hrel2_of hlen_lt
  cases hlen : P.procs.length with
  | zero =>
    rw [hlen] at hproc0
    exact (drivenExec_codeFault_false (hbd2 rfl) hproc0).elim
  | succ d =>
    have hlen_procs : 0 < P.procs.length := hlen ▸ Nat.zero_lt_succ d
    have hproc_eq : P.procs[0]? = some P.procs[0] := List.getElem?_eq_getElem hlen_procs
    obtain ⟨o0, st1, c0, hruns0⟩ :=
      compileStmt_back hrec n0 (d := d) (f := 0) (m := 0) hlen_procs (by omega)
        (fun g hg => hrec 0 _ hproc_eq g hg) (stmtBound_le_progBound hproc_eq) hrel2
        (by simp [startState])
        (by rw [hlen] at hproc0; simpa [compileProcAt, hproc_eq] using hproc0)
    have hrun : RunsTo w P input (subBits (w + 1) w 0 ω')
        ((List.range o0.value).map st1.mem) (argsSize [.const input.length] + c0 + 1) :=
      runsTo_iff_exists_runs.mpr
        ⟨.normal, { st1 with regs := Function.update (fun _ => 0) 0 o0.value },
         runs_call_iff.mpr
           ⟨[input.length], P.procs[0], o0, st1, c0, by simp [evalArgs, Expr.eval, hlen_lt],
            hproc_eq, hruns0, rfl, rfl, rfl⟩,
         by simp⟩
    obtain ⟨y', _, _, hdrv', _, hout', _⟩ :=
      compileProgramCode_correct (mode := .rand) hrec hwords hrun
    obtain ⟨rfl, _, _⟩ := hcode.unique hdrv'
    rw [hout] at hout'
    exact ⟨_, hout' ▸ hrun⟩

end WordRAMCslib.ToCslib
