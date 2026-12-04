module

public import WordRAM.Derec.SimInstr

/-!
# Simulation of `execD` by the compiled dispatch loop

This file proves the central simulation theorem `sim_execD`: any terminating `execD` evaluation of
a guest statement `s` at word size `w` and random bits `subBits (w + 1) w 1 ω`, starting from a
matching host state at `regPC = start`, is matched by a `StepRun` of the compiled dispatcher of
`compileHost Q` at word size `w + 1` and random bits `ω`, in at most `simStepConst Q * cQ` steps.

The proof proceeds by induction on the fuel of `execD`, handling each of the nine `Stmt`
constructors directly via the instruction lemmas in `WordRAM/Derec/SimInstr.lean`.
-/

@[expose] public section

namespace WordRAM.Derec

open WordRAM

/-! ### Simulation context, invariant, and postcondition -/

/-- Constant factor of host loop steps per guest step. -/
def simStepConst (Q : Program) : ℕ :=
  8 * (compileProg Q).length + 6 * progRegBound Q + 70

/-- Fixed parameters and word-size hypotheses for simulating `Q` at word size `w` with stack
budget `D`. -/
structure SimCtx where
  Q : Program
  w : ℕ
  D : ℕ
  ω : ℕ → Bool
  hw : 2 < 2 ^ (w + 1)
  hF : 2 * frameSize (progRegBound Q) < 2 ^ (w + 1)
  hM : (compileProg Q).length < 2 ^ (w + 1)
  hD : frameSize (progRegBound Q) * D ≤ 2 ^ w

namespace SimCtx

variable (C : SimCtx)

abbrev R : ℕ := progRegBound C.Q
abbrev F : ℕ := frameSize C.R
abbrev code : List Instr := compileProg C.Q
abbrev H : Program := compileHost C.Q
abbrev stepBody : Stmt := dispatchFrom C.R (procEntry C.Q.procs) 1 C.code

theorem hw1 : 1 < 2 ^ (C.w + 1) := by have := C.hw; omega

theorem two_mul_F_mul_le {d : ℕ} (hd : d ≤ C.D) : 2 * C.F * d ≤ 2 ^ (C.w + 1) := by
  have h1 : C.F * d ≤ C.F * C.D := Nat.mul_le_mul_left C.F hd
  have h2 : C.F * C.D ≤ 2 ^ C.w := C.hD
  have h3 : 2 * C.F * d = 2 * (C.F * d) := by ring
  rw [pow_succ]; omega

theorem simStepConst_eq (C : SimCtx) :
    simStepConst C.Q = 8 * C.code.length + 6 * C.R + 70 := rfl

private theorem cost_step1_le {A k x : ℕ} (hA : k ≤ A) (h4 : 4 ≤ A) :
    4 * x + k ≤ A * (x + 1) := by
  have h1 : 4 * x ≤ A * x := Nat.mul_le_mul_right x h4
  have h2 : A * (x + 1) = A * x + A := by ring
  omega

private theorem cost_step2_le {A k x y : ℕ} (hA : k ≤ A) (h4 : 4 ≤ A) :
    4 * x + k + A * y ≤ A * (x + y + 1) := by
  have h1 : 4 * x ≤ A * x := Nat.mul_le_mul_right x h4
  have h2 : A * (x + y + 1) = A * x + A * y + A := by ring
  omega

private theorem cost_step3_le {A k x y z : ℕ} (hA : k ≤ A) (h4 : 4 ≤ A) :
    4 * x + k + A * y + A * z ≤ A * (x + y + z + 1) := by
  have h1 : 4 * x ≤ A * x := Nat.mul_le_mul_right x h4
  have h2 : A * (x + y + z + 1) = A * x + A * y + A * z + A := by ring
  omega

end SimCtx

/-- Well-formedness of a frame header `(retLbl, retOff)` at stack depth `depth`. -/
def FrameHead (R depth retLbl retOff : ℕ) : Prop :=
  match depth with
  | 0 => retLbl = 0
  | _ + 1 => retLbl ≠ 0 ∧ ∃ retReg < R, retOff = 2 * retReg + 5

/-- Simulation invariant relating guest state `stQ` and host state `stH` at stack depth `depth`
with active frame header `(retLbl, retOff)`. -/
structure SimInv (C : SimCtx) (depth retLbl retOff : ℕ) (stQ stH : State) : Prop where
  mem_lt : ∀ a, stQ.mem a < 2 ^ C.w
  reg_lt : ∀ r, stQ.regs r < 2 ^ C.w
  even : ∀ a, stH.mem (2 * a) = stQ.mem a
  regs : ∀ r < C.R, stH.mem (2 * C.F * depth + 2 * r + 5) = stQ.regs r
  sp : stH.regs regSP = 2 * C.F * depth
  lbl : stH.mem (2 * C.F * depth + 1) = retLbl
  off : stH.mem (2 * C.F * depth + 3) = retOff
  pos : ∃ k, stQ.pos = k * C.w ∧ stH.pos = k * (C.w + 1)

/-- Postcondition of simulating a statement from `(stQ, stH)` at depth `depth` with continuation
label `next`, ending with guest outcome `o` and final states `(stQ', stH')`. -/
def SimPost (C : SimCtx) (depth retLbl retOff next : ℕ) (stH : State)
    (o : Outcome) (stQ' stH' : State) : Prop :=
  (∀ a, stH'.mem (2 * a) = stQ'.mem a) ∧
  (∃ k', stQ'.pos = k' * C.w ∧ stH'.pos = k' * (C.w + 1)) ∧
  match o with
  | .normal =>
    stH'.regs regPC = next ∧
    stH'.regs regSP = 2 * C.F * depth ∧
    (∀ r < C.R, stH'.mem (2 * C.F * depth + 2 * r + 5) = stQ'.regs r) ∧
    stH'.mem (2 * C.F * depth + 1) = retLbl ∧
    stH'.mem (2 * C.F * depth + 3) = retOff ∧
    (∀ j < C.F * depth, stH'.mem (2 * j + 1) = stH.mem (2 * j + 1))
  | .returned v =>
    match depth with
    | 0 => stH'.regs regPC = 0 ∧ stH'.regs regVal = v
    | depth' + 1 =>
      stH'.regs regPC = retLbl ∧
      stH'.regs regSP = 2 * C.F * depth' ∧
      (∀ j < C.F * (depth' + 1),
        stH'.mem (2 * j + 1) =
          if 2 * j + 1 = 2 * C.F * depth' + retOff then v else stH.mem (2 * j + 1))

/-! ### Helper lemma for normal return at the end of a procedure body -/

theorem stepRun_ret_const_zero (C : SimCtx) {depth retLbl retOff l : ℕ}
    {stQ stH : State}
    (hdepth : depth < C.D)
    (hl1 : 1 ≤ l) (hlM : l ≤ C.code.length)
    (hcode : C.code[l - 1]? = some (.ret (.const 0)))
    (hhead : FrameHead C.R depth retLbl retOff)
    (hinv : SimInv C depth retLbl retOff stQ stH)
    (hpc : stH.regs regPC = l) :
    ∃ stH' cH, StepRun (C.w + 1) C.H C.ω C.stepBody stH stH' cH ∧
      cH ≤ 4 * C.code.length + 35 ∧
      SimPost C depth retLbl retOff l stH (.returned 0) stQ stH' := by
  have hl_lt : l < 2 ^ (C.w + 1) := lt_of_le_of_lt hlM C.hM
  have he0 : (Expr.const 0).eval C.w stQ = some 0 := Expr.eval_const (Nat.two_pow_pos C.w)
  cases depth with
  | zero =>
    have hret0 : retLbl = 0 := hhead
    obtain ⟨stH', c, hrun, hc, hmem, hpos, hpc', hval'⟩ :=
      runs_emitInstr_ret_zero (H := C.H) (ω := C.ω) (entry := procEntry C.Q.procs)
        C.hw C.hF hinv.mem_lt hinv.reg_lt hinv.even
        (by simpa using hinv.regs) (by simpa using hinv.sp)
        (by simpa [hret0] using hinv.lbl) (by simp [exprRegBound]) he0
    refine ⟨stH', c + 4 * l + 2,
      stepRun_at C.hw1 hl1 hl_lt hcode hpc hrun, by simp [Expr.size] at hc; omega, ?_, ?_, hpc', hval'⟩
    · intro a; rw [hmem]; exact hinv.even a
    · obtain ⟨k, hkQ, hkH⟩ := hinv.pos; exact ⟨k, hkQ, by rw [hpos]; exact hkH⟩
  | succ depth' =>
    obtain ⟨hretLbl, retReg, hretReg, hretOff⟩ := hhead
    obtain ⟨stH', c, hrun, hc, hpos, hpc', hsp', hmem'⟩ :=
      runs_emitInstr_ret_succ (H := C.H) (ω := C.ω) (entry := procEntry C.Q.procs)
        C.hw C.hF (C.two_mul_F_mul_le (by omega)) hretLbl hretReg
        hinv.mem_lt hinv.reg_lt hinv.even hinv.regs hinv.sp hinv.lbl
        (hretOff ▸ hinv.off) (by simp [exprRegBound]) he0
    refine ⟨stH', c + 4 * l + 2,
      stepRun_at C.hw1 hl1 hl_lt hcode hpc hrun, by simp [Expr.size] at hc; omega, ?_, ?_, hpc', hsp', ?_⟩
    · intro a
      rw [hmem', Function.update_of_ne]
      · exact hinv.even a
      · have := two_mul_ne_frameOdd a C.F depth' (retReg + 2)
        omega
    · obtain ⟨k, hkQ, hkH⟩ := hinv.pos; exact ⟨k, hkQ, by rw [hpos]; exact hkH⟩
    · intro j _
      rw [hmem', hretOff]
      split_ifs with heq
      · simp [heq]
      · simp [Function.update_of_ne heq]

/-! ### Main simulation theorem -/

/-- Every terminating `execD` run of a guest statement `s` is simulated by a `StepRun` of the
compiled dispatcher in at most `simStepConst C.Q * cQ` steps. -/
theorem sim_execD (C : SimCtx) {d fuel : ℕ} {s : Stmt} {stQ stQ' : State}
    {o : Outcome} {cQ : ℕ}
    (hex : execD C.w C.Q (subBits (C.w + 1) C.w 1 C.ω) d fuel s stQ = some (o, stQ', cQ))
    {depth retLbl retOff start next : ℕ} {stH : State}
    (hdepth : depth + d < C.D)
    (hcode : CodeAt C.code start (compileStmt start next s))
    (hnext1 : 1 ≤ next) (hnextM : next ≤ C.code.length)
    (hb : stmtRegBound s ≤ C.R)
    (hhead : FrameHead C.R depth retLbl retOff)
    (hinv : SimInv C depth retLbl retOff stQ stH)
    (hpc : stH.regs regPC = start) :
    ∃ stH' cH, StepRun (C.w + 1) C.H C.ω C.stepBody stH stH' cH ∧
      cH ≤ simStepConst C.Q * cQ ∧
      SimPost C depth retLbl retOff next stH o stQ' stH' := by
  induction fuel generalizing d s stQ stQ' o cQ depth retLbl retOff start next stH with
  | zero => simp [execD] at hex
  | succ fuel ih =>
    have hstart1 : 1 ≤ start := hcode.1
    have hstartM : start ≤ C.code.length := by
      have hend := hcode.end_le (by simp only [compileStmt_length]; exact one_le_stmtLen s)
      have h1 := one_le_stmtLen s
      simp only [compileStmt_length] at hend
      omega
    have hstart_lt : start < 2 ^ (C.w + 1) := lt_of_le_of_lt hstartM C.hM
    have hnext_lt : next < 2 ^ (C.w + 1) := lt_of_le_of_lt hnextM C.hM
    have hFd : 2 * C.F * (depth + 1) ≤ 2 ^ (C.w + 1) := C.two_mul_F_mul_le (by omega)
    have h4A : 4 ≤ simStepConst C.Q := by rw [C.simStepConst_eq]; omega
    cases s with
    | nop =>
      simp only [execD, Option.some.injEq, Prod.mk.injEq] at hex
      rcases hex with ⟨rfl, rfl, rfl⟩
      have hinstr : C.code[start - 1]? = some (.nop next) := hcode.get
      have hrun := runs_emitInstr_nop (H := C.H) (ω := C.ω) (R := C.R)
        (entry := procEntry C.Q.procs) (stH := stH) hnext_lt
      refine ⟨_, 2 + 4 * start + 2, stepRun_at C.hw1 hstart1 hstart_lt hinstr hpc hrun,
        by rw [C.simStepConst_eq]; omega,
        hinv.even, hinv.pos, by simp,
        by simp only [Function.update_of_ne (by decide : regSP ≠ regPC), hinv.sp],
        hinv.regs, hinv.lbl, hinv.off, fun _ _ => rfl⟩
    | assign r e =>
      simp only [execD] at hex
      cases he : e.eval C.w stQ with
      | none => simp [he] at hex
      | some v =>
        simp only [he, Option.some.injEq, Prod.mk.injEq] at hex
        rcases hex with ⟨rfl, rfl, rfl⟩
        simp only [stmtRegBound, Nat.max_le] at hb
        have hr : r < C.R := by omega
        have hinstr : C.code[start - 1]? = some (.assign r e next) := hcode.get
        obtain ⟨c, hrun, hc⟩ := runs_emitInstr_assign (H := C.H) (ω := C.ω)
          (entry := procEntry C.Q.procs) C.hw C.hF hFd hnext_lt hr
          hinv.mem_lt hinv.reg_lt hinv.even hinv.regs hinv.sp hb.2 he
        refine ⟨_, c + 4 * start + 2, stepRun_at C.hw1 hstart1 hstart_lt hinstr hpc hrun, ?_,
          ?_, hinv.pos, by simp,
          by simp only [Function.update_of_ne (by decide : regSP ≠ regPC), hinv.sp],
          ?_, ?_, ?_, ?_⟩
        · have hA : 4 * C.code.length + 9 ≤ simStepConst C.Q := by rw [C.simStepConst_eq]; omega
          have := SimCtx.cost_step1_le (x := e.size) hA h4A
          omega
        · intro a
          simp only [Function.update_of_ne (show 2 * a ≠ 2 * C.F * depth + 2 * r + 5 by
            have := two_mul_ne_frameOdd a C.F depth (r + 2); omega), hinv.even]
        · intro r' hr'
          by_cases hrr : r' = r
          · subst hrr; simp
          · simp only [Function.update_of_ne (show 2 * C.F * depth + 2 * r' + 5 ≠
              2 * C.F * depth + 2 * r + 5 by omega), Function.update_of_ne hrr, hinv.regs r' hr']
        · simp only [Function.update_of_ne (show 2 * C.F * depth + 1 ≠
            2 * C.F * depth + 2 * r + 5 by omega), hinv.lbl]
        · simp only [Function.update_of_ne (show 2 * C.F * depth + 3 ≠
            2 * C.F * depth + 2 * r + 5 by omega), hinv.off]
        · intro j hj
          have hlt : 2 * j + 1 < 2 * C.F * depth := by
            have : 2 * C.F * depth = 2 * (C.F * depth) := by ring
            omega
          simp only [Function.update_of_ne (show 2 * j + 1 ≠ 2 * C.F * depth + 2 * r + 5 by omega)]
    | store a e =>
      simp only [execD] at hex
      cases ha : a.eval C.w stQ with
      | none => simp [ha] at hex
      | some x =>
        cases he : e.eval C.w stQ with
        | none => simp [ha, he] at hex
        | some v =>
          simp only [ha, he, Option.some.injEq, Prod.mk.injEq] at hex
          rcases hex with ⟨rfl, rfl, rfl⟩
          simp only [stmtRegBound, Nat.max_le] at hb
          have hinstr : C.code[start - 1]? = some (.store a e next) := hcode.get
          obtain ⟨c, hrun, hc⟩ := runs_emitInstr_store (H := C.H) (ω := C.ω)
            (entry := procEntry C.Q.procs) C.hw C.hF hFd hnext_lt
            hinv.mem_lt hinv.reg_lt hinv.even hinv.regs hinv.sp hb.1 hb.2 ha he
          refine ⟨_, c + 4 * start + 2, stepRun_at C.hw1 hstart1 hstart_lt hinstr hpc hrun, ?_,
            ?_, hinv.pos, by simp,
            by simp only [Function.update_of_ne (by decide : regSP ≠ regPC), hinv.sp],
            ?_, ?_, ?_, ?_⟩
          · have hA : 4 * C.code.length + 8 ≤ simStepConst C.Q := by rw [C.simStepConst_eq]; omega
            have := SimCtx.cost_step1_le (x := a.size + e.size) hA h4A
            omega
          · intro a'
            by_cases hax : a' = x
            · subst hax; simp
            · simp only [Function.update_of_ne (show 2 * a' ≠ 2 * x by omega),
                Function.update_of_ne hax, hinv.even]
          · intro r' hr'
            have hne : 2 * C.F * depth + 2 * r' + 5 ≠ 2 * x := by
              have := two_mul_ne_frameOdd x C.F depth (r' + 2); omega
            simp only [Function.update_of_ne hne, hinv.regs r' hr']
          · have hne : 2 * C.F * depth + 1 ≠ 2 * x := by
              have := two_mul_ne_frameOdd x C.F depth 0; omega
            simp only [Function.update_of_ne hne, hinv.lbl]
          · have hne : 2 * C.F * depth + 3 ≠ 2 * x := by
              have := two_mul_ne_frameOdd x C.F depth 1; omega
            simp only [Function.update_of_ne hne, hinv.off]
          · intro j _
            simp only [Function.update_of_ne (show 2 * j + 1 ≠ 2 * x by omega)]
    | rand r =>
      simp only [execD, Option.some.injEq, Prod.mk.injEq] at hex
      rcases hex with ⟨rfl, rfl, rfl⟩
      have hr : r < C.R := by simp [stmtRegBound] at hb; omega
      have hinstr : C.code[start - 1]? = some (.rand r next) := hcode.get
      obtain ⟨k, hkQ, hkH⟩ := hinv.pos
      obtain ⟨regs', hrun, hpc', hsp'⟩ := runs_emitInstr_rand (H := C.H) (ω := C.ω)
        (entry := procEntry C.Q.procs) C.hw C.hF hFd hnext_lt hr hinv.sp hkH
      refine ⟨_, 12 + 4 * start + 2, stepRun_at C.hw1 hstart1 hstart_lt hinstr hpc hrun,
        by rw [C.simStepConst_eq]; omega,
        ?_, ⟨k + 1, by rw [hkQ]; ring, rfl⟩, hpc', hsp', ?_, ?_, ?_, ?_⟩
      · intro a
        simp only [Function.update_of_ne (show 2 * a ≠ 2 * C.F * depth + 2 * r + 5 by
          have := two_mul_ne_frameOdd a C.F depth (r + 2); omega), hinv.even]
      · intro r' hr'
        by_cases hrr : r' = r
        · subst hrr; simp [hkQ]
        · simp only [Function.update_of_ne (show 2 * C.F * depth + 2 * r' + 5 ≠
            2 * C.F * depth + 2 * r + 5 by omega), Function.update_of_ne hrr, hinv.regs r' hr']
      · simp only [Function.update_of_ne (show 2 * C.F * depth + 1 ≠
          2 * C.F * depth + 2 * r + 5 by omega), hinv.lbl]
      · simp only [Function.update_of_ne (show 2 * C.F * depth + 3 ≠
          2 * C.F * depth + 2 * r + 5 by omega), hinv.off]
      · intro j hj
        have hlt : 2 * j + 1 < 2 * C.F * depth := by
          have : 2 * C.F * depth = 2 * (C.F * depth) := by ring
          omega
        simp only [Function.update_of_ne (show 2 * j + 1 ≠ 2 * C.F * depth + 2 * r + 5 by omega)]
    | seq s₁ s₂ =>
      simp only [execD] at hex
      simp only [stmtRegBound, Nat.max_le] at hb
      set mid := start + stmtLen s₁
      have hmid1 : 1 ≤ mid := by omega
      have hmidM : mid ≤ C.code.length := by
        have hend := hcode.end_le (by simp only [compileStmt_length]; exact one_le_stmtLen (.seq s₁ s₂))
        have h2 := one_le_stmtLen s₂
        simp only [compileStmt_length, stmtLen] at hend
        omega
      have hcode1 : CodeAt C.code start (compileStmt start mid s₁) := hcode.left
      have hcode2 : CodeAt C.code mid (compileStmt mid next s₂) := by
        have hr := hcode.right
        simpa [compileStmt_length] using hr
      cases h1 : execD C.w C.Q (subBits (C.w + 1) C.w 1 C.ω) d fuel s₁ stQ with
      | none => simp [h1] at hex
      | some res₁ =>
        rcases res₁ with ⟨o₁, stQ1, c₁⟩
        cases o₁ with
        | returned v =>
          simp only [h1, Option.some.injEq, Prod.mk.injEq] at hex
          rcases hex with ⟨rfl, rfl, rfl⟩
          obtain ⟨stH1, cH1, hsr1, hcH1, hpost1⟩ :=
            ih h1 hdepth hcode1 hmid1 hmidM hb.1 hhead hinv hpc
          refine ⟨stH1, cH1, hsr1, le_trans hcH1 (Nat.mul_le_mul_left _ (by omega)), hpost1⟩
        | normal =>
          simp only [h1] at hex
          cases h2 : execD C.w C.Q (subBits (C.w + 1) C.w 1 C.ω) d fuel s₂ stQ1 with
          | none => simp [h2] at hex
          | some res₂ =>
            rcases res₂ with ⟨o₂, stQ2, c₂⟩
            simp only [h2, Option.some.injEq, Prod.mk.injEq] at hex
            rcases hex with ⟨rfl, rfl, rfl⟩
            have ⟨hm1, hr1, _⟩ := execD_lt_two_pow h1 hinv.mem_lt hinv.reg_lt
            obtain ⟨stH1, cH1, hsr1, hcH1, heven1, hpos1, hpc1, hsp1, hregs1, hlbl1, hoff1, hlow1⟩ :=
              ih h1 hdepth hcode1 hmid1 hmidM hb.1 hhead hinv hpc
            have hinv1 : SimInv C depth retLbl retOff stQ1 stH1 :=
              ⟨hm1, hr1, heven1, hregs1, hsp1, hlbl1, hoff1, hpos1⟩
            obtain ⟨stH2, cH2, hsr2, hcH2, hpost2⟩ :=
              ih h2 hdepth hcode2 hnext1 hnextM hb.2 hhead hinv1 hpc1
            refine ⟨stH2, cH1 + cH2, hsr1.trans hsr2, ?_, ?_⟩
            · have : simStepConst C.Q * (c₁ + c₂ + 1) =
                  simStepConst C.Q * c₁ + simStepConst C.Q * c₂ + simStepConst C.Q := by ring
              omega
            rcases hpost2 with ⟨heven2, hpos2, hrest2⟩
            refine ⟨heven2, hpos2, ?_⟩
            cases o₂ with
            | normal =>
              rcases hrest2 with ⟨hpc2, hsp2, hregs2, hlbl2, hoff2, hlow2⟩
              exact ⟨hpc2, hsp2, hregs2, hlbl2, hoff2,
                fun j hj => (hlow2 j hj).trans (hlow1 j hj)⟩
            | returned v =>
              cases depth with
              | zero => exact hrest2
              | succ depth' =>
                rcases hrest2 with ⟨hpc2, hsp2, hlow2⟩
                refine ⟨hpc2, hsp2, fun j hj => ?_⟩
                rw [hlow2 j hj]
                split_ifs with heq
                · rfl
                · exact hlow1 j hj
    | cond e s₁ s₂ =>
      simp only [execD] at hex
      simp only [stmtRegBound, Nat.max_le] at hb
      set l1 := start + 1
      set l2 := start + 1 + stmtLen s₁
      have hend := hcode.end_le (by simp only [compileStmt_length]; exact one_le_stmtLen (.cond e s₁ s₂))
      have hs1 := one_le_stmtLen s₁
      have hs2 := one_le_stmtLen s₂
      simp only [compileStmt_length, stmtLen] at hend
      have hl1M : l1 ≤ C.code.length := by omega
      have hl2M : l2 ≤ C.code.length := by omega
      have hcode_br : C.code[start - 1]? = some (.branch e l1 l2) := hcode.left.left.get
      have hcode1 : CodeAt C.code l1 (compileStmt l1 next s₁) := by
        simpa [l1] using hcode.left.right
      have hcode2 : CodeAt C.code l2 (compileStmt l2 next s₂) := by
        have hr := hcode.right
        simp only [List.length_append, List.length_singleton, compileStmt_length] at hr
        rwa [show start + (1 + stmtLen s₁) = l2 by omega] at hr
      cases he : e.eval C.w stQ with
      | none => simp [he] at hex
      | some v =>
        simp only [he] at hex
        cases hbr : execD C.w C.Q (subBits (C.w + 1) C.w 1 C.ω) d fuel (if v = 0 then s₂ else s₁) stQ with
        | none => simp [hbr] at hex
        | some res =>
          rcases res with ⟨o₁, stQ1, c₁⟩
          simp only [hbr, Option.some.injEq, Prod.mk.injEq] at hex
          rcases hex with ⟨rfl, rfl, rfl⟩
          obtain ⟨c, hrun, hc⟩ := runs_emitInstr_branch (H := C.H) (ω := C.ω)
            (entry := procEntry C.Q.procs) C.hw C.hF hFd
            (lt_of_le_of_lt hl1M C.hM) (lt_of_le_of_lt hl2M C.hM)
            hinv.mem_lt hinv.reg_lt hinv.even hinv.regs hinv.sp hb.1 he
          have hsr0 := stepRun_at C.hw1 hstart1 hstart_lt hcode_br hpc hrun
          have hA : 4 * C.code.length + 5 ≤ simStepConst C.Q := by rw [C.simStepConst_eq]; omega
          by_cases hv : v = 0
          · simp only [hv, ↓reduceIte] at hbr hsr0
            set stH1 : State := { stH with regs := Function.update stH.regs regPC l2 }
            have hinv1 : SimInv C depth retLbl retOff stQ stH1 :=
              ⟨hinv.mem_lt, hinv.reg_lt, hinv.even, hinv.regs,
                by simp only [stH1, Function.update_of_ne (by decide : regSP ≠ regPC), hinv.sp],
                hinv.lbl, hinv.off, hinv.pos⟩
            obtain ⟨stH2, cH2, hsr2, hcH2, hpost2⟩ :=
              ih hbr hdepth hcode2 hnext1 hnextM hb.2.2 hhead hinv1 (by simp [stH1])
            refine ⟨stH2, c + 4 * start + 2 + cH2, hsr0.trans hsr2, ?_, hpost2⟩
            have := SimCtx.cost_step2_le (x := e.size) (y := c₁) hA h4A
            omega
          · simp only [hv, ↓reduceIte] at hbr hsr0
            set stH1 : State := { stH with regs := Function.update stH.regs regPC l1 }
            have hinv1 : SimInv C depth retLbl retOff stQ stH1 :=
              ⟨hinv.mem_lt, hinv.reg_lt, hinv.even, hinv.regs,
                by simp only [stH1, Function.update_of_ne (by decide : regSP ≠ regPC), hinv.sp],
                hinv.lbl, hinv.off, hinv.pos⟩
            obtain ⟨stH2, cH2, hsr2, hcH2, hpost2⟩ :=
              ih hbr hdepth hcode1 hnext1 hnextM hb.2.1 hhead hinv1 (by simp [stH1])
            refine ⟨stH2, c + 4 * start + 2 + cH2, hsr0.trans hsr2, ?_, hpost2⟩
            have := SimCtx.cost_step2_le (x := e.size) (y := c₁) hA h4A
            omega
    | loop e body =>
      simp only [execD] at hex
      simp only [stmtRegBound, Nat.max_le] at hb
      set lb := start + 1
      have hend := hcode.end_le (by simp only [compileStmt_length]; exact one_le_stmtLen (.loop e body))
      have hsb := one_le_stmtLen body
      simp only [compileStmt_length, stmtLen] at hend
      have hlbM : lb ≤ C.code.length := by omega
      have hcode_br : C.code[start - 1]? = some (.branch e lb next) := hcode.left.get
      have hcode_body : CodeAt C.code lb (compileStmt lb start body) := by
        simpa [lb] using hcode.right
      cases he : e.eval C.w stQ with
      | none => simp [he] at hex
      | some v =>
        simp only [he] at hex
        obtain ⟨c, hrun, hc⟩ := runs_emitInstr_branch (H := C.H) (ω := C.ω)
          (entry := procEntry C.Q.procs) C.hw C.hF hFd
          (lt_of_le_of_lt hlbM C.hM) hnext_lt
          hinv.mem_lt hinv.reg_lt hinv.even hinv.regs hinv.sp hb.1 he
        have hsr0 := stepRun_at C.hw1 hstart1 hstart_lt hcode_br hpc hrun
        have hA : 4 * C.code.length + 5 ≤ simStepConst C.Q := by rw [C.simStepConst_eq]; omega
        by_cases hv : v = 0
        · simp only [hv, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hex hsr0
          rcases hex with ⟨rfl, rfl, rfl⟩
          refine ⟨_, c + 4 * start + 2, hsr0, ?_, hinv.even, hinv.pos, by simp,
            by simp only [Function.update_of_ne (by decide : regSP ≠ regPC), hinv.sp],
            hinv.regs, hinv.lbl, hinv.off, fun _ _ => rfl⟩
          have := SimCtx.cost_step1_le (x := e.size) hA h4A
          omega
        · simp only [hv, ↓reduceIte] at hex hsr0
          set stH1 : State := { stH with regs := Function.update stH.regs regPC lb }
          have hinv1 : SimInv C depth retLbl retOff stQ stH1 :=
            ⟨hinv.mem_lt, hinv.reg_lt, hinv.even, hinv.regs,
              by simp only [stH1, Function.update_of_ne (by decide : regSP ≠ regPC), hinv.sp],
              hinv.lbl, hinv.off, hinv.pos⟩
          cases hbody : execD C.w C.Q (subBits (C.w + 1) C.w 1 C.ω) d fuel body stQ with
          | none => simp [hbody] at hex
          | some res₁ =>
            rcases res₁ with ⟨o₁, stQ1, c₁⟩
            cases o₁ with
            | returned u =>
              simp only [hbody, Option.some.injEq, Prod.mk.injEq] at hex
              rcases hex with ⟨rfl, rfl, rfl⟩
              obtain ⟨stH2, cH2, hsr2, hcH2, hpost2⟩ :=
                ih hbody hdepth hcode_body hstart1 hstartM hb.2 hhead hinv1 (by simp [stH1])
              refine ⟨stH2, c + 4 * start + 2 + cH2, hsr0.trans hsr2, ?_, hpost2⟩
              have := SimCtx.cost_step2_le (x := e.size) (y := c₁) hA h4A
              omega
            | normal =>
              simp only [hbody] at hex
              cases hloop : execD C.w C.Q (subBits (C.w + 1) C.w 1 C.ω) d fuel (.loop e body) stQ1 with
              | none => simp [hloop] at hex
              | some res₂ =>
                rcases res₂ with ⟨o₂, stQ2, c₂⟩
                simp only [hloop, Option.some.injEq, Prod.mk.injEq] at hex
                rcases hex with ⟨rfl, rfl, rfl⟩
                have ⟨hm1, hr1, _⟩ := execD_lt_two_pow hbody hinv.mem_lt hinv.reg_lt
                obtain ⟨stH2, cH2, hsr2, hcH2, heven2, hpos2, hpc2, hsp2, hregs2, hlbl2, hoff2, hlow2⟩ :=
                  ih hbody hdepth hcode_body hstart1 hstartM hb.2 hhead hinv1 (by simp [stH1])
                have hinv2 : SimInv C depth retLbl retOff stQ1 stH2 :=
                  ⟨hm1, hr1, heven2, hregs2, hsp2, hlbl2, hoff2, hpos2⟩
                obtain ⟨stH3, cH3, hsr3, hcH3, hpost3⟩ :=
                  ih hloop hdepth hcode hnext1 hnextM
                    (by simp [stmtRegBound, hb.1, hb.2]) hhead hinv2 hpc2
                refine ⟨stH3, c + 4 * start + 2 + cH2 + cH3, (hsr0.trans hsr2).trans hsr3, ?_, ?_⟩
                · have := SimCtx.cost_step3_le (x := e.size) (y := c₁) (z := c₂) hA h4A
                  omega
                · rcases hpost3 with ⟨heven3, hpos3, hrest3⟩
                  refine ⟨heven3, hpos3, ?_⟩
                  cases o₂ with
                  | normal =>
                    rcases hrest3 with ⟨hpc3, hsp3, hregs3, hlbl3, hoff3, hlow3⟩
                    exact ⟨hpc3, hsp3, hregs3, hlbl3, hoff3,
                      fun j hj => (hlow3 j hj).trans (hlow2 j hj)⟩
                  | returned v =>
                    cases depth with
                    | zero => exact hrest3
                    | succ depth' =>
                      rcases hrest3 with ⟨hpc3, hsp3, hlow3⟩
                      refine ⟨hpc3, hsp3, fun j hj => ?_⟩
                      rw [hlow3 j hj]
                      split_ifs with heq
                      · rfl
                      · exact hlow2 j hj
    | call r f args =>
      simp only [execD] at hex
      cases d with
      | zero => simp at hex
      | succ d' =>
        cases hargs : evalArgs C.w stQ args with
        | none => simp [hargs] at hex
        | some vs =>
          cases hproc : C.Q.procs[f]? with
          | none => simp [hargs, hproc] at hex
          | some body =>
            simp only [hargs, hproc] at hex
            cases hbody : execD C.w C.Q (subBits (C.w + 1) C.w 1 C.ω) d' fuel body
                { stQ with regs := fun i => vs.getD i 0 } with
            | none => simp only [hbody] at hex; cases hex
            | some res =>
              rcases res with ⟨o₁, stQ1, c₁⟩
              simp only [hbody, Option.some.injEq, Prod.mk.injEq] at hex
              rcases hex with ⟨rfl, rfl, rfl⟩
              simp only [stmtRegBound, Nat.max_le] at hb
              have hr : r < C.R := by omega
              have hlen : args.length ≤ C.R := hb.2.1
              have hFd2 : 2 * C.F * (depth + 2) ≤ 2 ^ (C.w + 1) := C.two_mul_F_mul_le (by omega)
              have hendF : procEntry C.Q.procs f + stmtLen body ≤ C.code.length :=
                procEntry_add_stmtLen_le C.Q hproc
              have hentry_lt : procEntry C.Q.procs f < 2 ^ (C.w + 1) := by
                have hcode_eq : C.code.length = (compileProg C.Q).length := rfl
                exact lt_of_le_of_lt (by omega) C.hM
              have hinstr : C.code[start - 1]? = some (.call r f args next) := hcode.get
              -- Step 1: execute the call instruction
              obtain ⟨stH1, cCall, hrunCall, hcCall, hpos1, hsp1, hpc1, heven1, hlbl1, hoff1,
                  hregs1, hlow1⟩ :=
                runs_emitInstr_call (H := C.H) (ω := C.ω) (entry := procEntry C.Q.procs)
                  C.hw C.hF hFd2 hnext_lt hentry_lt hr hlen
                  hinv.mem_lt hinv.reg_lt hinv.even hinv.regs hinv.sp hb.2.2 hargs
              have hsrCall := stepRun_at C.hw1 hstart1 hstart_lt hinstr hpc hrunCall
              -- Step 2: simulate callee body at depth + 1
              have hcodeP := codeAt_compileProg C.Q hproc
              have hcodeBody : CodeAt C.code (procEntry C.Q.procs f)
                  (compileStmt (procEntry C.Q.procs f) (procEntry C.Q.procs f + stmtLen body) body) :=
                hcodeP.left
              have hvs_lt := evalArgs_lt_two_pow hinv.mem_lt hinv.reg_lt hargs
              have hhead1 : FrameHead C.R (depth + 1) next (2 * r + 5) :=
                ⟨by omega, r, hr, rfl⟩
              have hinv1 : SimInv C (depth + 1) next (2 * r + 5)
                  { stQ with regs := fun i => vs.getD i 0 } stH1 :=
                ⟨hinv.mem_lt, getD_lt_two_pow hvs_lt, heven1, hregs1, hsp1, hlbl1, hoff1,
                  by obtain ⟨k, hkQ, hkH⟩ := hinv.pos; exact ⟨k, hkQ, by rw [hpos1]; exact hkH⟩⟩
              obtain ⟨stH2, cH2, hsrBody, hcH2, heven2, hpos2, hrest2⟩ :=
                ih hbody (by omega) hcodeBody (by have := one_le_procEntry C.Q.procs f; omega)
                  hendF (stmtRegBound_le_progRegBound hproc) hhead1 hinv1 hpc1
              -- Helper to reconstruct caller's normal postcondition from callee return
              have finish : ∀ (u : ℕ) (stH3 : State),
                  (∀ a, stH3.mem (2 * a) = stQ1.mem a) →
                  (∃ k', stQ1.pos = k' * C.w ∧ stH3.pos = k' * (C.w + 1)) →
                  stH3.regs regPC = next →
                  stH3.regs regSP = 2 * C.F * depth →
                  (∀ j < C.F * (depth + 1), stH3.mem (2 * j + 1) =
                    if 2 * j + 1 = 2 * C.F * depth + (2 * r + 5) then u else stH1.mem (2 * j + 1)) →
                  SimPost C depth retLbl retOff next stH .normal
                    { stQ1 with regs := Function.update stQ.regs r u } stH3 := by
                intro u stH3 hev3 hpos3 hpc3 hsp3 hlow3
                have hFmul : C.F * (depth + 1) = C.F * depth + C.F := by ring
                have hFdef : C.F = C.R + 2 := rfl
                refine ⟨hev3, hpos3, hpc3, hsp3, ?_, ?_, ?_, ?_⟩
                · intro r' hr'
                  have hj : C.F * depth + r' + 2 < C.F * (depth + 1) := by omega
                  have hidx : 2 * (C.F * depth + r' + 2) + 1 = 2 * C.F * depth + 2 * r' + 5 := by ring
                  have h3 := hlow3 _ hj
                  rw [hidx] at h3
                  rw [h3]
                  by_cases hrr : r' = r
                  · subst hrr
                    simp only [Function.update_self]
                    rw [ite_eq_left (by omega)]
                  · have hne : 2 * C.F * depth + 2 * r' + 5 ≠ 2 * C.F * depth + (2 * r + 5) := by omega
                    simp only [hne, ↓reduceIte, Function.update_of_ne hrr]
                    have hl1 := hlow1 _ hj
                    rw [hidx] at hl1
                    rw [hl1]
                    exact hinv.regs r' hr'
                · have hj : C.F * depth < C.F * (depth + 1) := by omega
                  have hidx : 2 * (C.F * depth) + 1 = 2 * C.F * depth + 1 := by ring
                  have h3 := hlow3 _ hj
                  rw [hidx] at h3
                  have hne : 2 * C.F * depth + 1 ≠ 2 * C.F * depth + (2 * r + 5) := by omega
                  rw [h3, ite_eq_right hne]
                  have hl1 := hlow1 _ hj
                  rw [hidx] at hl1
                  rw [hl1, hinv.lbl]
                · have hj : C.F * depth + 1 < C.F * (depth + 1) := by omega
                  have hidx : 2 * (C.F * depth + 1) + 1 = 2 * C.F * depth + 3 := by ring
                  have h3 := hlow3 _ hj
                  rw [hidx] at h3
                  have hne : 2 * C.F * depth + 3 ≠ 2 * C.F * depth + (2 * r + 5) := by omega
                  rw [h3, ite_eq_right hne]
                  have hl1 := hlow1 _ hj
                  rw [hidx] at hl1
                  rw [hl1, hinv.off]
                · intro j hj
                  have hj' : j < C.F * (depth + 1) := by omega
                  have hlt : 2 * j + 1 < 2 * C.F * depth := by
                    have : 2 * C.F * depth = 2 * (C.F * depth) := by ring
                    omega
                  have hne : 2 * j + 1 ≠ 2 * C.F * depth + (2 * r + 5) := by omega
                  rw [hlow3 j hj', ite_eq_right hne, hlow1 j hj']
              cases o₁ with
              | returned u =>
                rcases hrest2 with ⟨hpc2, hsp2, hlow2⟩
                refine ⟨stH2, cCall + 4 * start + 2 + cH2, hsrCall.trans hsrBody, ?_,
                  finish u stH2 heven2 hpos2 hpc2 hsp2 hlow2⟩
                have hA : 4 * C.code.length + 6 * C.R + 28 ≤ simStepConst C.Q := by
                  rw [C.simStepConst_eq]; omega
                have := SimCtx.cost_step2_le (x := argsSize args) (y := c₁) hA h4A
                have hReq : progRegBound C.Q = C.R := rfl
                omega
              | normal =>
                rcases hrest2 with ⟨hpc2, hsp2, hregs2, hlbl2, hoff2, hlow2⟩
                have ⟨hm2, hr2, _⟩ := execD_lt_two_pow hbody hinv.mem_lt (getD_lt_two_pow hvs_lt)
                have hinv2 : SimInv C (depth + 1) next (2 * r + 5) stQ1 stH2 :=
                  ⟨hm2, hr2, heven2, hregs2, hsp2, hlbl2, hoff2, hpos2⟩
                have hcodeRet : C.code[procEntry C.Q.procs f + stmtLen body - 1]? =
                    some (.ret (.const 0)) := by
                  have hr := hcodeP.right
                  simp only [compileStmt_length] at hr
                  exact hr.get
                obtain ⟨stH3, cRet, hsrRet, hcRet, heven3, hpos3, hpc3, hsp3, hlow3⟩ :=
                  stepRun_ret_const_zero C (by omega)
                    (by have := one_le_procEntry C.Q.procs f; omega) hendF hcodeRet hhead1 hinv2 hpc2
                refine ⟨stH3, cCall + 4 * start + 2 + cH2 + cRet,
                  (hsrCall.trans hsrBody).trans hsrRet, ?_,
                  finish 0 stH3 heven3 hpos3 hpc3 hsp3 ?_⟩
                · have hA : 8 * C.code.length + 6 * C.R + 63 ≤ simStepConst C.Q := by
                    rw [C.simStepConst_eq]; omega
                  have := SimCtx.cost_step2_le (x := argsSize args) (y := c₁) hA h4A
                  have hReq : progRegBound C.Q = C.R := rfl
                  omega
                · intro j hj
                  rw [hlow3 j hj]
                  split_ifs with heq
                  · rfl
                  · exact hlow2 j hj
    | ret e =>
      simp only [execD] at hex
      cases he : e.eval C.w stQ with
      | none => simp [he] at hex
      | some v =>
        simp only [he, Option.some.injEq, Prod.mk.injEq] at hex
        rcases hex with ⟨rfl, rfl, rfl⟩
        have hinstr : C.code[start - 1]? = some (.ret e) := hcode.get
        have hA : 4 * C.code.length + 31 ≤ simStepConst C.Q := by rw [C.simStepConst_eq]; omega
        cases depth with
        | zero =>
          have hret0 : retLbl = 0 := hhead
          obtain ⟨stH', c, hrun, hc, hmem', hpos', hpc', hval'⟩ :=
            runs_emitInstr_ret_zero (H := C.H) (ω := C.ω) (entry := procEntry C.Q.procs)
              C.hw C.hF hinv.mem_lt hinv.reg_lt hinv.even
              (by simpa using hinv.regs) (by simpa using hinv.sp)
              (by simpa [hret0] using hinv.lbl) hb he
          refine ⟨stH', c + 4 * start + 2, stepRun_at C.hw1 hstart1 hstart_lt hinstr hpc hrun, ?_,
            ?_, ?_, hpc', hval'⟩
          · have := SimCtx.cost_step1_le (x := e.size) hA h4A
            omega
          · intro a; rw [hmem']; exact hinv.even a
          · obtain ⟨k, hkQ, hkH⟩ := hinv.pos; exact ⟨k, hkQ, by rw [hpos']; exact hkH⟩
        | succ depth' =>
          obtain ⟨hretLbl, retReg, hretReg, hretOff⟩ := hhead
          obtain ⟨stH', c, hrun, hc, hpos', hpc', hsp', hmem'⟩ :=
            runs_emitInstr_ret_succ (H := C.H) (ω := C.ω) (entry := procEntry C.Q.procs)
              C.hw C.hF (C.two_mul_F_mul_le (by omega)) hretLbl hretReg
              hinv.mem_lt hinv.reg_lt hinv.even hinv.regs hinv.sp hinv.lbl
              (hretOff ▸ hinv.off) hb he
          refine ⟨stH', c + 4 * start + 2, stepRun_at C.hw1 hstart1 hstart_lt hinstr hpc hrun, ?_,
            ?_, ?_, hpc', hsp', ?_⟩
          · have := SimCtx.cost_step1_le (x := e.size) hA h4A
            omega
          · intro a
            rw [hmem', Function.update_of_ne]
            · exact hinv.even a
            · have := two_mul_ne_frameOdd a C.F depth' (retReg + 2); omega
          · obtain ⟨k, hkQ, hkH⟩ := hinv.pos; exact ⟨k, hkQ, by rw [hpos']; exact hkH⟩
          · intro j _
            rw [hmem', hretOff]
            split_ifs with heq
            · simp [heq]
            · simp [Function.update_of_ne heq]

end WordRAM.Derec
