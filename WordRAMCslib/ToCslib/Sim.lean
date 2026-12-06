module

public import WordRAMCslib.ToCslib.Compiler
public import WordRAMCslib.Prob.DrivenExec
public import WordRAM.Contract
public import CslibFrontier.Computability.WordRAM.ListOutput
import WordRAMCslib.Prob.DrivenExecRuns
import WordRAM.Entry

/-!
# Forward simulation from `WordRAM` to `Cslib.WordRAM`

Connects deterministic `Cslib.WordRAM.Exec` with `DrivenExec`, defines the monotone register
preservation predicate `Below` and state relation `Rel` (bundling the read-only control registers
and word-boundedness), and proves forward simulation for expressions, call arguments, statements,
and whole programs uniformly for both `CompileMode.det` and `CompileMode.rand`
(`compileProgramCode_correct`).
-/

@[expose] public section

namespace WordRAMCslib.ToCslib

open WordRAM
open Cslib.WordRAM (Data Exec Cond Op Code Fits)

/-! ## Lifting between `Exec` and `DrivenExec` -/

/-- Lift a deterministic `Exec` run to `DrivenExec` without consuming random bits. -/
theorem drivenExec_of_exec {B : Cslib.WordRAM.Basis} {r w q n : ℕ} {ω : ℕ → Bool}
    {c : Code B r} {x y : Data r} (h : Exec w c x y n) :
    DrivenExec w ω c (x, q) (y, q) n := by
  induction h with
  | op ho => exact .op ho
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | branch_pos hc _ ih => exact .branch_pos hc ih
  | branch_neg hc _ ih => exact .branch_neg hc ih
  | loop_exit hc => exact .loop_exit hc
  | loop_iter hc _ _ ihb ihl => exact .loop_iter hc ihb ihl

/-- Project a `DrivenExec` run of `rand`-free code back to deterministic `Exec`. -/
theorem drivenExec_to_exec {B : Cslib.WordRAM.Basis} {r w n : ℕ} {ω : ℕ → Bool}
    {c : Code B r} (hc : c.IsRandFree) {p₁ p₂ : Data r × ℕ}
    (h : DrivenExec w ω c p₁ p₂ n) : Exec w c p₁.1 p₂.1 n := by
  induction h with
  | op ho => exact .op ho
  | rand => exact hc.elim
  | seq _ _ ih₁ ih₂ => exact .seq (ih₁ hc.1) (ih₂ hc.2)
  | branch_pos h' _ ih => exact .branch_pos h' (ih hc.1)
  | branch_neg h' _ ih => exact .branch_neg h' (ih hc.2)
  | loop_exit h' => exact .loop_exit h'
  | loop_iter h' _ _ ihb ihl => exact .loop_iter h' (ihb hc) (ihl hc)

/-- Every `DrivenExec` derivation takes at least one instruction. -/
theorem drivenExec_pos {B : Cslib.WordRAM.Basis} {r w n : ℕ} {ω : ℕ → Bool} {c : Code B r}
    {p q : Data r × ℕ} (h : DrivenExec w ω c p q n) : 1 ≤ n := by
  induction h <;> omega

/-! ## Monotone register preservation and state relation -/

/-- Constant slowdown factor per `WordRAM` step of program `P`. -/
def stepFactor (P : Program) : ℕ := progBound P + 9

private theorem ten_le_stepFactor (P : Program) : 10 ≤ stepFactor P := by
  have := two_le_progBound P
  unfold stepFactor
  omega

/-- Random-bit tape seen by the source `WordRAM` program for each compilation mode. -/
def modeBits (mode : CompileMode) (w : ℕ) (ω' : ℕ → Bool) : ℕ → Bool :=
  match mode with
  | .det => fun _ => false
  | .rand => WordRAM.subBits (w + 1) w 0 ω'

/-- Bit-tape position in `DrivenExec` after `m` source `rand` instructions. -/
def modePos (mode : CompileMode) (w m : ℕ) : ℕ :=
  match mode with
  | .det => 0
  | .rand => m * (w + 1)

@[simp]
theorem modePos_zero (mode : CompileMode) (w : ℕ) : modePos mode w 0 = 0 := by
  cases mode <;> simp [modePos]

/-- `Below k d d'` means `d'` agrees with `d` on every register index strictly below `k`. -/
def Below {r : ℕ} (k : ℕ) (d d' : Data r) : Prop :=
  ∀ reg : Fin r, reg.val < k → d'.regs reg = d.regs reg

theorem Below.refl {r k : ℕ} (d : Data r) : Below k d d := fun _ _ => rfl

theorem Below.trans {r k : ℕ} {d₁ d₂ d₃ : Data r} (h₁ : Below k d₁ d₂) (h₂ : Below k d₂ d₃) :
    Below k d₁ d₃ :=
  fun reg h => (h₂ reg h).trans (h₁ reg h)

theorem Below.mono {r k₁ k₂ : ℕ} {d d' : Data r} (h : Below k₂ d d') (hle : k₁ ≤ k₂) :
    Below k₁ d d' :=
  fun reg hr => h reg (lt_of_lt_of_le hr hle)

theorem Below.set {r k : ℕ} (d : Data r) {i : Fin r} (v : ℕ) (h : k ≤ i.val) :
    Below k d (d.set i v) :=
  fun _ hr => regs_set_ne _ _ _ _ (by omega)

/-- Read-only control registers (`regZero`, `regOne`, and in `rand` mode `regBound`, `regMask`). -/
structure ConstRegs (mode : CompileMode) (w : ℕ) (P : Program) (d : Data (numRegs P)) : Prop where
  /-- `regZero` holds `0`. -/
  zero : d.regs (regZero P) = 0
  /-- `regOne` holds `1`. -/
  one : d.regs (regOne P) = 1
  /-- In randomized mode, `regBound` holds `2 ^ w`. -/
  bound : mode = .rand → d.regs (regBound P) = 2 ^ w
  /-- In randomized mode, `regMask` holds `2 ^ w - 1`. -/
  mask : mode = .rand → d.regs (regMask P) = 2 ^ w - 1

theorem ConstRegs.of_below {mode : CompileMode} {w : ℕ} {P : Program} {d d' : Data (numRegs P)}
    (hc : ConstRegs mode w P d) (h : Below 4 d d') : ConstRegs mode w P d' :=
  ⟨by rw [h _ (by simp), hc.zero],
   by rw [h _ (by simp), hc.one],
   fun hm => by rw [h _ (by simp), hc.bound hm],
   fun hm => by rw [h _ (by simp), hc.mask hm]⟩

/-- Simulation invariant relating `WordRAM` state `(st, o)` in procedure `f` to `Cslib` state
`d`. -/
structure Rel (mode : CompileMode) (w : ℕ) (P : Program) (f : ℕ) (st : WordRAM.State)
    (o : WordRAM.Outcome) (d : Data (numRegs P)) : Prop where
  /-- Fixed control registers hold their expected values. -/
  const : ConstRegs mode w P d
  /-- Every source memory cell and register is a `w`-bit word. -/
  bd : StateBounded w st
  /-- The outcome return value is a `w`-bit word. -/
  valLt : o.value < 2 ^ w
  /-- `regRetFlag` is `0` for `.normal` and `1` for `.returned _`. -/
  retFlag : d.regs (regRetFlag P) = match o with | .normal => 0 | .returned _ => 1
  /-- `regRetVal` holds `o.value`. -/
  retVal : d.regs (regRetVal P) = o.value
  /-- Memory cell `a + 1` mirrors source memory cell `a`. -/
  mem : ∀ a, d.mem (a + 1) = st.mem a
  /-- Procedure `f`'s register block mirrors `st.regs` up to `progBound P`. -/
  regs : ∀ r < progBound P, d.regs (procReg P f r) = st.regs r

theorem Rel.of_below {mode : CompileMode} {w : ℕ} {P : Program} {f : ℕ} {st : WordRAM.State}
    {o : WordRAM.Outcome} {d d' : Data (numRegs P)} (hf : f < procCount P)
    (hrel : Rel mode w P f st o d) (hmem : d'.mem = d.mem) (hb : Below (tempBase P) d d') :
    Rel mode w P f st o d' :=
  ⟨hrel.const.of_below (hb.mono (by unfold tempBase retBase; omega)),
   hrel.bd,
   hrel.valLt,
   by rw [hb _ (by simp [tempBase]), hrel.retFlag],
   by rw [hb _ (by simp [tempBase]), hrel.retVal],
   fun a => by rw [hmem, hrel.mem a],
   fun r hr => by
     rw [hb _ (lt_trans (procReg_lt_retBase P hf hr) (by unfold tempBase; omega)),
       hrel.regs r hr]⟩

theorem Rel.set_other {mode : CompileMode} {w : ℕ} {P : Program} {f g i v : ℕ}
    {st : WordRAM.State} {o : WordRAM.Outcome} {d : Data (numRegs P)} (hfg : f < g)
    (hg : g < procCount P) (hi : i < progBound P) (hrel : Rel mode w P f st o d) :
    Rel mode w P f st o (d.set (procReg P g i) v) := by
  have hpi := procReg_val P hg hi
  have hlt := procReg_lt_retBase P hg hi
  exact ⟨hrel.const.of_below (Below.set d v (by unfold procBase at hpi; omega)),
    hrel.bd,
    hrel.valLt,
    by rw [regs_set_ne _ _ _ _ (by simp; omega), hrel.retFlag],
    by rw [regs_set_ne _ _ _ _ (by simp; omega), hrel.retVal],
    hrel.mem,
    fun r hr => by
      have := lt_of_lt_of_le (procReg_lt_next P (lt_trans hfg hg) hr) (procBase_mono P hfg)
      rw [regs_set_ne _ _ _ _ (by omega), hrel.regs r hr]⟩

theorem Rel.set_proc {mode : CompileMode} {w : ℕ} {P : Program} {f r v p' : ℕ}
    {st : WordRAM.State} {o : WordRAM.Outcome} {d : Data (numRegs P)} (hf : f < procCount P)
    (hr : r < progBound P) (hv : v < 2 ^ w) (hrel : Rel mode w P f st o d) :
    let d' := d.set (procReg P f r) v
    Rel mode w P f { st with regs := Function.update st.regs r v, pos := p' } o d' ∧
      Below (procBase P f) d d' := by
  have hpr := procReg_val P hf hr
  have hlt := procReg_lt_retBase P hf hr
  refine ⟨⟨hrel.const.of_below (Below.set d v (by unfold procBase at hpr; omega)),
    ⟨hrel.bd.1, update_lt_two_pow hrel.bd.2 hv⟩,
    hrel.valLt,
    by rw [regs_set_ne _ _ _ _ (by simp; omega), hrel.retFlag],
    by rw [regs_set_ne _ _ _ _ (by simp; omega), hrel.retVal],
    hrel.mem,
    fun i hi => ?_⟩,
    Below.set d v (by omega)⟩
  by_cases hir : i = r
  · subst hir
    simp
  · rw [regs_set_ne _ _ _ _ (by rw [procReg_val P hf hi, hpr]; omega), hrel.regs i hi]
    simp [Function.update_of_ne hir]

/-! ## Primitive execution helpers and program initialization -/

/-- `codeNop P` preserves the state in `1` instruction. -/
theorem exec_codeNop (P : Program) (w : ℕ) (d : Data (numRegs P)) :
    Exec w (codeNop P) d d 1 := by
  have heq : d.set (regZero P) (d.regs (regZero P)) = d := by ext i <;> simp [Data.set]
  simpa [codeNop, heq] using
    (Exec.copy (B := .standard) (w := w) (x := d) (d := regZero P) (s := regZero P))

private theorem exec_bin_val {r w : ℕ} {f : Cslib.WordRAM.BinOp} {d i j : Fin r} {x : Data r}
    {v : ℕ} (hv : f.eval (x.regs i) (x.regs j) = v) (hfit : Fits w v) :
    Exec w (.op (.bin f d i j)) x (x.set d v) 1 := by
  have h := Exec.bin (w := w) (x := x) (f := f) (d := d) (i := i) (j := j) (hv.symm ▸ hfit)
  rwa [hv] at h

/-- Execution of `compileBinCore P op t` on operands in `tempReg P t` and `tempReg P (t + 1)`. -/
theorem exec_compileBinCore {P : Program} {w t x y : ℕ} {op : WordRAM.BinOp}
    {d : Data (numRegs P)} (hx : d.regs (tempReg P t) = x)
    (hy : d.regs (tempReg P (t + 1)) = y) (hfit : Fits (w + 1) (op.eval x y)) :
    ∃ n ≤ 3, Exec (w + 1) (compileBinCore P op t) d (d.set (tempReg P t) (op.eval x y)) n := by
  unfold compileBinCore
  cases hcop : toCslibBinOp op with
  | some cop =>
    exact ⟨1, by omega, exec_bin_val (by rw [hx, hy, toCslibBinOp_eval hcop]) hfit⟩
  | none =>
    cases op <;> simp [toCslibBinOp] at hcop <;> (simp only [WordRAM.BinOp.eval]; split_ifs with h)
    · exact ⟨2, by omega, .branch_pos (by simp [Cond.holds_lt, hx, hy, h])
        (Exec.const (Cslib.WordRAM.fits_one (Nat.succ_ne_zero w)))⟩
    · exact ⟨3, le_rfl, .branch_neg (by simp [Cond.holds_lt, hx, hy, h])
        (Exec.const (Cslib.WordRAM.fits_zero (w + 1)))⟩
    · exact ⟨2, by omega, .branch_pos (by simp [Cond.holds_eq, hx, hy, h])
        (Exec.const (Cslib.WordRAM.fits_one (Nat.succ_ne_zero w)))⟩
    · exact ⟨3, le_rfl, .branch_neg (by simp [Cond.holds_eq, hx, hy, h])
        (Exec.const (Cslib.WordRAM.fits_zero (w + 1)))⟩

private theorem exec_maybeCheck {mode : CompileMode} {P : Program} {w : ℕ} {r : Fin (numRegs P)}
    {d : Data (numRegs P)} (hbd : mode = .rand → d.regs (regBound P) = 2 ^ w)
    (hlt : d.regs r < 2 ^ w) : ∃ n ≤ 2, Exec (w + 1) (maybeCheck mode P r) d d n := by
  cases mode with
  | det => exact ⟨1, by omega, exec_codeNop P (w + 1) d⟩
  | rand =>
    exact ⟨2, le_rfl,
      .branch_pos (by simp [Cond.holds_lt, hbd rfl, hlt]) (exec_codeNop P (w + 1) d)⟩

/-- Setting `tempReg P 0 := 1` takes `1` step and preserves `Rel` and registers below
`tempBase P`. -/
theorem exec_temp0_one {mode : CompileMode} {P : Program} {w f : ℕ} {st : WordRAM.State}
    {o : WordRAM.Outcome} {d : Data (numRegs P)} (hf : f < procCount P)
    (hrel : Rel mode w P f st o d) :
    let d0 := d.set (tempReg P 0) 1
    Exec (B := .standard) (w + 1) (.op (.const (tempReg P 0) 1)) d d0 1 ∧
      Rel mode w P f st o d0 ∧ Below (tempBase P) d d0 := by
  have hB2 := two_le_progBound P
  have hfr : Below (tempBase P) d (d.set (tempReg P 0) 1) :=
    Below.set d 1 (by rw [tempReg_val P (by omega)]; omega)
  exact ⟨Exec.const (Cslib.WordRAM.fits_one (Nat.succ_ne_zero w)),
    hrel.of_below (d' := _) hf rfl hfr, hfr⟩

/-- Execution of the program prologue followed by loading `input.length` into `procReg P 0 0`. -/
theorem exec_programInit (mode : CompileMode) (P : Program) (w : ℕ) (input : List ℕ)
    (hwords : ∀ v ∈ input, v < 2 ^ w) :
    ∃ d2 n, n ≤ 6 ∧
      Exec (w + 1) (.seq (prologue mode P) (.op (.load (procReg P 0 0) (regZero P))))
        (.init input) d2 n ∧
      d2.regs (procReg P 0 0) = input.length ∧
      (mode = .rand → d2.regs (regBound P) = 2 ^ w) ∧
      (input.length < 2 ^ w →
        Rel mode w P 0 (startState [input.length] (initMem input) 0) .normal d2) := by
  set d := Data.init (r := numRegs P) input
  have hpro : ∃ d1 n, n ≤ 5 ∧ Exec (w + 1) (prologue mode P) d d1 n ∧ d1.mem = d.mem ∧
      ConstRegs mode w P d1 ∧ (∀ reg : Fin (numRegs P), 4 ≤ reg.val → d1.regs reg = 0) := by
    cases mode with
    | det =>
      exact ⟨d.set (regOne P) 1, 1, by omega,
        Exec.const (Cslib.WordRAM.fits_one (Nat.succ_ne_zero w)), rfl,
        ⟨by rw [regs_set_ne _ _ _ _ (by simp)]; rfl, by simp,
         (fun h => nomatch h), (fun h => nomatch h)⟩,
        fun _ h4 => by rw [regs_set_ne _ _ _ _ (by simp; omega)]; rfl⟩
    | rand =>
      have h2pos := Nat.two_pow_pos w
      set d1 := d.set (regOne P) 1
      set d2 := d1.set (regBound P) (w + 1)
      set d3 := d2.set (regBound P) w
      set d4 := d3.set (regBound P) (2 ^ w)
      set d5 := d4.set (regMask P) (2 ^ w - 1)
      exact ⟨d5, 5, le_rfl,
        .seq (Exec.const (Cslib.WordRAM.fits_one (Nat.succ_ne_zero w)))
          (.seq Exec.width
            (.seq (exec_bin_val (by simp [Data.set, Fin.ext_iff, Cslib.WordRAM.BinOp.eval])
                (Fits.of_le (Cslib.WordRAM.fits_self (w + 1)) (Nat.le_succ w)))
              (.seq (exec_bin_val
                  (by simp [Data.set, Fin.ext_iff, Cslib.WordRAM.BinOp.eval, Nat.shiftLeft_eq])
                  (by change 2 ^ w < 2 ^ (w + 1); rw [pow_succ]; omega))
                (exec_bin_val (by simp [Data.set, Fin.ext_iff, Cslib.WordRAM.BinOp.eval])
                  (by change 2 ^ w - 1 < 2 ^ (w + 1); rw [pow_succ]; omega))))),
        rfl,
        ⟨by simp [d5, d4, d3, d2, d1, Data.set, Fin.ext_iff]; rfl,
         by simp [d5, d4, d3, d2, d1, Data.set, Fin.ext_iff],
         fun _ => by simp [d5, d4, Data.set, Fin.ext_iff],
         fun _ => by simp [d5]⟩,
        fun reg h4 => by
          simp [d5, d4, d3, d2, d1, Data.set, Fin.ext_iff,
            show reg.val ≠ 1 by omega, show reg.val ≠ 2 by omega, show reg.val ≠ 3 by omega]
          rfl⟩
  obtain ⟨d1, n0, hn0, hex0, hmem1, hconst1, hzero1⟩ := hpro
  have h0c : 0 < procCount P := Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 _)
  have h0_lt : 0 < progBound P := by have := two_le_progBound P; omega
  have hp0 := procReg_val P h0c h0_lt
  have hlt0 := procReg_lt_retBase P h0c h0_lt
  set d2 := d1.set (procReg P 0 0) input.length
  have hc2 : ConstRegs mode w P d2 :=
    hconst1.of_below (Below.set d1 _ (by unfold procBase at hp0; omega))
  exact ⟨d2, n0 + 1, by omega,
    .seq hex0 (by
      simpa [d2, hconst1.zero, hmem1, d] using
        (Exec.load (B := .standard) (w := w + 1) (x := d1) (d := procReg P 0 0) (a := regZero P))),
    by simp [d2],
    hc2.bound,
    fun hlen_lt => ⟨hc2,
      ⟨getD_lt_two_pow hwords, getD_lt_two_pow fun _ h => List.mem_singleton.mp h ▸ hlen_lt⟩,
      Nat.two_pow_pos w,
      by rw [regs_set_ne _ _ _ _ (by simp; omega), hzero1 _ (by simp [retBase])],
      by rw [regs_set_ne _ _ _ _ (by simp; omega), hzero1 _ (by simp [retBase]; omega)]; rfl,
      fun _ => by simp [d2, hmem1, d, startState, initMem],
      fun r hr => by
        cases r with
        | zero => simp [d2, startState]
        | succ r =>
          have hpr := procReg_val P h0c hr
          rw [regs_set_ne _ _ _ _ (by omega), hzero1 _ (by unfold procBase at hpr; omega)]
          simp [startState]⟩⟩

/-! ## Forward simulation for expressions, call arguments, statements, and programs -/

/-- Forward simulation of `compileExpr mode P f e t`. -/
theorem compileExpr_correct {mode : CompileMode} {P : Program} {f w : ℕ} {e : Expr} {t v : ℕ}
    {st : WordRAM.State} {o : WordRAM.Outcome} {d : Data (numRegs P)} (hf : f < procCount P)
    (hb : t + exprBound e ≤ progBound P) (hrel : Rel mode w P f st o d)
    (heval : e.eval w st = some v) :
    ∃ d' n, Exec (w + 1) (compileExpr mode P f e t) d d' n ∧ n ≤ 5 * e.size ∧
      d'.regs (tempReg P t) = v ∧ d'.mem = d.mem ∧ Below (tempBase P + t) d d' := by
  induction e generalizing t v d with
  | const k =>
    simp only [Expr.eval] at heval
    split_ifs at heval with hk
    cases heval
    have ht_lt : t < progBound P := by simp only [exprBound] at hb; omega
    have hfr : Below (tempBase P + t) d (d.set (tempReg P t) k) :=
      Below.set d k (by rw [tempReg_val P ht_lt])
    have ⟨nc, hnc, hchk⟩ := exec_maybeCheck (mode := mode) (w := w) (r := tempReg P t)
      (d := d.set (tempReg P t) k)
      (fun hm => by rw [hfr _ (by unfold tempBase retBase; simp; omega), hrel.const.bound hm])
      (by simpa using hk)
    exact ⟨_, 1 + nc, .seq (Exec.const (fits_succ_of_lt hk)) hchk, by simp [Expr.size]; omega,
      by simp, rfl, hfr⟩
  | reg r =>
    simp only [Expr.eval, Option.some.injEq] at heval
    subst heval
    simp only [exprBound] at hb
    exact ⟨_, 1, Exec.copy, by simp [Expr.size], by simp [hrel.regs r (by omega)], rfl,
      Below.set d _ (by rw [tempReg_val P (by omega)])⟩
  | load a ih =>
    cases ha : a.eval w st <;> simp [Expr.eval, ha] at heval
    rename_i x
    subst heval
    simp only [exprBound, Expr.size] at hb ⊢
    have ha1 := one_le_exprBound a
    have ht_lt : t < progBound P := by omega
    obtain ⟨d1, n1, hex1, hn1, hval1, hmem1, hfr1⟩ := ih (t := t) (by omega) hrel ha
    have hrel1 := hrel.of_below hf hmem1 (hfr1.mono (by omega))
    have hex2 := exec_bin_val (w := w + 1) (f := .add) (d := tempReg P t) (i := tempReg P t)
      (j := regOne P) (x := d1) (v := x + 1)
      (by simp [Cslib.WordRAM.BinOp.eval, hval1, hrel1.const.one])
      (fits_succ_add_one (Expr.eval_lt hrel.bd.2 hrel.bd.1 ha))
    set d2 := d1.set (tempReg P t) (x + 1)
    exact ⟨d2.set (tempReg P t) (d2.mem (d2.regs (tempReg P t))), n1 + 2,
      .seq hex1 (.seq hex2 Exec.load), by omega, by simp [d2, hmem1, hrel.mem],
      by simp [d2, hmem1],
      hfr1.trans ((Below.set d1 _ (by rw [tempReg_val P ht_lt])).trans
        (Below.set d2 _ (by rw [tempReg_val P ht_lt])))⟩
  | bin op a b iha ihb =>
    cases ha : a.eval w st <;> simp [Expr.eval, ha] at heval
    cases hb' : b.eval w st <;> simp [hb'] at heval
    rename_i x y
    rcases heval with ⟨hlt, rfl⟩
    simp only [exprBound, Expr.size] at hb ⊢
    have ha1 := one_le_exprBound a
    have ht_lt : t < progBound P := by omega
    obtain ⟨d1, n1, hex1, hn1, hval1, hmem1, hfr1⟩ := iha (t := t) (by omega) hrel ha
    have hrel1 := hrel.of_below hf hmem1 (hfr1.mono (by omega))
    obtain ⟨d2, n2, hex2, hn2, hval2, hmem2, hfr2⟩ := ihb (t := t + 1) (by omega) hrel1 hb'
    have hval1' : d2.regs (tempReg P t) = x := by
      rw [hfr2 _ (by rw [tempReg_val P ht_lt]; omega), hval1]
    set d3 := d2.set (tempReg P t) (op.eval x y)
    have hfr3 : Below (tempBase P + t) d d3 :=
      hfr1.trans ((hfr2.mono (by omega)).trans (Below.set d2 _ (by rw [tempReg_val P ht_lt])))
    have ⟨n3, hn3, hex3⟩ := exec_compileBinCore hval1' hval2 (fits_succ_of_lt hlt)
    have ⟨nc, hnc, hchk⟩ := exec_maybeCheck (mode := mode) (w := w) (r := tempReg P t) (d := d3)
      (fun hm => by rw [hfr3 _ (by unfold tempBase retBase; simp; omega), hrel.const.bound hm])
      (by simpa [d3] using hlt)
    exact ⟨d3, (n1 + n2) + (n3 + nc), .seq (.seq hex1 hex2) (.seq hex3 hchk), by omega,
      by simp [d3], by simp [d3, hmem2, hmem1], hfr3⟩

private theorem compileExpr0_step {mode : CompileMode} {P : Program} {f w v : ℕ} {e : Expr}
    {st : WordRAM.State} {o : WordRAM.Outcome} {d : Data (numRegs P)} (hf : f < procCount P)
    (hb : exprBound e ≤ progBound P) (hrel : Rel mode w P f st o d)
    (heval : e.eval w st = some v) :
    ∃ d1 n1, Exec (w + 1) (compileExpr mode P f e 0) d d1 n1 ∧ n1 ≤ 5 * e.size ∧
      d1.regs (tempReg P 0) = v ∧ Rel mode w P f st o d1 ∧ Below (procBase P f) d d1 := by
  obtain ⟨d1, n1, hex1, hn1, ht0, hmem1, hfr1⟩ :=
    compileExpr_correct (t := 0) hf (by omega) hrel heval
  exact ⟨d1, n1, hex1, hn1, ht0, hrel.of_below hf hmem1 (hfr1.mono (by omega)),
    hfr1.mono (le_trans (procBase_le_retBase P (le_of_lt hf)) (by unfold tempBase; omega))⟩

private theorem compileArgs_correct {mode : CompileMode} {P : Program} {f g w : ℕ}
    {args : List Expr} {i k : ℕ} {vs : List ℕ} {st : WordRAM.State} {o : WordRAM.Outcome}
    {d : Data (numRegs P)} (hfg : f < g) (hg : g < procCount P) (hik : i + k ≤ progBound P)
    (hlen : args.length ≤ k) (hb : argsBound args ≤ progBound P) (hrel : Rel mode w P f st o d)
    (hargs : evalArgs w st args = some vs) :
    ∃ d' n, Exec (w + 1) (compileArgs mode P f g args i k) d d' n ∧
      n ≤ 6 * argsSize args + k + 1 ∧ d'.mem = d.mem ∧
      (∀ r < k, d'.regs (procReg P g (i + r)) = vs.getD r 0) ∧
      Below (procBase P g + i) d d' ∧
      d'.regs (regRetFlag P) = d.regs (regRetFlag P) ∧
      d'.regs (regRetVal P) = d.regs (regRetVal P) := by
  induction k generalizing args i vs d with
  | zero =>
    cases args with
    | cons _ _ => simp at hlen
    | nil =>
      simp only [evalArgs, Option.some.injEq] at hargs
      subst hargs
      exact ⟨d, 1, exec_codeNop P (w + 1) d, by simp [argsSize], rfl, by omega,
        Below.refl d, rfl, rfl⟩
  | succ k ih =>
    have hpi := procReg_val P hg (by omega : i < progBound P)
    have hpi_lt := procReg_lt_retBase P hg (by omega : i < progBound P)
    cases args with
    | nil =>
      simp only [evalArgs, Option.some.injEq] at hargs
      subst hargs
      obtain ⟨d2, n2, hex2, hn2, hmem2, hvals2, hfr2, hrf2, hrv2⟩ :=
        ih (args := []) (i := i + 1) (by omega) (by simp) (by simp [argsBound])
          (hrel.set_other (i := i) hfg hg (by omega)) rfl
      refine ⟨d2, 1 + n2, .seq (Exec.const (Cslib.WordRAM.fits_zero (w + 1))) hex2,
        by simp [argsSize] at hn2 ⊢; omega, hmem2, fun r hr => ?_,
        (Below.set d 0 (by omega)).trans (hfr2.mono (by omega)),
        by rw [hrf2, regs_set_ne _ _ _ _ (by simp; omega)],
        by rw [hrv2, regs_set_ne _ _ _ _ (by simp; omega)]⟩
      cases r with
      | zero => rw [Nat.add_zero, hfr2 _ (by omega)]; simp
      | succ r => rw [show i + (r + 1) = (i + 1) + r by omega, hvals2 r (by omega)]; simp
    | cons e es =>
      cases he : e.eval w st <;> simp [evalArgs, he] at hargs
      cases hes : evalArgs w st es <;> simp [hes] at hargs
      rename_i v vs'
      subst hargs
      simp only [argsBound, argsSize, List.length_cons] at hlen hb ⊢
      obtain ⟨d1, n1, hex1, hn1, ht0, hmem1, hfr1⟩ :=
        compileExpr_correct (t := 0) (lt_trans hfg hg) (by omega) hrel he
      set d2 := d1.set (procReg P g i) (d1.regs (tempReg P 0))
      have hrel2 : Rel mode w P f st o d2 :=
        (hrel.of_below (lt_trans hfg hg) hmem1 (hfr1.mono (by omega))).set_other hfg hg (by omega)
      obtain ⟨d3, n3, hex3, hn3, hmem3, hvals3, hfr3, hrf3, hrv3⟩ :=
        ih (i := i + 1) (by omega) (by omega) (by omega) hrel2 hes
      refine ⟨d3, (n1 + 1) + n3, .seq (.seq hex1 Exec.copy) hex3, by omega,
        hmem3.trans hmem1, fun r hr => ?_,
        ((hfr1.mono (by unfold tempBase; omega)).trans (Below.set d1 _ (by omega))).trans
          (hfr3.mono (by omega)),
        by rw [hrf3, regs_set_ne _ _ _ _ (by simp; omega), hfr1 _ (by simp [tempBase])],
        by rw [hrv3, regs_set_ne _ _ _ _ (by simp; omega), hfr1 _ (by simp [tempBase])]⟩
      cases r with
      | zero => rw [Nat.add_zero, hfr3 _ (by omega)]; simp [d2, ht0]
      | succ r => rw [show i + (r + 1) = (i + 1) + r by omega, hvals3 r (by omega)]; rfl

/-- Forward simulation of `compileArgs` setting up callee `g`'s initial frame. -/
theorem compileArgs_call {mode : CompileMode} {P : Program} {f g w : ℕ} {args : List Expr}
    {vs : List ℕ} {st : WordRAM.State} {d : Data (numRegs P)} (hfg : f < g)
    (hg : g < procCount P) (hb : argsBound args ≤ progBound P)
    (hrel : Rel mode w P f st .normal d) (hargs : evalArgs w st args = some vs) :
    ∃ d2 n2, Exec (w + 1) (compileArgs mode P f g args 0 (progBound P)) d d2 n2 ∧
      n2 ≤ 6 * argsSize args + progBound P + 1 ∧
      Rel mode w P g (startState vs st.mem st.pos) .normal d2 ∧ Below (procBase P g) d d2 := by
  obtain ⟨d2, n2, hex2, hn2, hmem2, hvals2, hfr2, hrf2, hrv2⟩ :=
    compileArgs_correct hfg hg (Nat.zero_add _).le (le_trans (argsLen_le_bound args) hb)
      hb hrel hargs
  exact ⟨d2, n2, hex2, hn2,
    ⟨hrel.const.of_below (hfr2.mono (by unfold procBase; omega)),
     ⟨hrel.bd.1, getD_lt_two_pow (evalArgs_lt hrel.bd.2 hrel.bd.1 hargs)⟩,
     Nat.two_pow_pos w,
     hrf2.trans hrel.retFlag,
     hrv2.trans hrel.retVal,
     fun a => by rw [hmem2, hrel.mem a]; rfl,
     fun r hr => by simpa [startState] using hvals2 r hr⟩,
    by simpa using hfr2⟩

/-- Forward simulation of `compileStmtAux` for any statement of a non-recursive program. -/
theorem compileStmt_correct {mode : CompileMode} {P : Program} (hrec : P.IsNonRecursive)
    {w d f m : ℕ} {ω' : ℕ → Bool} {s : Stmt} {st st' : WordRAM.State} {o : WordRAM.Outcome}
    {c : ℕ} {data : Data (numRegs P)} (hf : f < P.procs.length)
    (hd : P.procs.length - f ≤ d + 1) (hcalls : ∀ g, s.Calls g → f < g)
    (hb : stmtBound s ≤ progBound P) (hrel : Rel mode w P f st .normal data)
    (hpos : mode = .rand → st.pos = m * w) (hrun : Runs w P (modeBits mode w ω') s st o st' c) :
    ∃ data' m' n,
      DrivenExec (w + 1) ω' (compileStmtAux mode P (compileProcAt mode P d) f s)
        (data, modePos mode w m) (data', modePos mode w m') n ∧
      n ≤ stepFactor P * c ∧ Rel mode w P f st' o data' ∧ Below (procBase P f) data data' ∧
      (mode = .rand → st'.pos = m' * w) := by
  obtain ⟨fuel, hex⟩ := hrun
  induction fuel generalizing d f m s st st' o c data with
  | zero => simp [exec] at hex
  | succ fuel ih =>
    have hK10 := ten_le_stepFactor P
    have hB2 := two_le_progBound P
    have hfc : f < procCount P := lt_of_lt_of_le hf (Nat.le_max_right 1 _)
    have hfb_le : procBase P f ≤ tempBase P :=
      le_trans (procBase_le_retBase P (le_of_lt hfc)) (by unfold tempBase; omega)
    cases s with
    | nop =>
      simp only [exec, Option.some.injEq, Prod.mk.injEq] at hex
      rcases hex with ⟨rfl, rfl, rfl⟩
      exact ⟨data, m, 1, drivenExec_of_exec (exec_codeNop P (w + 1) data), by omega, hrel,
        Below.refl data, hpos⟩
    | assign r e =>
      cases he : e.eval w st <;> simp [exec, he] at hex
      rename_i v
      rcases hex with ⟨rfl, rfl, rfl⟩
      simp only [stmtBound] at hb
      obtain ⟨d1, n1, hex1, hn1, ht0, hrel1, hlow1⟩ := compileExpr0_step hfc (by omega) hrel he
      have ⟨hrel2, hlow2⟩ := hrel1.set_proc (r := r) (v := v) (p' := st.pos) hfc (by omega)
        (Expr.eval_lt hrel.bd.2 hrel.bd.1 he)
      exact ⟨d1.set (procReg P f r) (d1.regs (tempReg P 0)), m, n1 + 1,
        drivenExec_of_exec (.seq hex1 Exec.copy), by nlinarith only [hK10, hn1],
        by simpa [ht0] using hrel2, hlow1.trans (by simpa [ht0] using hlow2), hpos⟩
    | store a e =>
      cases ha : a.eval w st <;> simp [exec, ha] at hex
      cases he : e.eval w st <;> simp [he] at hex
      rename_i x v
      rcases hex with ⟨rfl, rfl, rfl⟩
      simp only [stmtBound] at hb
      have ha1 := one_le_exprBound a
      obtain ⟨d1, n1, hex1, hn1, hx1, hrel1, hlow1⟩ := compileExpr0_step hfc (by omega) hrel ha
      obtain ⟨d2, n2, hex2, hn2, hv2, hmem2, hfr2⟩ :=
        compileExpr_correct (t := 1) hfc (by omega) hrel1 he
      have hrel2 := hrel1.of_below hfc hmem2 (hfr2.mono (by omega))
      have hx2 : d2.regs (tempReg P 0) = x := by
        rw [hfr2 _ (by rw [tempReg_val P (by omega)]; omega), hx1]
      have hex3 := exec_bin_val (w := w + 1) (f := .add) (d := tempReg P 0) (i := tempReg P 0)
        (j := regOne P) (x := d2) (v := x + 1)
        (by simp [Cslib.WordRAM.BinOp.eval, hx2, hrel2.const.one])
        (fits_succ_add_one (Expr.eval_lt hrel.bd.2 hrel.bd.1 ha))
      set d3 := d2.set (tempReg P 0) (x + 1)
      have hfr3 : Below (tempBase P) d2 d3 :=
        Below.set d2 _ (by rw [tempReg_val P (by omega)]; omega)
      have hrel3 := hrel2.of_below (d' := d3) hfc rfl hfr3
      have hv3 : d3.regs (tempReg P 1) = v := by
        rw [regs_set_ne _ _ _ _ (by rw [tempReg_val P (by omega), tempReg_val P (by omega)]; omega),
          hv2]
      set d4 := d3.write (d3.regs (tempReg P 0)) (d3.regs (tempReg P 1))
      refine ⟨d4, m, n1 + (n2 + 2),
        drivenExec_of_exec (.seq hex1 (.seq hex2 (.seq hex3 Exec.store))),
        by nlinarith only [hK10, hn1, hn2],
        ⟨hrel3.const.of_below fun _ _ => rfl,
         ⟨update_lt_two_pow hrel.bd.1 (Expr.eval_lt hrel.bd.2 hrel.bd.1 he), hrel.bd.2⟩,
         Nat.two_pow_pos w, hrel3.retFlag, hrel3.retVal, fun i => by
           simp only [d4, Data.write_mem, hv3, show d3.regs (tempReg P 0) = x + 1 by simp [d3]]
           by_cases hix : i = x
           · subst hix; simp
           · rw [Function.update_of_ne (by omega), Function.update_of_ne hix, hrel3.mem i],
         hrel3.regs⟩,
        (hlow1.trans (hfr2.mono (by omega))).trans (hfr3.mono hfb_le), hpos⟩
    | rand r =>
      simp only [exec, Option.some.injEq, Prod.mk.injEq] at hex
      rcases hex with ⟨rfl, rfl, rfl⟩
      have hr : r < progBound P := by simp only [stmtBound] at hb; omega
      cases mode with
      | det =>
        have ⟨hrel1, hlow1⟩ :=
          hrel.set_proc (v := 0) (p' := st.pos + w) hfc hr (Nat.two_pow_pos w)
        exact ⟨_, m, 1, drivenExec_of_exec (Exec.const (Cslib.WordRAM.fits_zero (w + 1))),
          by omega, by simpa [modeBits, readWord_false] using hrel1, hlow1, fun h => nomatch h⟩
      | rand =>
        have hstpos : st.pos = m * w := hpos rfl
        have ⟨hrel1, hlow1⟩ :=
          hrel.set_proc (r := r) (v := readWord (subBits (w + 1) w 0 ω') (m * w) w)
            (p' := st.pos + w) hfc hr (readWord_lt _ _ _)
        exact ⟨_, m + 1, 1, DrivenExec.rand_subBits (Nat.le_succ w) (hrel.const.mask rfl),
          by omega, by simpa [modeBits, hstpos] using hrel1, hlow1,
          fun _ => by simp [hstpos]; ring⟩
    | seq s t =>
      simp only [stmtBound] at hb
      cases hs : exec w P (modeBits mode w ω') fuel s st <;> simp [exec, hs] at hex
      rename_i res₁
      rcases res₁ with ⟨o₁, st₁, c₁⟩
      obtain ⟨d1, m1, n1, hex1, hn1, hrel1, hlow1, hpos1⟩ :=
        ih hf hd (fun g hg => hcalls g (Or.inl hg)) (by omega) hrel hpos hs
      cases o₁ with
      | returned v =>
        rcases hex with ⟨rfl, rfl, rfl⟩
        exact ⟨d1, m1, n1 + 3,
          .seq hex1 (.branch_neg (by simp [Cond.holds_eq, hrel1.retFlag, hrel1.const.zero])
            (drivenExec_of_exec (exec_codeNop P (w + 1) d1))),
          by nlinarith only [hK10, hn1], hrel1, hlow1, hpos1⟩
      | normal =>
        cases ht : exec w P (modeBits mode w ω') fuel t st₁ <;> simp [ht] at hex
        rename_i res₂
        rcases res₂ with ⟨o₂, st₂, c₂⟩
        rcases hex with ⟨rfl, rfl, rfl⟩
        obtain ⟨d2, m2, n2, hex2, hn2, hrel2, hlow2, hpos2⟩ :=
          ih hf hd (fun g hg => hcalls g (Or.inr hg)) (by omega) hrel1 hpos1 ht
        exact ⟨d2, m2, n1 + (n2 + 1),
          .seq hex1 (.branch_pos (by simp [Cond.holds_eq, hrel1.retFlag, hrel1.const.zero]) hex2),
          by nlinarith only [hK10, hn1, hn2], hrel2, hlow1.trans hlow2, hpos2⟩
    | cond e s t =>
      cases he : e.eval w st <;> simp [exec, he] at hex
      rename_i v
      cases hbr : exec w P (modeBits mode w ω') fuel (if v = 0 then t else s) st <;>
        simp [hbr] at hex
      rename_i res
      rcases res with ⟨o₁, st₁, c₁⟩
      rcases hex with ⟨rfl, rfl, rfl⟩
      simp only [stmtBound] at hb
      obtain ⟨d1, n1, hex1, hn1, ht0, hrel1, hlow1⟩ := compileExpr0_step hfc (by omega) hrel he
      obtain ⟨d2, m2, n2, hex2, hn2, hrel2, hlow2, hpos2⟩ :=
        ih hf hd (by split_ifs <;> exact fun g hg => hcalls g (by simp [Stmt.Calls, hg]))
          (by split_ifs <;> omega) hrel1 hpos hbr
      by_cases hv : v = 0
      · exact ⟨d2, m2, n1 + (n2 + 1),
          .seq (drivenExec_of_exec hex1)
            (.branch_pos (by simp [Cond.holds_eq, ht0, hrel1.const.zero, hv])
              (by simpa [hv] using hex2)),
          by nlinarith only [hK10, hn1, hn2], hrel2, hlow1.trans hlow2, hpos2⟩
      · exact ⟨d2, m2, n1 + (n2 + 2),
          .seq (drivenExec_of_exec hex1)
            (.branch_neg (by simp [Cond.holds_eq, ht0, hrel1.const.zero, hv])
              (by simpa [hv] using hex2)),
          by nlinarith only [hK10, hn1, hn2], hrel2, hlow1.trans hlow2, hpos2⟩
    | loop e body =>
      cases he : e.eval w st <;> simp [exec, he] at hex
      rename_i v
      simp only [stmtBound] at hb
      obtain ⟨hconst1, hrel0, hfr0⟩ := exec_temp0_one hfc hrel
      have hcond0 : (Cond.lt (regZero P) (tempReg P 0)).Holds (data.set (tempReg P 0) 1) := by
        simp [Cond.holds_lt, hrel0.const.zero]
      obtain ⟨d1, n1, hex1, hn1, ht0, hrel1, hlow1⟩ := compileExpr0_step hfc (by omega) hrel0 he
      have hlow01 := (hfr0.mono hfb_le).trans hlow1
      by_cases hv : v = 0
      · subst hv
        simp only [↓reduceIte] at hex
        rcases hex with ⟨rfl, rfl, rfl⟩
        have hnot : ¬(Cond.lt (regZero P) (tempReg P 0)).Holds d1 := by
          simp [Cond.holds_lt, hrel1.const.zero, ht0]
        exact ⟨d1, m, 1 + ((n1 + 3) + 2 + 2),
          .seq (drivenExec_of_exec hconst1)
            (.loop_iter hcond0
              (.seq (drivenExec_of_exec hex1)
                (.branch_neg hnot (drivenExec_of_exec (exec_codeNop P (w + 1) d1))))
              (.loop_exit hnot)),
          by nlinarith only [hK10, hn1], hrel1, hlow01, hpos⟩
      · simp only [hv, ↓reduceIte] at hex
        have hpos_v : (Cond.lt (regZero P) (tempReg P 0)).Holds d1 := by
          simp [Cond.holds_lt, hrel1.const.zero, ht0]; omega
        cases hb' : exec w P (modeBits mode w ω') fuel body st <;> simp [hb'] at hex
        rename_i res₁
        rcases res₁ with ⟨o₁, st₁, c₁⟩
        obtain ⟨d2, m1, n2, hex2, hn2, hrel2, hlow2, hpos1⟩ :=
          ih (s := body) hf hd hcalls (by omega) hrel1 hpos hb'
        set d3 := d2.set (tempReg P 0) (1 - d2.regs (regRetFlag P))
        have hsub : Exec (B := .standard) (w + 1)
            (.op (.bin .sub (tempReg P 0) (regOne P) (regRetFlag P))) d2 d3 1 :=
          exec_bin_val (by simp [Cslib.WordRAM.BinOp.eval, hrel2.const.one])
            (Fits.of_le (Cslib.WordRAM.fits_one (Nat.succ_ne_zero w)) (Nat.sub_le 1 _))
        cases o₁ with
        | returned u =>
          rcases hex with ⟨rfl, rfl, rfl⟩
          have hfr3 : Below (tempBase P) d2 d3 :=
            Below.set d2 _ (by rw [tempReg_val P (by omega)]; omega)
          exact ⟨d3, m1, 1 + ((n1 + ((n2 + 1) + 1)) + 2 + 2),
            .seq (drivenExec_of_exec hconst1)
              (.loop_iter hcond0
                (.seq (drivenExec_of_exec hex1)
                  (.branch_pos hpos_v (.seq hex2 (drivenExec_of_exec hsub))))
                (.loop_exit (by simp [Cond.holds_lt, d3, hrel2.retFlag]))),
            by nlinarith only [hK10, hn1, hn2],
            hrel2.of_below (d' := d3) hfc rfl hfr3,
            (hlow01.trans hlow2).trans (hfr3.mono hfb_le), hpos1⟩
        | normal =>
          cases hl : exec w P (modeBits mode w ω') fuel (.loop e body) st₁ <;> simp [hl] at hex
          rename_i res₂
          rcases res₂ with ⟨o₂, st₂, c₂⟩
          rcases hex with ⟨rfl, rfl, rfl⟩
          obtain ⟨d4, m2, nrec, hrec_ex, hnrec, hrel4, hlow4, hpos2⟩ :=
            ih hf hd hcalls (by simp only [stmtBound]; exact hb) hrel2 hpos1 hl
          obtain ⟨_, _, _, nL, hcc, hL, hnrec_eq⟩ := hrec_ex.inv_seq
          obtain ⟨hoc, rfl, _⟩ := hcc.inv_op
          simp only [Op.eval_const, Data.put_eq_some] at hoc
          rcases hoc with ⟨_, rfl⟩
          have hd3_eq : d3 = d2.set (tempReg P 0) 1 := by simp [d3, hrel2.retFlag]
          exact ⟨d4, m2, 1 + ((n1 + ((n2 + 1) + 1)) + nL + 2),
            .seq (drivenExec_of_exec hconst1)
              (.loop_iter hcond0
                (.seq (drivenExec_of_exec hex1)
                  (.branch_pos hpos_v (.seq hex2 (drivenExec_of_exec (hd3_eq ▸ hsub)))))
                hL),
            by nlinarith only [hK10, hn1, hn2, hnrec, hnrec_eq],
            hrel4, (hlow01.trans hlow2).trans hlow4, hpos2⟩
    | call r g args =>
      cases hargs : evalArgs w st args
      · simp [exec, hargs] at hex
      cases hproc : P.procs[g]?
      · simp [exec, hargs, hproc] at hex
      rename_i vs body
      cases hb' : exec w P (modeBits mode w ω') fuel body { st with regs := fun i => vs.getD i 0 }
      · simp only [exec, hargs, hproc, hb'] at hex
        cases hex
      rename_i res
      rcases res with ⟨o₁, st₁, c₁⟩
      simp only [exec, hargs, hproc, hb', Option.some.injEq, Prod.mk.injEq] at hex
      rcases hex with ⟨rfl, rfl, rfl⟩
      simp only [stmtBound] at hb
      have hr : r < progBound P := by omega
      have hg : g < P.procs.length := (List.getElem?_eq_some_iff.mp hproc).1
      have hgc : g < procCount P := lt_of_lt_of_le hg (Nat.le_max_right 1 _)
      have hfg_lt : f < g := hcalls g rfl
      obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
      obtain ⟨d2, n2, hex2, hn2, hrel_c, hfr2⟩ := compileArgs_call hfg_lt hgc (by omega) hrel hargs
      obtain ⟨d3, m3, n3, hex3_b, hn3, hrel3, hlow3, hpos3⟩ :=
        ih (d := d') hg (by omega) (fun h hh => hrec g body hproc h hh)
          (stmtBound_le_progBound hproc) hrel_c hpos hb'
      set d4 := d3.set (procReg P f r) (d3.regs (regRetVal P))
      set d5 := d4.set (regRetFlag P) 0
      set d6 := d5.set (regRetVal P) 0
      have hpr := procReg_val P hfc hr
      have hfr56 : Below (retBase P) d4 d6 :=
        (Below.set d4 0 (by simp)).trans (Below.set d5 0 (by simp))
      have hfr36 : Below (procBase P f) d3 d6 :=
        (Below.set d3 _ (by omega)).trans (hfr56.mono (procBase_le_retBase P (le_of_lt hfc)))
      have hret_clear : Exec (B := .standard) (w + 1)
          (.seq (.op (.copy (procReg P f r) (regRetVal P)))
            (.seq (.op (.const (regRetFlag P) 0)) (.op (.const (regRetVal P) 0))))
          d3 d6 3 :=
        .seq Exec.copy
          (.seq (Exec.const (Cslib.WordRAM.fits_zero (w + 1)))
            (Exec.const (Cslib.WordRAM.fits_zero (w + 1))))
      exact ⟨d6, m3, n2 + (n3 + 3),
        by simpa [compileStmtAux, hg] using
          DrivenExec.seq (drivenExec_of_exec hex2)
            (.seq (by simpa [compileProcAt, hproc] using hex3_b) (drivenExec_of_exec hret_clear)),
        by unfold stepFactor at *; nlinarith only [hK10, hn2, hn3],
        ⟨hrel3.const.of_below (hfr36.mono (by unfold procBase; omega)),
         ⟨hrel3.bd.1, update_lt_two_pow hrel.bd.2 (by cases o₁ <;> exact hrel3.valLt)⟩,
         Nat.two_pow_pos w,
         by rw [regs_set_ne _ _ _ _ (by simp)]; simp [d5],
         by simp [d6, Outcome.value],
         hrel3.mem,
         fun i hi => by
           rw [hfr56 _ (procReg_lt_retBase P hfc hi)]
           by_cases hir : i = r
           · subst hir
             simp only [d4, Data.set_regs, Function.update_self, hrel3.retVal]
             cases o₁ <;> rfl
           · rw [regs_set_ne _ _ _ _ (by rw [procReg_val P hfc hi, hpr]; omega),
               (hfr2.trans hlow3) _
                 (lt_of_lt_of_le (procReg_lt_next P hfc hi) (procBase_mono P hfg_lt)),
               hrel.regs i hi]
             simp [Function.update_of_ne hir]⟩,
        ((hfr2.trans hlow3).mono (procBase_mono P (le_of_lt hfg_lt))).trans hfr36, hpos3⟩
    | ret e =>
      cases he : e.eval w st <;> simp [exec, he] at hex
      rename_i v
      rcases hex with ⟨rfl, rfl, rfl⟩
      simp only [stmtBound] at hb
      obtain ⟨d1, n1, hex1, hn1, ht0, hrel1, hlow1⟩ := compileExpr0_step hfc hb hrel he
      set d2 := d1.set (regRetVal P) (d1.regs (tempReg P 0))
      set d3 := d2.set (regRetFlag P) 1
      have hfr23 : Below (retBase P) d1 d3 :=
        (Below.set d1 _ (by simp)).trans (Below.set d2 _ (by simp))
      exact ⟨d3, m, n1 + 2,
        drivenExec_of_exec
          (.seq hex1 (.seq Exec.copy (Exec.const (Cslib.WordRAM.fits_one (Nat.succ_ne_zero w))))),
        by nlinarith only [hK10, hn1],
        ⟨hrel1.const.of_below (hfr23.mono (by unfold retBase; omega)),
         hrel.bd,
         Expr.eval_lt hrel.bd.2 hrel.bd.1 he,
         by simp [d3],
         by rw [regs_set_ne _ _ _ _ (by simp)]; simp [d2, ht0, Outcome.value],
         hrel1.mem,
         fun i hi => by rw [hfr23 _ (procReg_lt_retBase P hfc hi), hrel1.regs i hi]⟩,
        hlow1.trans (hfr23.mono (procBase_le_retBase P (le_of_lt hfc))), hpos⟩

/-- **Whole-program forward simulation (both modes).** -/
theorem compileProgramCode_correct {mode : CompileMode} {P : Program} (hrec : P.IsNonRecursive)
    {w : ℕ} {input : List ℕ} (hwords : ∀ v ∈ input, v < 2 ^ w) {ω' : ℕ → Bool} {out : List ℕ}
    {cost : ℕ} (hrun : RunsTo w P input (modeBits mode w ω') out cost) :
    ∃ (y : Data (numRegs P)) (m' n : ℕ),
      DrivenExec (w + 1) ω' (compileProgramCode mode P) (.init input, 0) (y, modePos mode w m') n ∧
      n + 1 ≤ stepFactor P * (cost + 1) ∧
      Cslib.WordRAM.outputList y.mem (y.regs (regZero P)) = out ∧
      Fits (w + 1) (y.regs (regZero P) + out.length) := by
  obtain ⟨_, _, hcall, hout_eq⟩ := runsTo_iff_exists_runs.mp hrun
  obtain ⟨vs, body0, o0, st1, c0, hargs, hproc, hruns0, _, rfl, rfl⟩ := runs_call_iff.mp hcall
  have ⟨hlen_lt, hvs⟩ : input.length < 2 ^ w ∧ vs = [input.length] := by
    simp only [evalArgs, Expr.eval] at hargs
    split_ifs at hargs with hlt
    simp only [Option.some.injEq] at hargs
    exact ⟨hlt, hargs.symm⟩
  subst hvs
  have hlen_procs : 0 < P.procs.length := (List.getElem?_eq_some_iff.mp hproc).1
  obtain ⟨d2, n0, hn0, hex0, hlen2, hbd2, hrel2_of⟩ := exec_programInit mode P w input hwords
  obtain ⟨nc, hnc, hex_chk⟩ :=
    exec_maybeCheck (mode := mode) (w := w) (r := procReg P 0 0) (d := d2) hbd2 (hlen2 ▸ hlen_lt)
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : P.procs.length ≠ 0)
  obtain ⟨d3, m', n3, hdrv3_b, hn3, hrel3, _, _⟩ :=
    compileStmt_correct (mode := mode) (d := d) (f := 0) (m := 0) hrec hlen_procs (by omega)
      (fun g hg => hrec 0 body0 hproc g hg) (stmtBound_le_progBound hproc)
      (hrel2_of hlen_lt) (fun _ => by simp [startState]) hruns0
  set d4 := d3.write (d3.regs (regZero P)) (d3.regs (regRetVal P))
  refine ⟨d4, m', _,
    .seq (drivenExec_of_exec hex0)
      (.seq (drivenExec_of_exec hex_chk)
        (.seq (by rw [hd]; simpa [compileProcAt, hproc] using hdrv3_b)
          (drivenExec_of_exec Exec.store))),
    by
      have hK10 := ten_le_stepFactor P
      simp [argsSize, Expr.size]
      nlinarith only [hK10, hn0, hnc, hn3],
    ?_,
    by
      rw [show d4.regs (regZero P) = 0 from hrel3.const.zero, Nat.zero_add, ← hout_eq]
      simpa using fits_succ_of_lt hrel3.valLt⟩
  rw [show d4.regs (regZero P) = 0 from hrel3.const.zero, ← hout_eq]
  simp only [Cslib.WordRAM.outputList,
    show d4.mem 0 = o0.value by simp [d4, hrel3.const.zero, hrel3.retVal]]
  exact List.map_congr_left fun i _ => by
    simp [d4, hrel3.const.zero, show 0 + 1 + i = i + 1 by omega, hrel3.mem i]

end WordRAMCslib.ToCslib
