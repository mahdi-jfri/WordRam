module

public import WordRAM.Space
public import WordRAM.Exec
public import WordRAM.Coins
public import CslibFrontier.Computability.WordRAM.Compile

/-!
# Register layout and compiler from non-recursive `WordRAM` programs to `Cslib.WordRAM`

Computes a uniform bound `progBound P` covering register indices, call arities, and expression
temporary depth, and orders registers in `Fin (numRegs P)` monotonically: `0..3` read-only control
registers, `4 + f * B ..` procedure `f`, `retBase P .. retBase P + 1` return flag/value, and
`tempBase P ..` shared temporaries. Compiles `P` in deterministic (`CompileMode.det`, `rand`-free
and width-independent) or randomized (`CompileMode.rand`) mode.
-/

@[expose] public section

namespace WordRAMCslib.ToCslib

open WordRAM
open Cslib.WordRAM (Data Cond Op Code)

/-! ## Uniform static bound and monotone register layout -/

/-- Upper bound on registers and temporary depth used by expression `e`. -/
def exprBound : Expr → ℕ
  | .const _ => 1
  | .reg r => r + 1
  | .load a => exprBound a + 1
  | .bin _ a b => exprBound a + exprBound b + 1

/-- Upper bound on registers, temporary depth, and length of call argument list `args`. -/
def argsBound : List Expr → ℕ
  | [] => 0
  | e :: es => exprBound e + argsBound es

/-- Upper bound on registers, temporaries, and call arities used by statement `s`. -/
def stmtBound : Stmt → ℕ
  | .nop => 0
  | .assign r e => max (r + 1) (exprBound e)
  | .store a e => exprBound a + exprBound e
  | .rand r => r + 1
  | .seq s t => max (stmtBound s) (stmtBound t)
  | .cond e s t => max (exprBound e) (max (stmtBound s) (stmtBound t))
  | .loop e b => max (exprBound e) (stmtBound b)
  | .call r _ args => max (r + 1) (argsBound args)
  | .ret e => exprBound e

theorem one_le_exprBound (e : Expr) : 1 ≤ exprBound e := by
  cases e <;> simp [exprBound]

theorem argsLen_le_bound (args : List Expr) : args.length ≤ argsBound args := by
  induction args with
  | nil => simp [argsBound]
  | cons e _ ih =>
    have := one_le_exprBound e
    simp [argsBound]
    omega

/-- Uniform bound on registers, temporaries, and call arities of `P` (at least `2`). -/
def progBound (P : Program) : ℕ :=
  max 2 (P.procs.foldr (fun s acc => max (stmtBound s) acc) 0)

theorem two_le_progBound (P : Program) : 2 ≤ progBound P :=
  Nat.le_max_left 2 _

/-- Every procedure body of `P` has `stmtBound` bounded by `progBound P`. -/
theorem stmtBound_le_progBound {P : Program} {f : ℕ} {body : Stmt}
    (h : P.procs[f]? = some body) : stmtBound body ≤ progBound P := by
  refine le_trans ?_ (Nat.le_max_right 2 _)
  have hm := List.mem_of_getElem? h
  generalize P.procs = l at hm ⊢
  induction l with
  | nil => cases hm
  | cons _ _ ih =>
    rcases List.mem_cons.mp hm with rfl | h'
    · exact Nat.le_max_left _ _
    · exact le_trans (ih h') (Nat.le_max_right _ _)

/-- Number of procedure register blocks allocated (at least `1`). -/
def procCount (P : Program) : ℕ := max 1 P.procs.length

/-- Starting register index of procedure `f`'s register block. -/
def procBase (P : Program) (f : ℕ) : ℕ := 4 + f * progBound P

/-- Starting register index of the return flag and return value registers. -/
def retBase (P : Program) : ℕ := 4 + procCount P * progBound P

/-- Starting register index of the shared expression temporary block. -/
def tempBase (P : Program) : ℕ := retBase P + 2

/-- Total number of `Cslib.WordRAM` registers. -/
def numRegs (P : Program) : ℕ := tempBase P + progBound P

/-- Fixed control register at index `i < 4`. -/
def fixReg (P : Program) (i : Fin 4) : Fin (numRegs P) :=
  ⟨i.val, by have := i.isLt; unfold numRegs tempBase retBase; omega⟩

@[simp]
theorem fixReg_val (P : Program) (i : Fin 4) : (fixReg P i).val = i.val := rfl

/-- Constant-zero register (`0`), also used as the halt output-pointer register. -/
abbrev regZero (P : Program) : Fin (numRegs P) := fixReg P 0

/-- Constant-one register (`1`). -/
abbrev regOne (P : Program) : Fin (numRegs P) := fixReg P 1

/-- Register holding `2 ^ w` in randomized mode (`2`). -/
abbrev regBound (P : Program) : Fin (numRegs P) := fixReg P 2

/-- Register holding `2 ^ w - 1` in randomized mode (`3`). -/
abbrev regMask (P : Program) : Fin (numRegs P) := fixReg P 3

/-- Register holding `1` after `ret` and `0` during normal execution. -/
def regRetFlag (P : Program) : Fin (numRegs P) :=
  ⟨retBase P, by unfold numRegs tempBase; omega⟩

/-- Register holding the return value of the current or finished procedure. -/
def regRetVal (P : Program) : Fin (numRegs P) :=
  ⟨retBase P + 1, by unfold numRegs tempBase; omega⟩

@[simp]
theorem regRetFlag_val (P : Program) : (regRetFlag P).val = retBase P := rfl

@[simp]
theorem regRetVal_val (P : Program) : (regRetVal P).val = retBase P + 1 := rfl

/-- Register `r` of procedure `f`. -/
def procReg (P : Program) (f r : ℕ) : Fin (numRegs P) :=
  if h : procBase P f + r < numRegs P then ⟨procBase P f + r, h⟩ else regZero P

/-- Temporary register `t` used during expression evaluation. -/
def tempReg (P : Program) (t : ℕ) : Fin (numRegs P) :=
  if h : tempBase P + t < numRegs P then ⟨tempBase P + t, h⟩ else regZero P

theorem procBase_le_retBase (P : Program) {f : ℕ} (hf : f ≤ procCount P) :
    procBase P f ≤ retBase P :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ hf) 4

theorem procBase_mono (P : Program) {f g : ℕ} (h : f ≤ g) : procBase P f ≤ procBase P g :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ h) 4

theorem procReg_val (P : Program) {f r : ℕ} (hf : f < procCount P) (hr : r < progBound P) :
    (procReg P f r).val = procBase P f + r := by
  have := procBase_le_retBase P hf
  have hlt : procBase P f + r < numRegs P := by
    unfold numRegs tempBase procBase at *
    nlinarith
  simp [procReg, hlt]

theorem procReg_lt_next (P : Program) {f r : ℕ} (hf : f < procCount P) (hr : r < progBound P) :
    (procReg P f r).val < procBase P (f + 1) := by
  rw [procReg_val P hf hr]
  unfold procBase
  nlinarith

theorem procReg_lt_retBase (P : Program) {f r : ℕ} (hf : f < procCount P) (hr : r < progBound P) :
    (procReg P f r).val < retBase P :=
  lt_of_lt_of_le (procReg_lt_next P hf hr) (procBase_le_retBase P hf)

theorem tempReg_val (P : Program) {t : ℕ} (ht : t < progBound P) :
    (tempReg P t).val = tempBase P + t := by
  simp [tempReg, show tempBase P + t < numRegs P by unfold numRegs; omega]

theorem regs_set_ne {r : ℕ} (d : Data r) (i j : Fin r) (v : ℕ) (h : j.val ≠ i.val) :
    (d.set i v).regs j = d.regs j := by
  simp [Function.update_of_ne fun he => h (congrArg Fin.val he)]

/-- Translate a `WordRAM.BinOp` supported directly by `Cslib.WordRAM.Basis.standard`. -/
def toCslibBinOp : WordRAM.BinOp → Option Cslib.WordRAM.BinOp
  | .add => some .add
  | .sub => some .sub
  | .mul => some .mul
  | .div => some .div
  | .mod => some .mod
  | .lt | .eq => none
  | .and => some .and
  | .or => some .or
  | .xor => some .xor
  | .shiftLeft => some .shiftLeft
  | .shiftRight => some .shiftRight

theorem toCslibBinOp_eval {op : WordRAM.BinOp} {cop : Cslib.WordRAM.BinOp}
    (h : toCslibBinOp op = some cop) (a b : ℕ) : cop.eval a b = op.eval a b := by
  cases op <;> simp [toCslibBinOp] at h <;> subst h <;> rfl

/-- Every memory cell and register in `st` holds a `w`-bit word. -/
def StateBounded (w : ℕ) (st : WordRAM.State) : Prop :=
  (∀ a, st.mem a < 2 ^ w) ∧ (∀ r, st.regs r < 2 ^ w)

theorem getD_lt_two_pow {w : ℕ} {xs : List ℕ} (h : ∀ v ∈ xs, v < 2 ^ w) (i : ℕ) :
    xs.getD i 0 < 2 ^ w := by
  rw [List.getD_eq_getElem?_getD]
  cases hx : xs[i]? with
  | none => exact Nat.two_pow_pos w
  | some v => exact h v (List.mem_of_getElem? hx)

theorem update_lt_two_pow {w : ℕ} {f : ℕ → ℕ} {a v : ℕ} (hf : ∀ x, f x < 2 ^ w)
    (hv : v < 2 ^ w) (x : ℕ) : Function.update f a v x < 2 ^ w := by
  by_cases h : x = a <;> simp [h, hv, hf]

theorem readWord_false (pos w : ℕ) : readWord (fun _ => false) pos w = 0 := by
  induction w generalizing pos with
  | zero => rfl
  | succ _ ih => simp [readWord, ih]

theorem fits_succ_add_one {w v : ℕ} (h : v < 2 ^ w) : Cslib.WordRAM.Fits (w + 1) (v + 1) := by
  change v + 1 < 2 ^ (w + 1)
  rw [pow_succ]
  have := Nat.two_pow_pos w
  omega

theorem fits_succ_of_lt {w v : ℕ} (h : v < 2 ^ w) : Cslib.WordRAM.Fits (w + 1) v :=
  Cslib.WordRAM.Fits.of_le (fits_succ_add_one h) (Nat.le_succ v)

/-! ## Compiler -/

/-- Compilation mode: deterministic (no `rand` or `width`) or randomized. -/
inductive CompileMode where
  /-- Deterministic mode: no `rand`, no `width`, no word-range overflow checks. -/
  | det
  /-- Randomized mode: initializes `2 ^ w` via `width`, checks word bounds, compiles `rand`. -/
  | rand
  deriving DecidableEq

/-- One-instruction no-op (`regZero := regZero`). -/
def codeNop (P : Program) : Code .standard (numRegs P) :=
  .op (.copy (regZero P) (regZero P))

/-- Deliberate overflow fault (`regBound := regBound + regBound`, which equals `2 ^ (w + 1)`). -/
def codeFault (P : Program) : Code .standard (numRegs P) :=
  .op (.bin .add (regBound P) (regBound P) (regBound P))

/-- Check that register `r` holds a value `< 2 ^ w`, faulting otherwise. -/
def checkWord (P : Program) (r : Fin (numRegs P)) : Code .standard (numRegs P) :=
  .branch (.lt r (regBound P)) (codeNop P) (codeFault P)

/-- Mode-dependent word-range check (`codeNop` in `det`, `checkWord` in `rand`). -/
def maybeCheck (mode : CompileMode) (P : Program) (r : Fin (numRegs P)) :
    Code .standard (numRegs P) :=
  match mode with
  | .det => codeNop P
  | .rand => checkWord P r

/-- Mode-dependent unreachable fault (`codeNop` in `det`, `codeFault` in `rand`). -/
def modeFault (mode : CompileMode) (P : Program) : Code .standard (numRegs P) :=
  match mode with
  | .det => codeNop P
  | .rand => codeFault P

/-- Prologue initializing `regOne := 1`, and in `rand` mode `regBound := 2 ^ w` and
`regMask := 2 ^ w - 1`. -/
def prologue (mode : CompileMode) (P : Program) : Code .standard (numRegs P) :=
  match mode with
  | .det => .op (.const (regOne P) 1)
  | .rand =>
    .seq (.op (.const (regOne P) 1))
      (.seq (.op (.width (regBound P)))
        (.seq (.op (.bin .sub (regBound P) (regBound P) (regOne P)))
          (.seq (.op (.bin .shiftLeft (regBound P) (regOne P) (regBound P)))
            (.op (.bin .sub (regMask P) (regBound P) (regOne P))))))

/-- Apply binary operator `op` to `tempReg P t` and `tempReg P (t + 1)`, storing into
`tempReg P t`. -/
def compileBinCore (P : Program) (op : WordRAM.BinOp) (t : ℕ) : Code .standard (numRegs P) :=
  match toCslibBinOp op with
  | some cop => .op (.bin cop (tempReg P t) (tempReg P t) (tempReg P (t + 1)))
  | none =>
    let cond :=
      match op with
      | .lt => Cond.lt (tempReg P t) (tempReg P (t + 1))
      | _ => Cond.eq (tempReg P t) (tempReg P (t + 1))
    .branch cond (.op (.const (tempReg P t) 1)) (.op (.const (tempReg P t) 0))

/-- Compile expression `e` of procedure `f` into `tempReg P t`. -/
def compileExpr (mode : CompileMode) (P : Program) (f : ℕ) :
    Expr → ℕ → Code .standard (numRegs P)
  | .const k, t =>
    .seq (.op (.const (tempReg P t) k)) (maybeCheck mode P (tempReg P t))
  | .reg r, t =>
    .op (.copy (tempReg P t) (procReg P f r))
  | .load a, t =>
    .seq (compileExpr mode P f a t)
      (.seq (.op (.bin .add (tempReg P t) (tempReg P t) (regOne P)))
        (.op (.load (tempReg P t) (tempReg P t))))
  | .bin op a b, t =>
    .seq (.seq (compileExpr mode P f a t) (compileExpr mode P f b (t + 1)))
      (.seq (compileBinCore P op t) (maybeCheck mode P (tempReg P t)))

/-- Populate `k` registers `procReg P g i .. i + k - 1`: evaluate `args`, then zero the rest. -/
def compileArgs (mode : CompileMode) (P : Program) (f g : ℕ) :
    List Expr → ℕ → ℕ → Code .standard (numRegs P)
  | [], _, 0 => codeNop P
  | [], i, k + 1 =>
    .seq (.op (.const (procReg P g i) 0)) (compileArgs mode P f g [] (i + 1) k)
  | e :: es, i, k + 1 =>
    .seq (.seq (compileExpr mode P f e 0) (.op (.copy (procReg P g i) (tempReg P 0))))
      (compileArgs mode P f g es (i + 1) k)
  | _ :: _, _, 0 => codeNop P

/-- Compile a statement of procedure `f`, using `cc g` for calls to procedure `g`. -/
def compileStmtAux (mode : CompileMode) (P : Program) (cc : ℕ → Code .standard (numRegs P))
    (f : ℕ) : Stmt → Code .standard (numRegs P)
  | .nop => codeNop P
  | .assign r e =>
    .seq (compileExpr mode P f e 0) (.op (.copy (procReg P f r) (tempReg P 0)))
  | .store a e =>
    .seq (compileExpr mode P f a 0)
      (.seq (compileExpr mode P f e 1)
        (.seq (.op (.bin .add (tempReg P 0) (tempReg P 0) (regOne P)))
          (.op (.store (tempReg P 0) (tempReg P 1)))))
  | .rand r =>
    match mode with
    | .det => .op (.const (procReg P f r) 0)
    | .rand => .rand (procReg P f r) (regMask P)
  | .seq s t =>
    .seq (compileStmtAux mode P cc f s)
      (.branch (.eq (regRetFlag P) (regZero P)) (compileStmtAux mode P cc f t) (codeNop P))
  | .cond e s t =>
    .seq (compileExpr mode P f e 0)
      (.branch (.eq (tempReg P 0) (regZero P))
        (compileStmtAux mode P cc f t) (compileStmtAux mode P cc f s))
  | .loop e body =>
    .seq (.op (.const (tempReg P 0) 1))
      (.loop (.lt (regZero P) (tempReg P 0))
        (.seq (compileExpr mode P f e 0)
          (.branch (.lt (regZero P) (tempReg P 0))
            (.seq (compileStmtAux mode P cc f body)
              (.op (.bin .sub (tempReg P 0) (regOne P) (regRetFlag P))))
            (codeNop P))))
  | .call r g args =>
    if mode = .rand ∧ ¬g < P.procs.length then codeFault P else
      .seq (compileArgs mode P f g args 0 (progBound P))
        (.seq (cc g)
          (.seq (.op (.copy (procReg P f r) (regRetVal P)))
            (.seq (.op (.const (regRetFlag P) 0)) (.op (.const (regRetVal P) 0)))))
  | .ret e =>
    .seq (compileExpr mode P f e 0)
      (.seq (.op (.copy (regRetVal P) (tempReg P 0))) (.op (.const (regRetFlag P) 1)))

/-- Compile procedure `f` with inlining depth `d`. -/
def compileProcAt (mode : CompileMode) (P : Program) : ℕ → ℕ → Code .standard (numRegs P)
  | 0, _ => modeFault mode P
  | d + 1, f =>
    match P.procs[f]? with
    | none => modeFault mode P
    | some body => compileStmtAux mode P (compileProcAt mode P d) f body

/-- Complete structured `Cslib.WordRAM` program for `P`. -/
def compileProgramCode (mode : CompileMode) (P : Program) : Code .standard (numRegs P) :=
  .seq (.seq (prologue mode P) (.op (.load (procReg P 0 0) (regZero P))))
    (.seq (maybeCheck mode P (procReg P 0 0))
      (.seq (compileProcAt mode P P.procs.length 0) (.op (.store (regZero P) (regRetVal P)))))

/-- Assembled flat `Cslib.WordRAM` program for `P`, halting with address `0` (`regZero P`). -/
def compileProgram (mode : CompileMode) (P : Program) :
    Cslib.WordRAM.Program .standard (numRegs P) :=
  (compileProgramCode mode P).program (regZero P)

/-! ## `IsRandFree` and `¬ReadsWidth` in deterministic mode -/

private abbrev DetClean {r : ℕ} (c : Code .standard r) : Prop :=
  c.IsRandFree ∧ ¬c.ReadsWidth

local macro "det_clean" : tactic =>
  `(tactic| simp [DetClean, codeNop, maybeCheck, modeFault, prologue, compileBinCore,
    Code.IsRandFree, Code.ReadsWidth, Op.ReadsWidth, Op.bin, *])

private theorem compileExpr_detClean (P : Program) (f : ℕ) (e : Expr) (t : ℕ) :
    DetClean (compileExpr .det P f e t) := by
  induction e generalizing t with
  | const _ | reg _ => unfold compileExpr; det_clean
  | load _ ih => have := ih t; unfold compileExpr; det_clean
  | bin op _ _ iha ihb =>
    have := iha t
    have := ihb (t + 1)
    cases h : toCslibBinOp op <;> (unfold compileExpr; det_clean)

private theorem compileArgs_detClean (P : Program) (f g : ℕ) (args : List Expr) (i k : ℕ) :
    DetClean (compileArgs .det P f g args i k) := by
  induction k generalizing args i with
  | zero => cases args <;> (unfold compileArgs; det_clean)
  | succ _ ih =>
    cases args with
    | nil => have := ih [] (i + 1); unfold compileArgs; det_clean
    | cons e es =>
      have := compileExpr_detClean P f e 0
      have := ih es (i + 1)
      unfold compileArgs
      det_clean

private theorem compileStmtAux_detClean (P : Program) {cc : ℕ → Code .standard (numRegs P)}
    (hc : ∀ g, DetClean (cc g)) (f : ℕ) (s : Stmt) :
    DetClean (compileStmtAux .det P cc f s) := by
  induction s <;> simp [DetClean, compileStmtAux, codeNop, Code.IsRandFree, Code.ReadsWidth,
    Op.ReadsWidth, Op.bin, compileExpr_detClean, compileArgs_detClean, *]

private theorem compileProcAt_detClean (P : Program) (d f : ℕ) :
    DetClean (compileProcAt .det P d f) := by
  induction d generalizing f with
  | zero => unfold compileProcAt; det_clean
  | succ _ ih =>
    unfold compileProcAt
    cases P.procs[f]? with
    | none => det_clean
    | some body => exact compileStmtAux_detClean P ih f body

private theorem compileProgramCode_detClean (P : Program) :
    DetClean (compileProgramCode .det P) := by
  have := compileProcAt_detClean P P.procs.length 0
  unfold compileProgramCode
  det_clean

/-- The deterministic compiled structured program contains no `rand` instructions. -/
theorem compileProgramCode_isRandFree (P : Program) : (compileProgramCode .det P).IsRandFree :=
  (compileProgramCode_detClean P).1

/-- The deterministic compiled flat program contains no `rand` instructions. -/
theorem compileProgram_isRandFree (P : Program) : (compileProgram .det P).IsRandFree :=
  Code.isRandFree_program.mpr (compileProgramCode_detClean P).1

/-- The deterministic compiled flat program never reads the word size `w`. -/
theorem compileProgram_not_readsWidth (P : Program) : ¬(compileProgram .det P).ReadsWidth :=
  Code.not_readsWidth_program (compileProgramCode_detClean P).2 (regZero P)

end WordRAMCslib.ToCslib
