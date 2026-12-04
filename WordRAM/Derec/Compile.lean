module

public import WordRAM.Space

/-!
# Compiler from recursive programs to non-recursive programs

This file defines the compiler `compileHost : Program → Program` that removes recursion from any
guest program `Q`. The compiled host program has a single procedure (procedure `0`) with no `call`
statements, so it trivially satisfies `Program.IsNonRecursive` (`compileHost_isNonRecursive`).

How `compileHost Q` works at word size `w + 1` when `Q` runs at word size `w`:
* **Memory layout.** Guest memory cell `a` lives at even host address `2 * a`. Odd host addresses
  hold the simulated call stack of frames.
* **Frames.** Let `R = Q.regBound` (at least `1`, bounding every register index and call arity in
  `Q`) and `F = R + 2`. Frame `d` starts at `sp = 2 * F * d` and uses the `F` odd cells
  `sp + 1` (saved return label, `0` for frame `0`), `sp + 3` (saved destination register offset
  `2 * r + 5` in the caller), and `sp + 2 * r + 5` (guest register `r < R`).
* **Flattening.** Each procedure body of `Q` is flattened into a list of atomic instructions
  `Instr` with 1-based labels (`0` is the halt sentinel), followed by a trailing `ret 0` for
  procedures that end normally.
* **Host procedure `0`.** Uses six host registers (`0..5`), moves the input to even cells,
  initializes frame `0`, runs a `while (pc ≠ 0)` dispatch loop over the flattened instructions,
  moves the output from even cells back to `0, 1, …`, and returns the output length.
-/

@[expose] public section

namespace WordRAM.Derec

open WordRAM

/-! ### Host registers -/

/-- Host register holding the input length at entry. -/
def regLen : ℕ := 0

/-- Host register holding the current instruction label (`0` means halt). -/
def regPC : ℕ := 1

/-- Host register holding the base address `2 * F * depth` of the active frame. -/
def regSP : ℕ := 2

/-- Host scratch register holding expression values, random words, return values, and loop indices. -/
def regVal : ℕ := 3

/-- Host scratch register holding callee frame addresses, return labels, and loop indices. -/
def regTmp : ℕ := 4

/-- Host scratch register holding the caller's destination register offset during return. -/
def regOff : ℕ := 5

/-! ### Register bounds and frame size -/

/-- Strict upper bound on register indices referenced in an expression. -/
def exprRegBound : Expr → ℕ
  | .const _ => 0
  | .reg r => r + 1
  | .load a => exprRegBound a
  | .bin _ a b => max (exprRegBound a) (exprRegBound b)

/-- Strict upper bound on register indices referenced in an argument list. -/
def argsRegBound : List Expr → ℕ
  | [] => 0
  | e :: es => max (exprRegBound e) (argsRegBound es)

/-- Strict upper bound on register indices and call arities in a statement. -/
def stmtRegBound : Stmt → ℕ
  | .nop => 0
  | .assign r e => max (r + 1) (exprRegBound e)
  | .store a e => max (exprRegBound a) (exprRegBound e)
  | .rand r => r + 1
  | .seq s t => max (stmtRegBound s) (stmtRegBound t)
  | .cond e s t => max (exprRegBound e) (max (stmtRegBound s) (stmtRegBound t))
  | .loop e b => max (exprRegBound e) (stmtRegBound b)
  | .call r _ args => max (r + 1) (max args.length (argsRegBound args))
  | .ret e => exprRegBound e

/-- Number of guest registers kept per frame (at least `1`, so register `0` always has a slot). -/
def progRegBound (Q : Program) : ℕ :=
  max 1 (Q.procs.foldr (fun s acc => max (stmtRegBound s) acc) 0)

/-- Number of odd cells per stack frame: return label, return register offset, and `R` registers. -/
def frameSize (R : ℕ) : ℕ := R + 2

theorem one_le_progRegBound (Q : Program) : 1 ≤ progRegBound Q :=
  Nat.le_max_left 1 _

theorem stmtRegBound_le_progRegBound {Q : Program} {f : ℕ} {body : Stmt}
    (h : Q.procs[f]? = some body) : stmtRegBound body ≤ progRegBound Q := by
  have hmem : body ∈ Q.procs := List.mem_of_getElem? h
  have hfold : ∀ (ps : List Stmt), body ∈ ps →
      stmtRegBound body ≤ ps.foldr (fun s acc => max (stmtRegBound s) acc) 0 := by
    intro ps hm
    induction ps with
    | nil => cases hm
    | cons p ps ih =>
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp hm with rfl | hm'
      · exact Nat.le_max_left _ _
      · exact le_trans (ih hm') (Nat.le_max_right _ _)
  exact le_trans (hfold Q.procs hmem) (Nat.le_max_right _ _)

/-! ### Flattened instructions -/

/-- Atomic instructions of the flattened control-flow graph. Labels are 1-based; label `0` halts. -/
inductive Instr
  | nop (next : ℕ)
  | assign (r : ℕ) (e : Expr) (next : ℕ)
  | store (addr val : Expr) (next : ℕ)
  | rand (r : ℕ) (next : ℕ)
  | branch (e : Expr) (lTrue lFalse : ℕ)
  | call (r f : ℕ) (args : List Expr) (next : ℕ)
  | ret (e : Expr)
  deriving Repr

/-- Number of instructions emitted for a statement. -/
def stmtLen : Stmt → ℕ
  | .nop => 1
  | .assign _ _ => 1
  | .store _ _ => 1
  | .rand _ => 1
  | .call _ _ _ => 1
  | .ret _ => 1
  | .seq s t => stmtLen s + stmtLen t
  | .cond _ s t => 1 + stmtLen s + stmtLen t
  | .loop _ b => 1 + stmtLen b

theorem one_le_stmtLen (s : Stmt) : 1 ≤ stmtLen s := by
  induction s with
  | seq s t ihs _ => simp only [stmtLen]; omega
  | cond _ s t _ _ => simp only [stmtLen]; omega
  | loop _ _ _ => simp only [stmtLen]; omega
  | _ => simp [stmtLen]

/-- Number of instructions emitted for a procedure body (body plus trailing `ret 0`). -/
def procLen (s : Stmt) : ℕ := stmtLen s + 1

/-- Starting 1-based label of procedure `f` in the flattened program. -/
def procEntry (procs : List Stmt) (f : ℕ) : ℕ :=
  1 + ((procs.take f).map procLen).sum

theorem one_le_procEntry (procs : List Stmt) (f : ℕ) : 1 ≤ procEntry procs f := by
  simp only [procEntry]; omega

/-- Flatten statement `s` starting at label `start`, with normal continuation label `next`. -/
def compileStmt (start next : ℕ) : Stmt → List Instr
  | .nop => [.nop next]
  | .assign r e => [.assign r e next]
  | .store a e => [.store a e next]
  | .rand r => [.rand r next]
  | .call r f args => [.call r f args next]
  | .ret e => [.ret e]
  | .seq s t =>
    let mid := start + stmtLen s
    compileStmt start mid s ++ compileStmt mid next t
  | .cond e s t =>
    let l1 := start + 1
    let l2 := start + 1 + stmtLen s
    [.branch e l1 l2] ++ compileStmt l1 next s ++ compileStmt l2 next t
  | .loop e b =>
    let lb := start + 1
    [.branch e lb next] ++ compileStmt lb start b

@[simp]
theorem compileStmt_length (start next : ℕ) (s : Stmt) :
    (compileStmt start next s).length = stmtLen s := by
  induction s generalizing start next with
  | seq s t ihs iht =>
    simp [compileStmt, stmtLen, ihs, iht]
  | cond e s t ihs iht =>
    simp [compileStmt, stmtLen, ihs, iht]; omega
  | loop e b ihb =>
    simp [compileStmt, stmtLen, ihb]; omega
  | _ => simp [compileStmt, stmtLen]

/-- Flatten a list of procedure bodies starting at label `start`. -/
def compileProcsAux : ℕ → List Stmt → List Instr
  | _, [] => []
  | start, body :: rest =>
    compileStmt start (start + stmtLen body) body ++ [.ret (.const 0)] ++
      compileProcsAux (start + procLen body) rest

theorem compileProcsAux_length (start : ℕ) (procs : List Stmt) :
    (compileProcsAux start procs).length = (procs.map procLen).sum := by
  induction procs generalizing start with
  | nil => simp [compileProcsAux]
  | cons body rest ih =>
    simp [compileProcsAux, procLen, ih]; omega

/-- The flattened instruction list of program `Q`. -/
def compileProg (Q : Program) : List Instr :=
  compileProcsAux 1 Q.procs

/-! ### Code placement predicate `CodeAt` -/

/-- `CodeAt code start instrs` says that `instrs` appears verbatim in `code` starting at 1-based
label `start`. -/
def CodeAt (code : List Instr) (start : ℕ) (instrs : List Instr) : Prop :=
  1 ≤ start ∧ ∀ i (hi : i < instrs.length), code[start - 1 + i]? = some instrs[i]

theorem CodeAt.self (code : List Instr) : CodeAt code 1 code :=
  ⟨le_rfl, fun i hi => by simp [hi]⟩

theorem CodeAt.get {code : List Instr} {start : ℕ} {instr : Instr} {rest : List Instr}
    (h : CodeAt code start (instr :: rest)) : code[start - 1]? = some instr := by
  have h0 := h.2 0 (by simp)
  simpa using h0

theorem CodeAt.left {code : List Instr} {start : ℕ} {xs ys : List Instr}
    (h : CodeAt code start (xs ++ ys)) : CodeAt code start xs := by
  refine ⟨h.1, fun i hi => ?_⟩
  have h1 := h.2 i (by simp; omega)
  rwa [List.getElem_append_left hi] at h1

theorem CodeAt.right {code : List Instr} {start : ℕ} {xs ys : List Instr}
    (h : CodeAt code start (xs ++ ys)) : CodeAt code (start + xs.length) ys := by
  refine ⟨by have := h.1; omega, fun i hi => ?_⟩
  have h1 := h.2 (xs.length + i) (by simp; omega)
  have hidx : start + xs.length - 1 + i = start - 1 + (xs.length + i) := by have := h.1; omega
  rw [hidx, h1, List.getElem_append_right (Nat.le_add_right xs.length i)]
  simp

theorem CodeAt.end_le {code : List Instr} {start : ℕ} {instrs : List Instr}
    (h : CodeAt code start instrs) (hne : 0 < instrs.length) :
    start - 1 + instrs.length ≤ code.length := by
  have hlast := h.2 (instrs.length - 1) (by omega)
  have hlt : start - 1 + (instrs.length - 1) < code.length := by
    by_contra hge
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hlast
    cases hlast
  omega

theorem codeAt_compileProcsAux {code : List Instr} {start : ℕ} {procs : List Stmt}
    (h : CodeAt code start (compileProcsAux start procs)) {f : ℕ} {body : Stmt}
    (hf : procs[f]? = some body) :
    CodeAt code (start + ((procs.take f).map procLen).sum)
      (compileStmt (start + ((procs.take f).map procLen).sum)
        (start + ((procs.take f).map procLen).sum + stmtLen body) body ++ [.ret (.const 0)]) := by
  induction procs generalizing start f with
  | nil => simp at hf
  | cons p rest ih =>
    cases f with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hf
      subst hf
      simp only [List.take_zero, List.map_nil, List.sum_nil, add_zero]
      exact h.left
    | succ f =>
      simp only [List.getElem?_cons_succ] at hf
      have hr := h.right
      have hlen : (compileStmt start (start + stmtLen p) p ++ [Instr.ret (.const 0)]).length =
          procLen p := by
        simp [procLen]
      rw [hlen] at hr
      have hih := ih hr hf
      have hsum : start + ((p :: rest).take (f + 1) |>.map procLen).sum =
          start + procLen p + ((rest.take f).map procLen).sum := by
        simp [Nat.add_assoc]
      rwa [hsum]

/-- Every procedure `f` of `Q` sits at label `procEntry Q.procs f` in `compileProg Q`. -/
theorem codeAt_compileProg (Q : Program) {f : ℕ} {body : Stmt}
    (hf : Q.procs[f]? = some body) :
    CodeAt (compileProg Q) (procEntry Q.procs f)
      (compileStmt (procEntry Q.procs f) (procEntry Q.procs f + stmtLen body) body ++
        [.ret (.const 0)]) :=
  codeAt_compileProcsAux (CodeAt.self (compileProg Q)) hf

theorem procEntry_add_stmtLen_le (Q : Program) {f : ℕ} {body : Stmt}
    (hf : Q.procs[f]? = some body) :
    procEntry Q.procs f + stmtLen body ≤ (compileProg Q).length := by
  have hc := codeAt_compileProg Q hf
  have hend := hc.end_le (by simp)
  have h1 := hc.1
  simp only [List.length_append, compileStmt_length, List.length_singleton] at hend
  omega

/-! ### Expression translation -/

/-- Translate a guest expression to a host expression reading even cells for guest memory and
the active frame at `regSP` for guest registers `< R`. -/
def trExpr (R : ℕ) : Expr → Expr
  | .const k => .const k
  | .reg r => if r < R then .load (.bin .add (.reg regSP) (.const (2 * r + 5))) else .const 0
  | .load a => .load (.bin .mul (.const 2) (trExpr R a))
  | .bin op a b => .bin op (trExpr R a) (trExpr R b)

theorem trExpr_size_le (R : ℕ) (e : Expr) : (trExpr R e).size ≤ 4 * e.size := by
  induction e with
  | const _ => simp [trExpr, Expr.size]
  | reg r =>
    simp only [trExpr, Expr.size]
    split_ifs <;> simp [Expr.size]
  | load a ih =>
    simp only [trExpr, Expr.size]; omega
  | bin op a b iha ihb =>
    simp only [trExpr, Expr.size]; omega

/-! ### Emitting host statements -/

/-- Evaluate guest arguments `args` in the caller's frame (`regSP`) and store them into registers
`i, i + 1, …` of the callee's frame at `regTmp`. -/
def emitArgs (R : ℕ) : List Expr → ℕ → Stmt
  | [], _ => .nop
  | a :: as, i =>
    .seq (.store (.bin .add (.reg regTmp) (.const (2 * i + 5))) (trExpr R a))
      (emitArgs R as (i + 1))

/-- Zero `n` consecutive register slots starting at index `i` in the frame at `regTmp`. -/
def emitZeroRegs : ℕ → ℕ → Stmt
  | _, 0 => .nop
  | i, n + 1 =>
    .seq (.store (.bin .add (.reg regTmp) (.const (2 * i + 5))) (.const 0))
      (emitZeroRegs (i + 1) n)

/-- Emit the host statement for one flattened instruction `instr`. -/
def emitInstr (R : ℕ) (entry : ℕ → ℕ) : Instr → Stmt
  | .nop next => .assign regPC (.const next)
  | .assign r e next =>
    .seq (.store (.bin .add (.reg regSP) (.const (2 * r + 5))) (trExpr R e))
      (.assign regPC (.const next))
  | .store a e next =>
    .seq (.store (.bin .mul (.const 2) (trExpr R a)) (trExpr R e))
      (.assign regPC (.const next))
  | .rand r next =>
    .seq (.rand regVal)
      (.seq (.store (.bin .add (.reg regSP) (.const (2 * r + 5)))
          (.bin .div (.reg regVal) (.const 2)))
        (.assign regPC (.const next)))
  | .branch e lTrue lFalse =>
    .cond (trExpr R e) (.assign regPC (.const lTrue)) (.assign regPC (.const lFalse))
  | .call r f args next =>
    .seq (.assign regTmp (.bin .add (.reg regSP) (.const (2 * frameSize R))))
      (.seq (.store (.bin .add (.reg regTmp) (.const 1)) (.const next))
        (.seq (.store (.bin .add (.reg regTmp) (.const 3)) (.const (2 * r + 5)))
          (.seq (emitArgs R args 0)
            (.seq (emitZeroRegs args.length (R - args.length))
              (.seq (.assign regSP (.reg regTmp))
                (.assign regPC (.const (entry f))))))))
  | .ret e =>
    .seq (.assign regVal (trExpr R e))
      (.seq (.assign regTmp (.load (.bin .add (.reg regSP) (.const 1))))
        (.cond (.reg regTmp)
          (.seq (.assign regOff (.load (.bin .add (.reg regSP) (.const 3))))
            (.seq (.assign regSP (.bin .sub (.reg regSP) (.const (2 * frameSize R))))
              (.seq (.store (.bin .add (.reg regSP) (.reg regOff)) (.reg regVal))
                (.assign regPC (.reg regTmp)))))
          (.assign regPC (.const 0))))

/-- Dispatch on `regPC` through a chain of equality tests starting at label `l`. -/
def dispatchFrom (R : ℕ) (entry : ℕ → ℕ) : ℕ → List Instr → Stmt
  | _, [] => .nop
  | l, instr :: rest =>
    .cond (.bin .eq (.reg regPC) (.const l))
      (emitInstr R entry instr)
      (dispatchFrom R entry (l + 1) rest)

/-! ### Top-level host program -/

/-- Phase 1: move `regLen` input words from cells `0, …, n - 1` down to even cells
`0, 2, …, 2 * (n - 1)`. -/
def moveInput : Stmt :=
  .seq (.assign regVal (.reg regLen))
    (.loop (.reg regVal)
      (.seq (.assign regVal (.bin .sub (.reg regVal) (.const 1)))
        (.store (.bin .mul (.const 2) (.reg regVal)) (.load (.reg regVal)))))

/-- Phase 2: initialize frame `0` at `sp = 0` with `retLbl = 0`, `reg 0 = regLen`, remaining
registers `0`, and `regPC = entry0`. -/
def initFrame0 (R entry0 : ℕ) : Stmt :=
  .seq (.assign regSP (.const 0))
    (.seq (.assign regTmp (.const 0))
      (.seq (.store (.const 1) (.const 0))
        (.seq (.store (.const 3) (.const 0))
          (.seq (.store (.const 5) (.reg regLen))
            (.seq (emitZeroRegs 1 (R - 1))
              (.assign regPC (.const entry0)))))))

/-- Phase 3: main dispatch loop running until `regPC = 0`. -/
def mainLoop (Q : Program) : Stmt :=
  .loop (.reg regPC) (dispatchFrom (progRegBound Q) (procEntry Q.procs) 1 (compileProg Q))

/-- Phase 4: move `regVal` output words from even cells `0, 2, …, 2 * (l - 1)` to `0, …, l - 1`,
and return `regVal`. -/
def moveOutput : Stmt :=
  .seq (.assign regTmp (.const 0))
    (.seq (.loop (.bin .lt (.reg regTmp) (.reg regVal))
        (.seq (.store (.reg regTmp) (.load (.bin .mul (.const 2) (.reg regTmp))))
          (.assign regTmp (.bin .add (.reg regTmp) (.const 1)))))
      (.ret (.reg regVal)))

/-- The compiled body of procedure `0` of the host program. -/
def hostBody (Q : Program) : Stmt :=
  .seq moveInput
    (.seq (initFrame0 (progRegBound Q) (procEntry Q.procs 0))
      (.seq (mainLoop Q) moveOutput))

/-- The compiled host program without recursion: a single procedure (procedure `0`) containing no
`call` statements. -/
def compileHost (Q : Program) : Program :=
  ⟨[hostBody Q]⟩

/-! ### Non-recursiveness of the compiled host program -/

theorem not_calls_emitArgs (R : ℕ) (args : List Expr) (i j : ℕ) :
    ¬ (emitArgs R args i).Calls j := by
  induction args generalizing i with
  | nil => simp [emitArgs, Stmt.Calls]
  | cons a as ih => simp [emitArgs, Stmt.Calls, ih]

theorem not_calls_emitZeroRegs (i n j : ℕ) : ¬ (emitZeroRegs i n).Calls j := by
  induction n generalizing i with
  | zero => simp [emitZeroRegs, Stmt.Calls]
  | succ n ih => simp [emitZeroRegs, Stmt.Calls, ih]

theorem not_calls_emitInstr (R : ℕ) (entry : ℕ → ℕ) (instr : Instr) (j : ℕ) :
    ¬ (emitInstr R entry instr).Calls j := by
  cases instr <;> simp [emitInstr, Stmt.Calls, not_calls_emitArgs, not_calls_emitZeroRegs]

theorem not_calls_dispatchFrom (R : ℕ) (entry : ℕ → ℕ) (l : ℕ) (instrs : List Instr) (j : ℕ) :
    ¬ (dispatchFrom R entry l instrs).Calls j := by
  induction instrs generalizing l with
  | nil => simp [dispatchFrom, Stmt.Calls]
  | cons instr rest ih => simp [dispatchFrom, Stmt.Calls, not_calls_emitInstr, ih]

/-- The compiled host program has no `call` statements, hence is non-recursive. -/
theorem compileHost_isNonRecursive (Q : Program) : (compileHost Q).IsNonRecursive := by
  intro i s hs j hj
  simp only [compileHost] at hs
  cases i with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hs
    subst hs
    simp [hostBody, moveInput, initFrame0, mainLoop, moveOutput, Stmt.Calls,
      not_calls_emitZeroRegs, not_calls_dispatchFrom] at hj
  | succ i =>
    simp at hs

end WordRAM.Derec
