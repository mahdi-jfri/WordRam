module

public import WordRAMCslib.OfCslib.Width
public import WordRAMCslib.OurLib.RejSample
public import WordRAMCslib.Prob.Driven
public import CslibFrontier.Computability.WordRAM.ListOutput

/-!
# Single-step simulator from `Cslib.WordRAM` to `WordRAM`

Compiles a `Cslib.WordRAM.Program .standard r` into the `WordRAM` loop `simLoop` that dispatches
on `rPC` and simulates each instruction in place: `rMem0 = 0` holds `Cslib` cell `0`, memory cell
`a` holds cell `a + 1`, `rPC = 1`, `rWidth = 2`, `rLen = rMask = 3`, `rIdx = 4`, and
`rReg i = 5 + i.val`. `Instr.halt i` compiles directly to `extractOut (rReg i)` and returns out of
`simLoop`. Proves the structural properties of `simLoop`, the word-size prologue `runs_setWidth`,
forward and backward output extraction (`runs_extractOut`, `extractOut_inv`), and the unified
single-step correspondence `dispatch_step_spec`.
-/

public section

namespace WordRAMCslib.OfCslib

open WordRAM
open Cslib.WordRAM (Fits)

/-! ## Register layout and simulator definitions -/

/-- Register holding `Cslib` memory cell `0`. -/
abbrev rMem0 : ℕ := 0

/-- Register holding the `Cslib` program counter. -/
abbrev rPC : ℕ := 1

/-- Register holding the word size `w`. -/
abbrev rWidth : ℕ := 2

/-- Register holding the output length during `extractOut`. -/
abbrev rLen : ℕ := 3

/-- Register holding the word mask `2 ^ w - 1` during randomized simulation (aliases `rLen`). -/
abbrev rMask : ℕ := 3

/-- Scratch index register used by `extractOut`. -/
abbrev rIdx : ℕ := 4

/-- Register holding `Cslib` register `i`. -/
abbrev rReg {r : ℕ} (i : Fin r) : ℕ := 5 + i.val

@[simp] theorem update_rReg_of_lt (f : ℕ → ℕ) {k n v : ℕ} (h : k < 5) :
    Function.update f (5 + n) v k = f k :=
  Function.update_of_ne (by omega) v f

@[simp] theorem update_lt_rReg (f : ℕ → ℕ) {k n v : ℕ} (h : k < 5) :
    Function.update f k v (5 + n) = f (5 + n) :=
  Function.update_of_ne (by omega) v f

@[simp] theorem rWidth_lt : rWidth < 5 := by decide

@[simp] theorem rLen_lt : rLen < 5 := by decide

@[simp] theorem rIdx_lt : rIdx < 5 := by decide

/-- Map a `Cslib.WordRAM` binary operator to the matching `WordRAM.BinOp`. -/
def mapBinOp : Cslib.WordRAM.BinOp → BinOp
  | .add => .add
  | .sub => .sub
  | .mul => .mul
  | .div => .div
  | .mod => .mod
  | .and => .and
  | .or => .or
  | .xor => .xor
  | .shiftLeft => .shiftLeft
  | .shiftRight => .shiftRight

private theorem mapBinOp_eval (f : Cslib.WordRAM.BinOp) (x y : ℕ) :
    (mapBinOp f).eval x y = f.eval x y := by
  cases f <;> rfl

/-- Compile a `Cslib.WordRAM` branch condition into a `WordRAM.Expr`. -/
def compileCond {r : ℕ} : Cslib.WordRAM.Cond r → Expr
  | .eq i j => .bin .eq (.reg (rReg i)) (.reg (rReg j))
  | .lt i j => .bin .lt (.reg (rReg i)) (.reg (rReg j))

/-- Statement incrementing the simulated program counter `rPC`. -/
def incPC : Stmt :=
  .assign rPC (.bin .add (.reg rPC) (.const 1))

/-- Read simulated `Cslib` memory cell `regs addr` into register `dst`. -/
def loadCell (dst addr : ℕ) : Stmt :=
  .cond (.reg addr)
    (.assign dst (.load (.bin .sub (.reg addr) (.const 1))))
    (.assign dst (.reg rMem0))

/-- Compile a single `Cslib.WordRAM.Op` into a `WordRAM.Stmt`. -/
def compileOp {r : ℕ} : Cslib.WordRAM.Op .standard r → Stmt
  | .const d v => .assign (rReg d) (.const v)
  | .copy d s => .assign (rReg d) (.reg (rReg s))
  | .alu (.bin f) d args =>
    .assign (rReg d)
      (.bin (mapBinOp f) (.reg (rReg (args (0 : Fin 2)))) (.reg (rReg (args (1 : Fin 2)))))
  | .alu .width d _ => .assign (rReg d) (.reg rWidth)
  | .load d a => loadCell (rReg d) (rReg a)
  | .store a s =>
    .cond (.reg (rReg a))
      (.store (.bin .sub (.reg (rReg a)) (.const 1)) (.reg (rReg s)))
      (.assign rMem0 (.reg (rReg s)))

/-- Loop copying `rLen` output words from `rSrc + 0, …` down to memory `0, …`. -/
def copyOutLoop (rSrc : ℕ) : Stmt :=
  .loop (.bin .lt (.reg rIdx) (.reg rLen))
    (.seq
      (.store (.reg rIdx) (.load (.bin .add (.reg rSrc) (.reg rIdx))))
      (.assign rIdx (.bin .add (.reg rIdx) (.const 1))))

/-- Check `rSrc + rLen < 2 ^ w`, copy the output list to memory `0, …`, and return its length. -/
@[expose] def extractOut (rSrc : ℕ) : Stmt :=
  .seq (loadCell rLen rSrc)
    (.seq (.assign rIdx (.bin .add (.reg rSrc) (.reg rLen)))
      (.seq (.assign rIdx (.const 0))
        (.seq (copyOutLoop rSrc) (.ret (.reg rLen)))))

/-- Compile one `Cslib.WordRAM.Instr`; when `useRand` is true, `.rand` calls procedure `3`. -/
@[expose] def compileInstr {r : ℕ} (useRand : Bool) : Cslib.WordRAM.Instr .standard r → Stmt
  | .op o => .seq (compileOp o) incPC
  | .jump t => .assign rPC (.const t)
  | .branch c t => .cond (compileCond c) (.assign rPC (.const t)) incPC
  | .halt i => extractOut (rReg i)
  | .rand dst src =>
    if useRand then
      .seq (.call (rReg dst) 3 [.reg (rReg src), .reg rMask]) incPC
    else
      .call 0 4 []

/-- Dispatch chain executing instruction `rPC` of a `Cslib` program, or faulting at proc `4`. -/
@[expose] def dispatch {r : ℕ} (useRand : Bool) :
    ℕ → List (Cslib.WordRAM.Instr .standard r) → Stmt
  | _, [] => .call 0 4 []
  | k, instr :: rest =>
    .cond (.bin .eq (.reg rPC) (.const k))
      (compileInstr useRand instr)
      (dispatch useRand (k + 1) rest)

/-- Main simulation loop repeatedly dispatching on `rPC` until `extractOut` returns. -/
@[expose] def simLoop {r : ℕ} (useRand : Bool) (Q : Cslib.WordRAM.Program .standard r) : Stmt :=
  .loop (.const 1) (dispatch useRand 0 Q)

/-- Prologue calling procedure `1 = computeBitLen` and scaling or shifting it into `rWidth`. -/
@[expose] def setWidthStmt (c : ℕ) (isLin : Bool) : Stmt :=
  .seq (.call rWidth 1 [.reg rMem0])
    (.assign rWidth
      (if isLin then
        .bin .add (.reg rWidth) (.const c)
      else
        .bin .mul (.const c) (.reg rWidth)))

/-! ## Word-size threshold and structural properties -/

/-- Jump or branch target of an instruction, or `0` for non-control instructions. -/
def instrTarget {r : ℕ} : Cslib.WordRAM.Instr .standard r → ℕ
  | .jump t | .branch _ t => t
  | _ => 0

/-- Minimum word size guaranteeing all instruction indices and jump targets of `Q` fit in a word. -/
@[expose] def minWidth {r : ℕ} (Q : Cslib.WordRAM.Program .standard r) : ℕ :=
  Q.foldr (fun instr acc => max (instrTarget instr) acc) Q.length + 5

/-- At any word size `w ≥ minWidth Q`, both `Q.length + 2` and every jump target fit in `w` bits. -/
theorem minWidth_spec {r w : ℕ} {Q : Cslib.WordRAM.Program .standard r} (hw : minWidth Q ≤ w) :
    Q.length + 2 < 2 ^ w ∧ (∀ instr ∈ Q, instrTarget instr < 2 ^ w) := by
  have hfold : ∀ (xs : Cslib.WordRAM.Program .standard r) (init : ℕ),
      let M := xs.foldr (fun instr acc => max (instrTarget instr) acc) init
      init ≤ M ∧ ∀ instr ∈ xs, instrTarget instr ≤ M := fun xs init => by
    induction xs with
    | nil => exact ⟨le_rfl, fun _ h => nomatch h⟩
    | cons _ _ ih =>
      refine ⟨le_trans ih.1 (le_max_right _ _), fun _ hi => ?_⟩
      exact (List.mem_cons.mp hi).elim
        (fun h => h ▸ le_max_left _ _)
        (fun hx => le_trans (ih.2 _ hx) (le_max_right _ _))
  obtain ⟨hlen, hmem⟩ := hfold Q Q.length
  have hM : Q.foldr (fun instr acc => max (instrTarget instr) acc) Q.length + 2 < 2 ^ w :=
    lt_trans (by unfold minWidth at hw; omega) Nat.lt_two_pow_self
  exact ⟨by omega, fun instr hi => lt_of_le_of_lt (hmem instr hi) (by omega)⟩

/-- With `useRand = false`, `simLoop` uses no `rand` statements. -/
theorem simLoop_noRand {r : ℕ} (Q : Cslib.WordRAM.Program .standard r) :
    (simLoop false Q).NoRand := by
  change (dispatch false 0 Q).NoRand
  generalize (0 : ℕ) = k
  induction Q generalizing k with
  | nil => trivial
  | cons instr _ ih =>
    refine ⟨?_, ih (k + 1)⟩
    cases instr with
    | op o =>
      exact ⟨by cases o with | alu f _ _ => cases f <;> trivial | _ => trivial, trivial⟩
    | _ => simp [compileInstr, incPC, extractOut, loadCell, copyOutLoop, Stmt.NoRand]

/-- Every procedure call inside `simLoop` targets an index strictly greater than `0`. -/
theorem simLoop_calls {r : ℕ} {useRand : Bool} (Q : Cslib.WordRAM.Program .standard r) (j : ℕ)
    (h : (simLoop useRand Q).Calls j) : 0 < j := by
  suffices ∀ k, (dispatch useRand k Q).Calls j → 0 < j from this 0 h
  clear h
  intro k h
  induction Q generalizing k with
  | nil =>
    simp [dispatch, Stmt.Calls] at h
    omega
  | cons instr _ ih =>
    rcases h with h1 | h1
    · cases instr with
      | op o =>
        have hno : ¬(compileOp o).Calls j := by
          cases o with
          | alu f _ _ => cases f <;> simp [compileOp, Stmt.Calls]
          | _ => simp [compileOp, loadCell, Stmt.Calls]
        exact (hno (by simpa [compileInstr, incPC, Stmt.Calls] using h1)).elim
      | rand _ _ =>
        cases useRand <;> (simp [compileInstr, incPC, Stmt.Calls] at h1; omega)
      | _ => simp [compileInstr, incPC, extractOut, loadCell, copyOutLoop, Stmt.Calls] at h1
    · exact ih (k + 1) h1

/-- A program whose entry calls only indices `> 0` and whose helpers make no calls is
non-recursive. -/
theorem isNonRecursive_of_helpers {b0 : Stmt} {hs : List Stmt}
    (h0 : ∀ j, b0.Calls j → 0 < j) (hhs : ∀ s ∈ hs, ∀ j, ¬s.Calls j) :
    Program.IsNonRecursive ⟨b0 :: hs⟩ := fun i s hs_get j hc => by
  cases i with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hs_get
    exact h0 j (hs_get ▸ hc)
  | succ i =>
    simp only [List.getElem?_cons_succ] at hs_get
    exact absurd hc (hhs s (List.mem_of_getElem? hs_get) j)

/-! ## Simulation invariant and `Runs` helpers -/

/-- State correspondence between a `Cslib.WordRAM.State r` and the simulating `WordRAM.State`. -/
structure SimInv {r : ℕ} (s : Cslib.WordRAM.State r) (st : State) : Prop where
  /-- Register `rMem0` holds `Cslib` cell `0`. -/
  mem0 : st.regs rMem0 = s.data.mem 0
  /-- Memory cell `a` holds `Cslib` cell `a + 1`. -/
  memSucc : ∀ a, st.mem a = s.data.mem (a + 1)
  /-- Register `rReg i` holds `Cslib` register `i`. -/
  regs : ∀ i : Fin r, st.regs (rReg i) = s.data.regs i
  /-- Register `rPC` holds the `Cslib` program counter. -/
  pc : st.regs rPC = s.pc

/-- Auxiliary registers `rWidth` and `rMask` are preserved between two states. -/
abbrev KeepWM (st st' : State) : Prop :=
  st'.regs rWidth = st.regs rWidth ∧ st'.regs rMask = st.regs rMask

/-- `SimInv` holds on the initial states of both machines for any input list. -/
theorem simInv_startState {r : ℕ} (input : List ℕ) :
    SimInv (r := r) (.init input) (startState [input.length] (initMem input) 0) :=
  ⟨rfl, fun _ => rfl, fun i => by simp [startState]; rfl, rfl⟩

/-- Updating register `rReg dst` corresponds to `Data.set dst v`. -/
theorem SimInv.setReg {r : ℕ} {s : Cslib.WordRAM.State r} {st : State} (h : SimInv s st)
    (dst : Fin r) (v : ℕ) :
    SimInv ⟨s.pc, s.data.set dst v⟩ { st with regs := Function.update st.regs (rReg dst) v } :=
  ⟨by simp [h.mem0], h.memSucc,
    fun i => by simp [Function.update_apply, Fin.val_inj, h.regs], by simp [h.pc]⟩

/-- Updating `rPC` corresponds to updating the `Cslib` program counter. -/
theorem SimInv.setPC {r : ℕ} {s : Cslib.WordRAM.State r} {st : State} (h : SimInv s st)
    (pc' : ℕ) :
    SimInv ⟨pc', s.data⟩ { st with regs := Function.update st.regs rPC pc' } :=
  ⟨by simp [h.mem0], h.memSucc, fun i => by simp [h.regs], by simp⟩

/-- Updating an auxiliary register other than `rMem0` and `rPC` preserves `SimInv`. -/
theorem SimInv.setAux {r : ℕ} {s : Cslib.WordRAM.State r} {st : State} (h : SimInv s st)
    {k : ℕ} (hk0 : rMem0 ≠ k) (hk1 : rPC ≠ k) (hk5 : k < 5) (v : ℕ) :
    SimInv s { st with regs := Function.update st.regs k v } :=
  ⟨by simp [Function.update_of_ne hk0, h.mem0], h.memSucc,
    fun i => by simp [hk5, h.regs], by simp [Function.update_of_ne hk1, h.pc]⟩

/-- Direct introduction rule for `Runs` of `.assign`. -/
theorem runs_assign' {w : ℕ} {p : Program} {ω : ℕ → Bool} {r : ℕ} {e : Expr} {st : State}
    {v : ℕ} (h : e.eval w st = some v) :
    Runs w p ω (.assign r e) st .normal
      { st with regs := Function.update st.regs r v } (e.size + 1) :=
  runs_assign_iff.mpr ⟨v, h, rfl, rfl, rfl⟩

/-- Direct introduction rule for `Runs` of `.seq` when the first statement finishes normally. -/
theorem runs_seq' {w : ℕ} {p : Program} {ω : ℕ → Bool} {s₁ s₂ : Stmt} {st st₁ st₂ : State}
    {o : Outcome} {c₁ c₂ : ℕ} (h₁ : Runs w p ω s₁ st .normal st₁ c₁)
    (h₂ : Runs w p ω s₂ st₁ o st₂ c₂) :
    Runs w p ω (.seq s₁ s₂) st o st₂ (c₁ + c₂ + 1) :=
  runs_seq_iff.mpr (Or.inr ⟨st₁, c₁, c₂, h₁, h₂, rfl⟩)

/-- Given a run of `.seq s₁ s₂` and a normal run of `s₁`, extract the continuation run of `s₂`. -/
theorem runs_seq_inv_of {w : ℕ} {p : Program} {ω : ℕ → Bool} {s₁ s₂ : Stmt}
    {st st₁ st' : State} {o : Outcome} {c c₁ : ℕ}
    (h : Runs w p ω (.seq s₁ s₂) st o st' c) (h₁ : Runs w p ω s₁ st .normal st₁ c₁) :
    ∃ c₂, Runs w p ω s₂ st₁ o st' c₂ := by
  rcases runs_seq_iff.mp h with ⟨_, _, hr, -, -⟩ | ⟨_, _, _, hr, h₂, -⟩
  · exact absurd (h₁.det hr).1 (by simp)
  · obtain ⟨-, rfl, -⟩ := h₁.det hr
    exact ⟨_, h₂⟩

/-- `loadCell dst (rReg addr)` reads `s.data.mem (s.data.regs addr)` into `dst` in `≤ 7` steps. -/
private theorem runs_loadCell {r w : ℕ} {p : Program} {ω : ℕ → Bool} {s : Cslib.WordRAM.State r}
    {addr : Fin r} {dst : ℕ} {st : State} (hinv : SimInv s st)
    (hv_lt : s.data.regs addr < 2 ^ w) (h1 : 1 < 2 ^ w) :
    ∃ c, Runs w p ω (loadCell dst (rReg addr)) st .normal
      { st with regs := Function.update st.regs dst (s.data.mem (s.data.regs addr)) } c ∧
      c ≤ 7 := by
  by_cases ha : s.data.regs addr = 0
  · refine ⟨4, runs_cond_iff.mpr ⟨0, 2, by simp [Expr.eval, hinv.regs, ha], ?_, rfl⟩, by omega⟩
    simp only [↓reduceIte]
    exact runs_assign' (by simp [Expr.eval, hinv.mem0, ha])
  · have hmem : st.mem (s.data.regs addr - 1) = s.data.mem (s.data.regs addr) := by
      rw [hinv.memSucc, Nat.sub_add_cancel (Nat.pos_of_ne_zero ha)]
    refine ⟨7, runs_cond_iff.mpr ⟨s.data.regs addr, 5, by simp [Expr.eval, hinv.regs], ?_, rfl⟩,
      by omega⟩
    simp only [ha, ↓reduceIte]
    exact runs_assign'
      (by simp [Expr.eval, BinOp.eval, hinv.regs, h1, (by omega : s.data.regs addr - 1 < 2 ^ w),
        hmem])

/-- `setWidthStmt c isLin` stores `ws input` in `rWidth` in `O(n + Nat.log 2 w + 1)` steps. -/
theorem runs_setWidth {c : ℕ} {ws : List ℕ → ℕ} {isLin : Bool}
    (hws : ws = if isLin then WordRAM.linearWordSize c else WordRAM.wordSize c)
    {p : Program} (hp : p.procs[1]? = some computeBitLen) {input : List ℕ} {ω : ℕ → Bool}
    (hw1 : 1 ≤ ws input) (hfits : Cslib.WordRAM.InputFits (ws input) input) :
    let st₀ := startState [input.length] (initMem input) 0
    ∃ c_w, Runs (ws input) p ω (setWidthStmt c isLin) st₀ .normal
      { st₀ with regs := Function.update st₀.regs rWidth (ws input) } c_w ∧
      c_w ≤ 90 * (input.length + Nat.log 2 (ws input) + 1) + 7 := by
  intro st₀
  subst hws
  set w := (if isLin then WordRAM.linearWordSize c else WordRAM.wordSize c) input
  have hw_lt : w < 2 ^ w := Nat.lt_two_pow_self
  have ⟨hbw, hhc⟩ : bitLen input ≤ w ∧ c < 2 ^ w := by
    cases isLin <;>
      simp only [w, Bool.false_eq_true, ↓reduceIte, WordRAM.wordSize,
        WordRAM.linearWordSize, bitLen] at hw1 ⊢
    · have hc : 1 ≤ c := by
        by_contra h
        rw [show c = 0 by omega] at hw1
        simp at hw1
      exact ⟨Nat.le_mul_of_pos_left _ hc,
        lt_of_le_of_lt (Nat.le_mul_of_pos_right c (by omega)) Nat.lt_two_pow_self⟩
    · exact ⟨by omega, lt_of_le_of_lt (by omega) Nat.lt_two_pow_self⟩
  obtain ⟨c₁, hcall, hc₁⟩ :=
    runs_computeBitLen hp hbw hfits.1 fun a =>
      (Cslib.WordRAM.Data.Bounded.init (r := 0) hfits).2 (a + 1)
  have hmul : Runs w p ω
      (.assign rWidth
        (if isLin then .bin .add (.reg rWidth) (.const c) else .bin .mul (.const c) (.reg rWidth)))
      { st₀ with regs := Function.update st₀.regs rWidth (bitLen input) }
      .normal { st₀ with regs := Function.update st₀.regs rWidth w } 4 := by
    have hst : { st₀ with regs := Function.update st₀.regs rWidth w } =
        { ({ st₀ with regs := Function.update st₀.regs rWidth (bitLen input) }) with
          regs := Function.update (Function.update st₀.regs rWidth (bitLen input)) rWidth w } := by
      simp
    rw [hst]
    cases isLin <;> exact runs_assign' (by
      simp [Expr.eval, BinOp.eval, hhc]
      change (if w < 2 ^ w then some w else none) = some w
      simp [hw_lt])
  exact ⟨c₁ + 4 + 1, runs_seq' hcall hmul, by omega⟩

/-! ## Output extraction (forward and backward) -/

/-- Forward correctness of `extractOut`: copies `outputList` to memory `0, …` and returns its
length in at most `15 * out.length + 25` steps. -/
theorem runs_extractOut {r w : ℕ} {p : Program} {ω : ℕ → Bool} {s : Cslib.WordRAM.State r}
    {i : Fin r} {out : List ℕ} {st : State} (hinv : SimInv s st)
    (hout : Cslib.WordRAM.outputList s.data.mem (s.data.regs i) = out)
    (hfit : Fits w (s.data.regs i + out.length)) (h1 : 1 < 2 ^ w) :
    ∃ st' c, Runs w p ω (extractOut (rReg i)) st (.returned out.length) st' c ∧
      st'.pos = st.pos ∧ ListAt st'.mem 0 out ∧ c ≤ 15 * out.length + 25 := by
  have hfit_lt : s.data.regs i + out.length < 2 ^ w := hfit
  obtain ⟨hlen_eq, hblk⟩ := Cslib.WordRAM.outputList_eq_iff.mp hout
  obtain ⟨c₁, hrun₁, hc₁⟩ :=
    runs_loadCell (p := p) (ω := ω) (addr := i) (dst := rLen) hinv (by omega) h1
  let st₁ := { st with regs := Function.update st.regs rLen out.length }
  have hloop : ∀ (rem k : ℕ) (m : ℕ → ℕ) (hrem : k + rem = out.length),
      (∀ j (hj : j < k), m j = out[j]'(by omega)) →
      (∀ j (hj : j < out.length), k ≤ j → m (s.data.regs i + j) = out[j]) →
      ∃ st' c, Runs w p ω (copyOutLoop (rReg i)) ⟨m, Function.update st₁.regs rIdx k, st.pos⟩
          .normal st' c ∧
        st'.regs rLen = out.length ∧ st'.pos = st.pos ∧ ListAt st'.mem 0 out ∧
        c ≤ 15 * rem + 4 := by
    intro rem
    induction rem with
    | zero =>
      intro k m hrem hpref _
      obtain rfl : k = out.length := by omega
      exact ⟨_, 4, runs_loop_iff.mpr
        (Or.inl ⟨by simp [Expr.eval, BinOp.eval, st₁, (by omega : 0 < 2 ^ w)], rfl, rfl, rfl⟩),
        by simp [st₁], rfl, fun j hj => by simpa using hpref j hj, by omega⟩
    | succ rem ih =>
      intro k m hrem hpref hsuff
      have hklt : k < out.length := by omega
      let cur : State := ⟨m, Function.update st₁.regs rIdx k, st.pos⟩
      have hbody : Runs w p ω
          (.seq
            (.store (.reg rIdx) (.load (.bin .add (.reg (rReg i)) (.reg rIdx))))
            (.assign rIdx (.bin .add (.reg rIdx) (.const 1))))
          cur .normal
          ⟨Function.update m k (out[k]'hklt), Function.update st₁.regs rIdx (k + 1), st.pos⟩
          11 := by
        refine runs_seq' (c₁ := 6) (c₂ := 4)
          (st₁ := { cur with mem := Function.update m k (out[k]'hklt) }) ?_ ?_
        · exact runs_store_iff.mpr ⟨k, out[k]'hklt, by simp [cur, Expr.eval],
            by simp [cur, Expr.eval, BinOp.eval, st₁, hinv.regs,
              (by omega : s.data.regs i + k < 2 ^ w), hsuff k hklt le_rfl],
            rfl, rfl, rfl⟩
        · simpa [cur, Function.update_idem] using
            (runs_assign' (st := { cur with mem := Function.update m k (out[k]'hklt) })
              (r := rIdx) (e := .bin .add (.reg rIdx) (.const 1)) (v := k + 1)
              (by simp [cur, Expr.eval, BinOp.eval, h1, (by omega : k + 1 < 2 ^ w)]) :
              Runs w p ω _ _ _ _ 4)
      obtain ⟨st', c₂, hl, hLen', hpos', hlist, hc₂⟩ :=
        ih (k + 1) (Function.update m k (out[k]'hklt)) (by omega)
          (fun j hj => by
            simp only [Function.update_apply]
            split_ifs with h
            · subst h; rfl
            · exact hpref j (by omega))
          (fun j hj hkj => by
            simp [Function.update_of_ne (by omega : s.data.regs i + j ≠ k),
              hsuff j hj (by omega)])
      exact ⟨st', 3 + 11 + c₂ + 1, runs_loop_iff.mpr (Or.inr (Or.inr ⟨1, _, 11, c₂,
        by simp [Expr.eval, BinOp.eval, st₁, hklt, h1], one_ne_zero, hbody, hl, rfl⟩)),
        hLen', hpos', hlist, by omega⟩
  obtain ⟨st₄, c₄, hrun₄, hLen₄, hpos₄, hlist, hc₄⟩ :=
    hloop out.length 0 st.mem (Nat.zero_add _)
      (fun _ hj => absurd hj (Nat.not_lt_zero _))
      (fun j hj _ => by
        simpa [hinv.memSucc, Nat.add_assoc, Nat.add_comm 1 j] using hblk.get j hj)
  exact ⟨st₄, c₁ + (4 + (2 + (c₄ + 2 + 1) + 1) + 1) + 1,
    runs_seq' (by simpa [st₁, hlen_eq] using hrun₁)
      (runs_seq'
        (runs_assign' (st := st₁) (v := s.data.regs i + out.length)
          (by simp [Expr.eval, BinOp.eval, st₁, hinv.regs, hfit_lt]))
        (runs_seq' (by
            simpa [st₁, Function.update_idem] using
              (runs_assign'
                (st := { st₁ with
                  regs := Function.update st₁.regs rIdx (s.data.regs i + out.length) })
                (r := rIdx) (e := .const 0) (v := 0)
                (by simp [Expr.eval, (by omega : 0 < 2 ^ w)]) : Runs w p ω _ _ _ _ 2))
          (runs_seq' hrun₄
            (runs_ret_iff.mpr ⟨out.length, by simp [Expr.eval, hLen₄], rfl, rfl, rfl⟩)))),
    hpos₄, hlist, by omega⟩

/-- Backward inversion of `extractOut`: any terminating run proves `Fits w (v + l.length)` and
produces `l = outputList s.data.mem v` at memory `0, …`. -/
theorem extractOut_inv {r w : ℕ} {p : Program} {ω : ℕ → Bool} {s : Cslib.WordRAM.State r}
    {i : Fin r} {st st' : State} {o : Outcome} {c : ℕ} (hinv : SimInv s st)
    (hv_fit : Fits w (s.data.regs i)) (h1 : 1 < 2 ^ w)
    (hrun : Runs w p ω (extractOut (rReg i)) st o st' c) :
    let l := Cslib.WordRAM.outputList s.data.mem (s.data.regs i)
    o = .returned l.length ∧ Fits w (s.data.regs i + l.length) ∧ ListAt st'.mem 0 l := by
  intro l
  obtain ⟨_, hread, -⟩ :=
    runs_loadCell (p := p) (ω := ω) (addr := i) (dst := rLen) hinv hv_fit h1
  obtain ⟨_, hrest⟩ := runs_seq_inv_of hrun hread
  rcases runs_seq_iff.mp hrest with ⟨_, _, hr2, -, -⟩ | ⟨_, _, _, hr2, -, -⟩
  · exact absurd (runs_assign_iff.mp hr2).choose_spec.2.1 (by simp)
  · obtain ⟨_, hev, -, -, -⟩ := runs_assign_iff.mp hr2
    simp [Expr.eval, BinOp.eval, hinv.regs] at hev
    have hlt : s.data.regs i + s.data.mem (s.data.regs i) < 2 ^ w := by
      by_contra h
      simp [h] at hev
    have hfit : Fits w (s.data.regs i + l.length) := by
      simpa [l, Cslib.WordRAM.length_outputList, Cslib.WordRAM.fits_iff] using hlt
    obtain ⟨_, _, hfwd, -, hlist, -⟩ :=
      runs_extractOut (p := p) (ω := ω) hinv (out := l) rfl hfit h1
    obtain ⟨rfl, rfl, -⟩ := hrun.det hfwd
    exact ⟨rfl, hfit, hlist⟩

/-! ## Op simulation, dispatch, and unified single-step correspondence -/

/-- Exact specification of `compileOp o`: succeeds in at most 7 steps iff `o.eval w s.data` is
`some y`, and diverges when `o.eval w s.data = none`. -/
private theorem compileOp_spec {r w : ℕ} {p : Program} {ω : ℕ → Bool}
    {o : Cslib.WordRAM.Op .standard r} {s : Cslib.WordRAM.State r} {st : State}
    (hwidth : ¬o.ReadsWidth ∨ st.regs rWidth = w) (hb : s.data.Bounded w)
    (hinv : SimInv s st) (h1 : 1 < 2 ^ w) :
    match o.eval w s.data with
    | some y =>
      ∃ st' c, Runs w p ω (compileOp o) st .normal st' c ∧
        SimInv ⟨s.pc, y⟩ st' ∧ KeepWM st st' ∧ st'.pos = st.pos ∧ c ≤ 7
    | none => ∀ o' st' c, ¬Runs w p ω (compileOp o) st o' st' c := by
  rcases o with ⟨dst, v⟩ | ⟨dst, src⟩ | ⟨op | _, dst, args⟩ | ⟨dst, addr⟩ | ⟨addr, src⟩
  · simp only [Cslib.WordRAM.Op.eval_const, Cslib.WordRAM.Data.put]
    split_ifs with hv
    · exact ⟨_, 2, runs_assign' (by simp [Expr.eval, Cslib.WordRAM.Fits] at hv ⊢; exact hv),
        hinv.setReg dst v, ⟨by simp, by simp⟩, rfl, by omega⟩
    · intro _ _ _ hr
      obtain ⟨_, hev, -, -, -⟩ := runs_assign_iff.mp hr
      simp [Expr.eval, Cslib.WordRAM.Fits] at hv hev
      omega
  · simp only [Cslib.WordRAM.Op.eval_copy]
    exact ⟨_, 2, runs_assign' (by simp [Expr.eval, hinv.regs]),
      hinv.setReg dst _, ⟨by simp, by simp⟩, rfl, by omega⟩
  · simp only [Cslib.WordRAM.Op.eval_alu, Cslib.WordRAM.StandardOp.eval,
      Option.bind_some, Cslib.WordRAM.Data.put]
    split_ifs with hv
    · exact ⟨_, 4, runs_assign' (by simp [Expr.eval, hinv.regs, mapBinOp_eval]; exact ⟨hv, rfl⟩),
        hinv.setReg dst _, ⟨by simp, by simp⟩, rfl, by omega⟩
    · intro _ _ _ hr
      obtain ⟨_, hev, -, -, -⟩ := runs_assign_iff.mp hr
      simp only [Expr.eval, hinv.regs, mapBinOp_eval] at hev
      split_ifs at hev with hlt
      exact hv hlt
  · have hwreg : st.regs rWidth = w := hwidth.resolve_left (· rfl)
    simp only [Cslib.WordRAM.Op.eval_alu, Cslib.WordRAM.StandardOp.eval,
      Option.bind_some, Cslib.WordRAM.Data.put, Cslib.WordRAM.fits_self, ↓reduceIte]
    exact ⟨_, 2, runs_assign' (by simp [Expr.eval, hwreg]),
      hinv.setReg dst w, ⟨by simp, by simp⟩, rfl, by omega⟩
  · simp only [Cslib.WordRAM.Op.eval_load]
    obtain ⟨c, hrun, hc⟩ :=
      runs_loadCell (p := p) (ω := ω) (dst := rReg dst) hinv (hb.1 addr) h1
    exact ⟨_, c, hrun, hinv.setReg dst _, ⟨by simp, by simp⟩, rfl, hc⟩
  · simp only [Cslib.WordRAM.Op.eval_store]
    by_cases ha : s.data.regs addr = 0
    · refine ⟨{ st with regs := Function.update st.regs rMem0 (s.data.regs src) }, 4,
        runs_cond_iff.mpr ⟨0, 2, by simp [Expr.eval, hinv.regs, ha], ?_, rfl⟩,
        ⟨by simp [ha], fun a => by simp [ha, hinv.memSucc],
          fun i => by simp [hinv.regs], by simp [hinv.pc]⟩,
        ⟨by simp, by simp⟩, rfl, by omega⟩
      simp only [↓reduceIte]
      exact runs_assign' (by simp [Expr.eval, hinv.regs])
    · have ha_lt : s.data.regs addr < 2 ^ w := hb.1 addr
      refine ⟨{ st with mem := Function.update st.mem (s.data.regs addr - 1) (s.data.regs src) },
        7, runs_cond_iff.mpr ⟨s.data.regs addr, 5, by simp [Expr.eval, hinv.regs], ?_, rfl⟩,
        ⟨by simp [Function.update_of_ne (Ne.symm ha), hinv.mem0],
          fun a => by
            simp [Function.update_apply, hinv.memSucc,
              show a = s.data.regs addr - 1 ↔ a + 1 = s.data.regs addr by omega],
          hinv.regs, hinv.pc⟩,
        ⟨rfl, rfl⟩, rfl, by omega⟩
      simp only [ha, ↓reduceIte]
      exact runs_store_iff.mpr ⟨s.data.regs addr - 1, s.data.regs src,
        by simp [Expr.eval, BinOp.eval, hinv.regs, h1, (by omega : s.data.regs addr - 1 < 2 ^ w)],
        by simp [Expr.eval, hinv.regs], rfl, rfl, rfl⟩

/-- Exact characterization of `Runs` for the `dispatch` chain. -/
theorem runs_dispatch_iff {r w : ℕ} {p : Program} {ω : ℕ → Bool} {useRand : Bool} {k pc : ℕ}
    {ins : List (Cslib.WordRAM.Instr .standard r)} {st st' : State} {o : Outcome} {c : ℕ}
    (hk : k + ins.length < 2 ^ w) (h1 : 1 < 2 ^ w) (hpc : st.regs rPC = pc) (hle : k ≤ pc) :
    Runs w p ω (dispatch useRand k ins) st o st' c ↔
      match ins[pc - k]? with
      | some instr =>
        ∃ c', c = c' + 4 * (pc - k + 1) ∧ Runs w p ω (compileInstr useRand instr) st o st' c'
      | none =>
        ∃ c', c = c' + 4 * ins.length ∧ Runs w p ω (.call 0 4 []) st o st' c' := by
  induction ins generalizing k c with
  | nil => simp [dispatch]
  | cons hd tl ih =>
    have hk_lt : k < 2 ^ w := by simp at hk; omega
    simp only [dispatch, runs_cond_iff, Expr.size]
    by_cases hpk : pc = k
    · subst hpk
      have hev : (Expr.bin .eq (.reg rPC) (.const pc)).eval w st = some 1 := by
        simp [Expr.eval, BinOp.eval, hpc, hk_lt, h1]
      simp only [hev, Option.some.injEq, Nat.sub_self, List.getElem?_cons_zero]
      exact ⟨fun ⟨_, c₁, h, hr, hc⟩ => ⟨c₁, by omega, by simpa [← h] using hr⟩,
        fun ⟨c', hc, hr⟩ => ⟨1, c', rfl, by simpa using hr, by omega⟩⟩
    · have hev : (Expr.bin .eq (.reg rPC) (.const k)).eval w st = some 0 := by
        simp [Expr.eval, BinOp.eval, hpc, hk_lt, hpk]
      rw [show pc - k = (pc - (k + 1)) + 1 by omega, List.getElem?_cons_succ]
      simp only [hev, Option.some.injEq, List.length_cons]
      have hih := fun c₁ => ih (k := k + 1) (c := c₁) (by simp at hk; omega) (by omega)
      cases hget : tl[pc - (k + 1)]? <;> simp only [hget] at hih ⊢ <;>
        exact ⟨fun ⟨_, c₁, h, hr, hc⟩ => by
            obtain ⟨c', rfl, hr'⟩ := (hih c₁).mp (by simpa [← h] using hr)
            exact ⟨c', by omega, hr'⟩,
          fun ⟨c', hc, hr'⟩ => ⟨0, _, rfl, by simpa using (hih _).mpr ⟨c', rfl, hr'⟩, by omega⟩⟩

/-- Result of simulating one continuing `drivenStep` via `dispatch`. -/
abbrev StepRes {r : ℕ} (w : ℕ) (p : Program) (useRand : Bool)
    (Q : Cslib.WordRAM.Program .standard r) (s₁ : Cslib.WordRAM.State r) (st : State)
    (pos₁ : ℕ) (ω : ℕ → Bool) : Prop :=
  ∃ st₁ c₁ m₁, Runs w p ω (dispatch useRand 0 Q) st .normal st₁ c₁ ∧ SimInv s₁ st₁ ∧
    KeepWM st st₁ ∧ st₁.pos = pos₁ ∧ pos₁ = st.pos + m₁ * w ∧
    c₁ ≤ 4 * Q.length + 12 + 31 * m₁

/-- Unified single-step correspondence between `drivenStep` and `dispatch`, covering continuing
steps, halts, faults, and rejection-sampling divergence in one case split on `Q[s.pc]?`. -/
theorem dispatch_step_spec {r w : ℕ} {p : Program} {useRand : Bool}
    {Q : Cslib.WordRAM.Program .standard r} {s : Cslib.WordRAM.State r}
    {st : State} {ω : ℕ → Bool} (hinv : SimInv s st) (hb : s.data.Bounded w)
    (hwidth : ¬Q.ReadsWidth ∨ st.regs rWidth = w) (hw : minWidth Q ≤ w)
    (hRand : ∀ dst src, Q[s.pc]? = some (.rand dst src) →
      useRand = true ∧ p.procs[3]? = some OurLib.rejSample ∧ st.regs rMask = 2 ^ w - 1) :
    match drivenStep w Q (.running s, st.pos) ω with
    | some (.running s₁, pos₁) => StepRes w p useRand Q s₁ st pos₁ ω
    | some (.halted v d, pos₁) =>
      ∃ i : Fin r, Q[s.pc]? = some (.halt i) ∧ v = s.data.regs i ∧ d = s.data ∧ pos₁ = st.pos
    | some (.faulted, _) | none =>
      p.procs[4]? = none → ∀ o st' c, ¬Runs w p ω (dispatch useRand 0 Q) st o st' c := by
  obtain ⟨hlen_lt, htgt⟩ := minWidth_spec hw
  have h1 : 1 < 2 ^ w := by omega
  have hw1 : 1 ≤ w := by unfold minWidth at hw; omega
  have hdisp := fun {st' o c} => runs_dispatch_iff (p := p) (ω := ω) (useRand := useRand)
    (ins := Q) (st := st) (st' := st') (o := o) (c := c) (by omega) h1 hinv.pc (Nat.zero_le _)
  have ofStep {s₁ st₁ c₀ m₁ pos₁ instr} (hget : Q[s.pc]? = some instr)
      (hrun : Runs w p ω (compileInstr useRand instr) st .normal st₁ c₀) (hinv₁ : SimInv s₁ st₁)
      (hwm : KeepWM st st₁) (hpos₁ : st₁.pos = pos₁) (hpos_eq : pos₁ = st.pos + m₁ * w)
      (hc₀ : c₀ ≤ 12 + 31 * m₁) :
      StepRes w p useRand Q s₁ st pos₁ ω :=
    have hpc_lt := (List.getElem?_eq_some_iff.mp hget).1
    ⟨st₁, c₀ + 4 * (s.pc - 0 + 1), m₁, hdisp.mpr (by simpa [hget] using hrun),
      hinv₁, hwm, hpos₁, hpos_eq, by omega⟩
  rcases hget : Q[s.pc]? with _ | (o | t | ⟨c, t⟩ | i | ⟨dst, src⟩)
  · rw [drivenStep_eq_ofOutcome_of_ne_rand (by simp [hget])]
    simp only [Cslib.WordRAM.step, hget, Cslib.WordRAM.RandCfg.ofOutcome]
    intro hfp o st' c hrun
    obtain ⟨_, -, hc'⟩ := by simpa [hget] using hdisp.mp hrun
    obtain ⟨_, _, _, _, _, _, hp, -, -, -, -⟩ := runs_call_iff.mp hc'
    simp [hfp] at hp
  · have hpc_lt := (List.getElem?_eq_some_iff.mp hget).1
    have hop := compileOp_spec (p := p) (ω := ω) (o := o)
      (hwidth.imp_left fun hnw hro => hnw ⟨.op o, List.mem_of_getElem? hget, hro⟩) hb hinv h1
    cases ho : o.eval w s.data with
    | none =>
      rw [drivenStep_op_fault hget ho]
      simp only [ho] at hop
      intro _ o' st' c hrun
      obtain ⟨_, -, hc'⟩ := by simpa [hget] using hdisp.mp hrun
      rcases runs_seq_iff.mp hc' with ⟨_, _, h1', -, -⟩ | ⟨_, _, _, h1', -, -⟩ <;>
        exact hop _ _ _ h1'
    | some y =>
      rw [drivenStep_op hget ho]
      simp only [ho] at hop
      obtain ⟨st₁, c₁, hrun₁, hinv₁, hwm₁, hpos₁, hc₁⟩ := hop
      exact ofStep (m₁ := 0) hget
        (runs_seq' hrun₁ (runs_assign'
          (by simp [Expr.eval, BinOp.eval, hinv₁.pc, h1, (by omega : s.pc + 1 < 2 ^ w)])))
        (hinv₁.setPC _) ⟨by simp [hwm₁.1], by simp [hwm₁.2]⟩ hpos₁ (by omega)
        (by simp [Expr.size]; omega)
  · rw [drivenStep_jump hget]
    have ht_lt : t < 2 ^ w := htgt (.jump t) (List.mem_of_getElem? hget)
    exact ofStep (m₁ := 0) hget (runs_assign' (v := t) (by simp [Expr.eval, ht_lt]))
      (hinv.setPC t) ⟨by simp, by simp⟩ rfl (by omega) (by simp [Expr.size])
  · rw [drivenStep_branch hget]
    have hpc_lt := (List.getElem?_eq_some_iff.mp hget).1
    have ht_lt : t < 2 ^ w := htgt (.branch c t) (List.mem_of_getElem? hget)
    have hcond : (compileCond c).eval w st = some (if c.Holds s.data then 1 else 0) := by
      have hlt : ∀ {P : Prop} [Decidable P], (if P then 1 else 0) < 2 ^ w := by
        intro _ _; split_ifs <;> omega
      cases c <;> simp [compileCond, Expr.eval, BinOp.eval, hinv.regs, hlt]
    by_cases hc : c.Holds s.data
    · simpa [hc] using ofStep (c₀ := 6) (m₁ := 0) hget
        (runs_cond_iff.mpr ⟨1, 2, by simpa [hc] using hcond,
          by simp; exact runs_assign' (v := t) (by simp [Expr.eval, ht_lt]),
          by cases c <;> rfl⟩)
        (hinv.setPC t) ⟨by simp, by simp⟩ rfl (by simp) (by omega)
    · simpa [hc] using ofStep (c₀ := 8) (m₁ := 0) hget
        (runs_cond_iff.mpr ⟨0, 4, by simpa [hc] using hcond,
          by
            simp only [↓reduceIte]
            exact runs_assign' (v := s.pc + 1)
              (by simp [Expr.eval, BinOp.eval, hinv.pc, h1, (by omega : s.pc + 1 < 2 ^ w)]),
          by cases c <;> rfl⟩)
        (hinv.setPC (s.pc + 1)) ⟨by simp, by simp⟩ rfl (by simp) (by omega)
  · rw [drivenStep_halt hget]
    exact ⟨i, rfl, rfl, rfl, rfl⟩
  · have hpc_lt := (List.getElem?_eq_some_iff.mp hget).1
    obtain ⟨rfl, hp3, hmk⟩ := hRand dst src hget
    have hfit : Fits w (s.data.regs src) := hb.1 src
    have hargs : evalArgs w st [.reg (rReg src), .reg rMask] =
        some [s.data.regs src, 2 ^ w - 1] := by
      simp [evalArgs, Expr.eval, hinv.regs, hmk]
    rw [drivenStep_rand_of_fits hget hfit]
    cases hrej : rejIndex w (s.data.regs src) ω st.pos with
    | none =>
      intro _ o' st' c hrun
      obtain ⟨_, -, hc'⟩ := by simpa [hget, compileInstr] using hdisp.mp hrun
      rcases runs_seq_iff.mp hc' with ⟨_, _, hcall, -, -⟩ | ⟨_, _, _, hcall, -, -⟩ <;>
        exact OurLib.rejSample_call_none hp3 hw1 hfit hargs hrej _ _ _ hcall
    | some j =>
      obtain ⟨st₂, c₂, hcall₂, hmem₂, hpos₂, hregs₂, hc₂⟩ :=
        OurLib.rejSample_call_some (r := rReg dst) hp3 hw1 hfit hargs hrej
      have hsr := hinv.setReg dst (readWord ω (st.pos + j * w) w % (s.data.regs src + 1))
      have hinv₂ :
          SimInv ⟨s.pc, s.data.set dst (readWord ω (st.pos + j * w) w % (s.data.regs src + 1))⟩
            st₂ :=
        ⟨hregs₂ ▸ hsr.1, hmem₂ ▸ hsr.2, hregs₂ ▸ hsr.3, hregs₂ ▸ hsr.4⟩
      have : argsSize [.reg (rReg src), .reg rMask] = 2 := rfl
      exact ofStep (m₁ := j + 1) hget
        (runs_seq' hcall₂ (runs_assign'
          (by simp [Expr.eval, BinOp.eval, hinv₂.pc, h1, (by omega : s.pc + 1 < 2 ^ w)])))
        (hinv₂.setPC _) ⟨by simp [hregs₂], by simp [hregs₂]⟩ hpos₂ rfl
        (by simp [Expr.size]; omega)

end WordRAMCslib.OfCslib
