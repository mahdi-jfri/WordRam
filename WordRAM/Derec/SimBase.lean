module

public import WordRAM.Derec.Compile
public import WordRAM.Derec.Depth
public import WordRAM.Exec
public import WordRAM.Expr
public import WordRAM.Coins

/-!
# Base lemmas for the derecursion simulation

This file proves the foundation for simulating `execD` by `compileHost`:
* **Word bounds (`execD_lt_two_pow`)**: every value in memory, registers, and return outcomes
  stays below `2 ^ w` along any terminating `execD` run starting from words `< 2 ^ w`.
* **Expression translation (`trExpr_eval`)**: evaluating `trExpr R e` at word size `w + 1` in a
  matching host state yields the same value as `e` at word size `w`.
* **Multi-step dispatch (`StepRun`, `runs_dispatchFrom`, `stepRun_at`)**: iterating the dispatch
  body zero or more times and turning a `StepRun` ending at `regPC = 0` into `Runs` of the main
  `while regPC` loop.
* **Frame helpers (`runs_emitArgs`, `runs_emitZeroRegs`)**: storing evaluated arguments and zeroing
  unused register slots in a frame.
-/

@[expose] public section

namespace WordRAM.Derec

open WordRAM

/-! ### Word-size bounds along `execD` -/

theorem expr_eval_lt_two_pow {w : ℕ} {st : State} {e : Expr} {v : ℕ}
    (hmem : ∀ a, st.mem a < 2 ^ w) (hreg : ∀ r, st.regs r < 2 ^ w)
    (he : e.eval w st = some v) : v < 2 ^ w := by
  induction e generalizing v with
  | const k =>
    simp only [Expr.eval] at he
    split_ifs at he with hk
    · cases he; exact hk
  | reg r =>
    simp only [Expr.eval, Option.some.injEq] at he
    subst he; exact hreg r
  | load a _ =>
    simp only [Expr.eval] at he
    cases ha : a.eval w st with
    | none => simp [ha] at he
    | some x => simp [ha] at he; subst he; exact hmem x
  | bin op a b _ _ =>
    simp only [Expr.eval] at he
    cases ha : a.eval w st with
    | none => simp [ha] at he
    | some x =>
      cases hb : b.eval w st with
      | none => simp [ha, hb] at he
      | some y =>
        simp only [ha, hb] at he
        split_ifs at he with hlt
        · cases he; exact hlt

theorem evalArgs_length {w : ℕ} {st : State} {args : List Expr} {vs : List ℕ}
    (h : evalArgs w st args = some vs) : vs.length = args.length := by
  induction args generalizing vs with
  | nil => simp [evalArgs] at h; subst h; rfl
  | cons e es ih =>
    simp only [evalArgs] at h
    cases he : e.eval w st with
    | none => simp [he] at h
    | some v =>
      cases hes : evalArgs w st es with
      | none => simp [he, hes] at h
      | some vs' =>
        simp only [he, hes, Option.some.injEq] at h
        subst h
        simp [ih hes]

theorem evalArgs_lt_two_pow {w : ℕ} {st : State} {args : List Expr} {vs : List ℕ}
    (hmem : ∀ a, st.mem a < 2 ^ w) (hreg : ∀ r, st.regs r < 2 ^ w)
    (h : evalArgs w st args = some vs) : ∀ v ∈ vs, v < 2 ^ w := by
  induction args generalizing vs with
  | nil => simp [evalArgs] at h; subst h; simp
  | cons e es ih =>
    simp only [evalArgs] at h
    cases he : e.eval w st with
    | none => simp [he] at h
    | some v =>
      cases hes : evalArgs w st es with
      | none => simp [he, hes] at h
      | some vs' =>
        simp only [he, hes, Option.some.injEq] at h
        subst h
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact expr_eval_lt_two_pow hmem hreg he
        · exact ih hes u hu'

theorem getD_lt_two_pow {w : ℕ} {xs : List ℕ} (h : ∀ v ∈ xs, v < 2 ^ w) (i : ℕ) :
    xs.getD i 0 < 2 ^ w := by
  rw [List.getD_eq_getElem?_getD]
  cases hx : xs[i]? with
  | none => exact Nat.two_pow_pos w
  | some v => exact h v (List.mem_of_getElem? hx)

theorem update_lt_two_pow {w : ℕ} {f : ℕ → ℕ} {a v : ℕ}
    (hf : ∀ x, f x < 2 ^ w) (hv : v < 2 ^ w) (x : ℕ) :
    Function.update f a v x < 2 ^ w := by
  by_cases hxa : x = a
  · subst hxa; simp [hv]
  · simp [Function.update_of_ne hxa, hf x]

theorem execD_lt_two_pow {w : ℕ} {p : Program} {ω : ℕ → Bool} {d fuel : ℕ} {s : Stmt}
    {st st' : State} {o : Outcome} {c : ℕ}
    (h : execD w p ω d fuel s st = some (o, st', c))
    (hmem : ∀ a, st.mem a < 2 ^ w) (hreg : ∀ r, st.regs r < 2 ^ w) :
    (∀ a, st'.mem a < 2 ^ w) ∧ (∀ r, st'.regs r < 2 ^ w) ∧ o.value < 2 ^ w := by
  induction fuel generalizing d s st st' o c with
  | zero => simp [execD] at h
  | succ fuel ih =>
    cases s with
    | nop =>
      simp only [execD, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, _⟩
      exact ⟨hmem, hreg, Nat.two_pow_pos w⟩
    | assign r e =>
      simp only [execD] at h
      cases he : e.eval w st with
      | none => simp [he] at h
      | some v =>
        simp only [he, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, _⟩
        exact ⟨hmem, update_lt_two_pow hreg (expr_eval_lt_two_pow hmem hreg he), Nat.two_pow_pos w⟩
    | store a e =>
      simp only [execD] at h
      cases ha : a.eval w st with
      | none => simp [ha] at h
      | some x =>
        cases he : e.eval w st with
        | none => simp [ha, he] at h
        | some v =>
          simp only [ha, he, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, _⟩
          exact ⟨update_lt_two_pow hmem (expr_eval_lt_two_pow hmem hreg he), hreg, Nat.two_pow_pos w⟩
    | rand r =>
      simp only [execD, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, _⟩
      exact ⟨hmem, update_lt_two_pow hreg (readWord_lt ω st.pos w), Nat.two_pow_pos w⟩
    | seq s₁ s₂ =>
      simp only [execD] at h
      cases h1 : execD w p ω d fuel s₁ st with
      | none => simp [h1] at h
      | some res₁ =>
        rcases res₁ with ⟨o₁, st₁, c₁⟩
        have ⟨hm1, hr1, ho1⟩ := ih h1 hmem hreg
        cases o₁ with
        | returned v =>
          simp only [h1, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, _⟩
          exact ⟨hm1, hr1, ho1⟩
        | normal =>
          simp only [h1] at h
          cases h2 : execD w p ω d fuel s₂ st₁ with
          | none => simp [h2] at h
          | some res₂ =>
            rcases res₂ with ⟨o₂, st₂, c₂⟩
            simp only [h2, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, _⟩
            exact ih h2 hm1 hr1
    | cond e s₁ s₂ =>
      simp only [execD] at h
      cases he : e.eval w st with
      | none => simp [he] at h
      | some v =>
        simp only [he] at h
        cases hbr : execD w p ω d fuel (if v = 0 then s₂ else s₁) st with
        | none => simp [hbr] at h
        | some res =>
          rcases res with ⟨o₁, st₁, c₁⟩
          simp only [hbr, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, _⟩
          exact ih hbr hmem hreg
    | loop e body =>
      simp only [execD] at h
      cases he : e.eval w st with
      | none => simp [he] at h
      | some v =>
        simp only [he] at h
        by_cases hv : v = 0
        · simp only [hv, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, _⟩
          exact ⟨hmem, hreg, Nat.two_pow_pos w⟩
        · simp only [hv, ↓reduceIte] at h
          cases hb : execD w p ω d fuel body st with
          | none => simp [hb] at h
          | some res₁ =>
            rcases res₁ with ⟨o₁, st₁, c₁⟩
            have ⟨hm1, hr1, ho1⟩ := ih hb hmem hreg
            cases o₁ with
            | returned u =>
              simp only [hb, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl, _⟩
              exact ⟨hm1, hr1, ho1⟩
            | normal =>
              simp only [hb] at h
              cases hl : execD w p ω d fuel (.loop e body) st₁ with
              | none => simp [hl] at h
              | some res₂ =>
                rcases res₂ with ⟨o₂, st₂, c₂⟩
                simp only [hl, Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl, _⟩
                exact ih hl hm1 hr1
    | call r f args =>
      simp only [execD] at h
      cases d with
      | zero => simp at h
      | succ d' =>
        cases hargs : evalArgs w st args with
        | none => simp [hargs] at h
        | some vs =>
          cases hproc : p.procs[f]? with
          | none => simp [hargs, hproc] at h
          | some body =>
            simp only [hargs, hproc] at h
            cases hb : execD w p ω d' fuel body { st with regs := fun i => vs.getD i 0 } with
            | none => simp only [hb] at h; cases h
            | some res =>
              rcases res with ⟨o₁, st₁, c₁⟩
              simp only [hb, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl, _⟩
              have hvs := evalArgs_lt_two_pow hmem hreg hargs
              have ⟨hm1, _, ho1⟩ := ih hb hmem (getD_lt_two_pow hvs)
              have hu : (match o₁ with | .returned u => u | .normal => 0) < 2 ^ w := by
                cases o₁
                · exact Nat.two_pow_pos w
                · exact ho1
              exact ⟨hm1, update_lt_two_pow hreg hu, Nat.two_pow_pos w⟩
    | ret e =>
      simp only [execD] at h
      cases he : e.eval w st with
      | none => simp [he] at h
      | some v =>
        simp only [he, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, _⟩
        exact ⟨hmem, hreg, expr_eval_lt_two_pow hmem hreg he⟩

/-! ### Expression translation preserves evaluation -/

theorem trExpr_eval {w R depth : ℕ} {stQ stH : State} {e : Expr} {v : ℕ}
    (hw : 2 < 2 ^ (w + 1))
    (hF : 2 * frameSize R < 2 ^ (w + 1))
    (hdepth : 2 * frameSize R * (depth + 1) ≤ 2 ^ (w + 1))
    (hmemQ : ∀ a, stQ.mem a < 2 ^ w) (hregQ : ∀ r, stQ.regs r < 2 ^ w)
    (heven : ∀ a, stH.mem (2 * a) = stQ.mem a)
    (hregs : ∀ r < R, stH.mem (2 * frameSize R * depth + 2 * r + 5) = stQ.regs r)
    (hsp : stH.regs regSP = 2 * frameSize R * depth)
    (hb : exprRegBound e ≤ R)
    (he : e.eval w stQ = some v) :
    (trExpr R e).eval (w + 1) stH = some v := by
  induction e generalizing v with
  | const k =>
    simp only [Expr.eval] at he
    split_ifs at he with hk
    · cases he
      have hk' : k < 2 ^ (w + 1) := by rw [pow_succ]; omega
      exact Expr.eval_const hk'
  | reg r =>
    simp only [Expr.eval, Option.some.injEq] at he
    subst he
    have hr : r < R := by simp [exprRegBound] at hb; omega
    simp only [trExpr, hr, ↓reduceIte]
    have hconst : 2 * r + 5 < 2 ^ (w + 1) := by simp [frameSize] at hF; omega
    have haddr : 2 * frameSize R * depth + (2 * r + 5) < 2 ^ (w + 1) := by
      have h1 : 2 * r + 5 < 2 * frameSize R := by simp [frameSize]; omega
      have h2 : 2 * frameSize R * (depth + 1) = 2 * frameSize R * depth + 2 * frameSize R := by ring
      omega
    have heval := Expr.eval_load (st := stH) (w := w + 1)
      (Expr.eval_add (Expr.eval_reg_of_eq hsp) (Expr.eval_const hconst) haddr)
    rw [heval]
    congr 1
    rw [← Nat.add_assoc]
    exact hregs r hr
  | load a ih =>
    simp only [Expr.eval] at he
    cases ha : a.eval w stQ with
    | none => simp [ha] at he
    | some x =>
      simp only [ha, Option.map_some, Option.some.injEq] at he
      subst he
      have hx : x < 2 ^ w := expr_eval_lt_two_pow hmemQ hregQ ha
      have ha' := ih (by simpa [exprRegBound] using hb) ha
      have hmul : 2 * x < 2 ^ (w + 1) := by rw [pow_succ]; omega
      simp only [trExpr]
      rw [Expr.eval_load (Expr.eval_mul (Expr.eval_const hw) ha' hmul), heven x]
  | bin op a b iha ihb =>
    simp only [Expr.eval] at he
    cases ha : a.eval w stQ with
    | none => simp [ha] at he
    | some x =>
      cases hb' : b.eval w stQ with
      | none => simp [ha, hb'] at he
      | some y =>
        simp only [ha, hb'] at he
        split_ifs at he with hlt
        · cases he
          simp only [exprRegBound, Nat.max_le] at hb
          have ha' := iha hb.1 ha
          have hbe := ihb hb.2 hb'
          have hlt' : op.eval x y < 2 ^ (w + 1) := by rw [pow_succ]; omega
          exact Expr.eval_bin ha' hbe hlt'

/-! ### Multi-step dispatch execution (`StepRun`) -/

/-- `StepRun w p ω body st₁ st₂ c` means executing `body` zero or more times from `st₁` (with
`regPC ≠ 0` before each step) reaches `st₂`, accruing `c` loop steps (charging `c₁ + 2` per
iteration, matching `Stmt.loop (.reg regPC) body`). -/
inductive StepRun (w : ℕ) (p : Program) (ω : ℕ → Bool) (body : Stmt) :
    State → State → ℕ → Prop
  | refl (st : State) : StepRun w p ω body st st 0
  | step {st₁ st₂ st₃ : State} {c₁ c₂ : ℕ}
      (hpc : st₁.regs regPC ≠ 0)
      (h1 : Runs w p ω body st₁ .normal st₂ c₁)
      (hrest : StepRun w p ω body st₂ st₃ c₂) :
      StepRun w p ω body st₁ st₃ (c₁ + c₂ + 2)

theorem StepRun.trans {w : ℕ} {p : Program} {ω : ℕ → Bool} {body : Stmt}
    {st₁ st₂ st₃ : State} {c₁ c₂ : ℕ}
    (h₁ : StepRun w p ω body st₁ st₂ c₁) (h₂ : StepRun w p ω body st₂ st₃ c₂) :
    StepRun w p ω body st₁ st₃ (c₁ + c₂) := by
  induction h₁ with
  | refl _ => simpa using h₂
  | @step s₁ s₂ s₃ ca cb hpc hb _ ih =>
    have h := StepRun.step hpc hb (ih h₂)
    rwa [show ca + (cb + c₂) + 2 = ca + cb + 2 + c₂ by omega] at h

theorem StepRun.single {w : ℕ} {p : Program} {ω : ℕ → Bool} {body : Stmt}
    {st₁ st₂ : State} {c : ℕ}
    (hpc : st₁.regs regPC ≠ 0) (h1 : Runs w p ω body st₁ .normal st₂ c) :
    StepRun w p ω body st₁ st₂ (c + 2) := by
  simpa using StepRun.step hpc h1 (.refl st₂)

theorem StepRun.to_loop {w : ℕ} {p : Program} {ω : ℕ → Bool} {body : Stmt}
    {st₁ st₂ : State} {c : ℕ}
    (h : StepRun w p ω body st₁ st₂ c) (h0 : st₂.regs regPC = 0) :
    Runs w p ω (.loop (.reg regPC) body) st₁ .normal st₂ (c + 2) := by
  induction h with
  | refl st =>
    rw [runs_loop_iff]
    exact Or.inl ⟨Expr.eval_reg_of_eq h0, rfl, rfl, by simp⟩
  | @step s₁ s₂ s₃ c₁ c₂ hpc hb _ ih =>
    rw [runs_loop_iff]
    refine Or.inr (Or.inr ⟨s₁.regs regPC, s₂, c₁, c₂ + 2,
      Expr.eval_reg w regPC s₁, hpc, hb, ih h0, by simp; omega⟩)

/-! ### Dispatcher execution -/

theorem runs_dispatchFrom {w R : ℕ} {H : Program} {ω : ℕ → Bool} {entry : ℕ → ℕ}
    {l i c : ℕ} {instrs : List Instr} {st st' : State}
    (hw1 : 1 < 2 ^ (w + 1))
    (hi : i < instrs.length)
    (hl : l + i < 2 ^ (w + 1))
    (hpc : st.regs regPC = l + i)
    (hrun : Runs (w + 1) H ω (emitInstr R entry instrs[i]) st .normal st' c) :
    Runs (w + 1) H ω (dispatchFrom R entry l instrs) st .normal st' (c + 4 * (i + 1)) := by
  induction instrs generalizing l i with
  | nil => simp at hi
  | cons instr rest ih =>
    cases i with
    | zero =>
      simp only [dispatchFrom]
      rw [runs_cond_iff]
      have hcond : (Expr.bin .eq (.reg regPC) (.const l)).eval (w + 1) st = some 1 :=
        Expr.eval_eq_true (Expr.eval_reg_of_eq (by simpa using hpc))
          (Expr.eval_const (by omega)) rfl hw1
      exact ⟨1, c, hcond, by simpa using hrun, by simp; omega⟩
    | succ i =>
      simp only [dispatchFrom]
      rw [runs_cond_iff]
      have hcond : (Expr.bin .eq (.reg regPC) (.const l)).eval (w + 1) st = some 0 :=
        Expr.eval_eq_false (Expr.eval_reg_of_eq hpc)
          (Expr.eval_const (by omega)) (by omega) hw1
      have hih := ih (l := l + 1) (i := i) (by simp at hi; omega) (by omega) (by omega)
        (by simpa using hrun)
      exact ⟨0, c + 4 * (i + 1), hcond, by simpa using hih, by simp; omega⟩

theorem stepRun_at {w R : ℕ} {H : Program} {ω : ℕ → Bool} {entry : ℕ → ℕ}
    {code : List Instr} {l c : ℕ} {instr : Instr} {st st' : State}
    (hw1 : 1 < 2 ^ (w + 1))
    (hl1 : 1 ≤ l)
    (hl : l < 2 ^ (w + 1))
    (hcode : code[l - 1]? = some instr)
    (hpc : st.regs regPC = l)
    (hrun : Runs (w + 1) H ω (emitInstr R entry instr) st .normal st' c) :
    StepRun (w + 1) H ω (dispatchFrom R entry 1 code) st st' (c + 4 * l + 2) := by
  have hi : l - 1 < code.length := by
    by_contra hge
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hcode
    cases hcode
  have hinstr : code[l - 1] = instr := by
    rw [List.getElem?_eq_getElem hi] at hcode
    exact Option.some.inj hcode
  have hdisp := runs_dispatchFrom (l := 1) (i := l - 1) hw1 hi (by omega) (by omega)
    (hinstr.symm ▸ hrun)
  have h1 : c + 4 * (l - 1 + 1) = c + 4 * l := by omega
  rw [h1] at hdisp
  exact StepRun.single (by omega) hdisp

/-! ### Helper execution lemmas for `emitArgs` and `emitZeroRegs` -/

theorem two_mul_ne_frameOdd (a F d k : ℕ) : 2 * a ≠ 2 * F * d + (2 * k + 1) := by
  have : 2 * F * d = 2 * (F * d) := by ring
  omega

theorem runs_emitArgs {w R depth : ℕ} {H : Program} {ω : ℕ → Bool}
    {args : List Expr} {vs : List ℕ} {i : ℕ} {stQ stH : State}
    (hw : 2 < 2 ^ (w + 1))
    (hF : 2 * frameSize R < 2 ^ (w + 1))
    (hdepth : 2 * frameSize R * (depth + 2) ≤ 2 ^ (w + 1))
    (hmemQ : ∀ a, stQ.mem a < 2 ^ w) (hregQ : ∀ r, stQ.regs r < 2 ^ w)
    (heven : ∀ a, stH.mem (2 * a) = stQ.mem a)
    (hregs : ∀ r < R, stH.mem (2 * frameSize R * depth + 2 * r + 5) = stQ.regs r)
    (hsp : stH.regs regSP = 2 * frameSize R * depth)
    (htmp : stH.regs regTmp = 2 * frameSize R * (depth + 1))
    (hi : i + args.length ≤ R)
    (hb : argsRegBound args ≤ R)
    (hargs : evalArgs w stQ args = some vs) :
    ∃ stH' c, Runs (w + 1) H ω (emitArgs R args i) stH .normal stH' c ∧
      c ≤ 4 * argsSize args + 5 * args.length + 1 ∧
      stH'.regs = stH.regs ∧ stH'.pos = stH.pos ∧
      (∀ j < args.length, stH'.mem (2 * frameSize R * (depth + 1) + 2 * (i + j) + 5) = vs.getD j 0) ∧
      (∀ a, (∀ j < args.length, a ≠ 2 * frameSize R * (depth + 1) + 2 * (i + j) + 5) →
        stH'.mem a = stH.mem a) := by
  induction args generalizing vs i stH with
  | nil =>
    simp only [evalArgs, Option.some.injEq] at hargs
    subst hargs
    refine ⟨stH, 1, by simp [emitArgs, runs_nop_iff], by simp, rfl, rfl,
      fun _ hj => by simp at hj, fun _ _ => rfl⟩
  | cons a as ih =>
    simp only [evalArgs] at hargs
    cases ha : a.eval w stQ with
    | none => simp [ha] at hargs
    | some v =>
      cases has : evalArgs w stQ as with
      | none => simp [ha, has] at hargs
      | some vs' =>
        simp only [ha, has, Option.some.injEq] at hargs
        subst hargs
        simp only [argsRegBound, Nat.max_le] at hb
        have hd1 : 2 * frameSize R * (depth + 1) ≤ 2 ^ (w + 1) := by
          have : 2 * frameSize R * (depth + 1) ≤ 2 * frameSize R * (depth + 2) :=
            Nat.mul_le_mul_left _ (by omega)
          omega
        have htr := trExpr_eval hw hF hd1 hmemQ hregQ heven hregs hsp hb.1 ha
        have hci : 2 * i + 5 < 2 ^ (w + 1) := by
          simp only [List.length_cons] at hi; simp only [frameSize] at hF; omega
        have haddr : 2 * frameSize R * (depth + 1) + (2 * i + 5) < 2 ^ (w + 1) := by
          have h1 : 2 * i + 5 < 2 * frameSize R := by
            simp only [List.length_cons] at hi; simp only [frameSize]; omega
          have h2 : 2 * frameSize R * (depth + 2) =
              2 * frameSize R * (depth + 1) + 2 * frameSize R := by ring
          omega
        set addr := 2 * frameSize R * (depth + 1) + (2 * i + 5)
        set st1 : State := { stH with mem := Function.update stH.mem addr v }
        have hstore : Runs (w + 1) H ω
            (.store (.bin .add (.reg regTmp) (.const (2 * i + 5))) (trExpr R a))
            stH .normal st1 ((trExpr R a).size + 4) := by
          rw [runs_store_iff]
          exact ⟨addr, v, Expr.eval_add (Expr.eval_reg_of_eq htmp) (Expr.eval_const hci) haddr,
            htr, rfl, rfl, by simp; omega⟩
        have heven1 : ∀ x, st1.mem (2 * x) = stQ.mem x := fun x => by
          have hne : 2 * x ≠ addr := by
            have := two_mul_ne_frameOdd x (frameSize R) (depth + 1) (i + 2)
            simp only [addr]; omega
          simp only [st1, Function.update_of_ne hne, heven]
        have hregs1 : ∀ r < R, st1.mem (2 * frameSize R * depth + 2 * r + 5) = stQ.regs r := by
          intro r hr
          have hne : 2 * frameSize R * depth + 2 * r + 5 ≠ addr := by
            have h1 : 2 * r + 5 < 2 * frameSize R := by simp [frameSize]; omega
            have h2 : 2 * frameSize R * (depth + 1) =
                2 * frameSize R * depth + 2 * frameSize R := by ring
            simp only [addr]; omega
          simp only [st1, Function.update_of_ne hne, hregs r hr]
        obtain ⟨st2, c2, hrun2, hc2, hreg2, hpos2, hset2, hpres2⟩ :=
          ih (i := i + 1) (stH := st1) heven1 hregs1 hsp htmp
            (by simp only [List.length_cons] at hi; omega) hb.2 has
        refine ⟨st2, (trExpr R a).size + 4 + c2 + 1, ?_, ?_, hreg2, hpos2, ?_, ?_⟩
        · simp only [emitArgs]
          rw [runs_seq_iff]
          exact Or.inr ⟨st1, _, _, hstore, hrun2, rfl⟩
        · have hsz := trExpr_size_le R a
          simp only [argsSize_cons, List.length_cons]
          omega
        · intro j hj
          cases j with
          | zero =>
            have hne : ∀ k < as.length,
                2 * frameSize R * (depth + 1) + 2 * (i + 0) + 5 ≠
                2 * frameSize R * (depth + 1) + 2 * (i + 1 + k) + 5 := fun k _ => by omega
            rw [hpres2 _ hne]
            have haddr_eq : 2 * frameSize R * (depth + 1) + 2 * (i + 0) + 5 = addr := by
              simp only [addr]; omega
            rw [haddr_eq]
            simp [st1]
          | succ j =>
            have hidx : 2 * frameSize R * (depth + 1) + 2 * (i + (j + 1)) + 5 =
                2 * frameSize R * (depth + 1) + 2 * (i + 1 + j) + 5 := by omega
            rw [hidx, hset2 j (by simp only [List.length_cons] at hj; omega)]
            rfl
        · intro x hx
          have hne2 : ∀ k < as.length, x ≠ 2 * frameSize R * (depth + 1) + 2 * (i + 1 + k) + 5 := by
            intro k hk
            have := hx (k + 1) (by simp only [List.length_cons]; omega)
            omega
          have hne1 : x ≠ addr := by
            have := hx 0 (by simp)
            simp only [addr]; omega
          rw [hpres2 x hne2]
          simp [st1, Function.update_of_ne hne1]

theorem runs_emitZeroRegs {w R d i n : ℕ} {H : Program} {ω : ℕ → Bool} {stH : State}
    (hF : 2 * frameSize R < 2 ^ (w + 1))
    (hd : 2 * frameSize R * (d + 1) ≤ 2 ^ (w + 1))
    (htmp : stH.regs regTmp = 2 * frameSize R * d)
    (hin : i + n ≤ R) :
    ∃ stH' c, Runs (w + 1) H ω (emitZeroRegs i n) stH .normal stH' c ∧
      c ≤ 6 * n + 1 ∧
      stH'.regs = stH.regs ∧ stH'.pos = stH.pos ∧
      (∀ j < n, stH'.mem (2 * frameSize R * d + 2 * (i + j) + 5) = 0) ∧
      (∀ a, (∀ j < n, a ≠ 2 * frameSize R * d + 2 * (i + j) + 5) → stH'.mem a = stH.mem a) := by
  induction n generalizing i stH with
  | zero =>
    exact ⟨stH, 1, by simp [emitZeroRegs, runs_nop_iff], by omega, rfl, rfl,
      fun _ hj => by omega, fun _ _ => rfl⟩
  | succ n ih =>
    have hci : 2 * i + 5 < 2 ^ (w + 1) := by simp only [frameSize] at hF; omega
    have haddr : 2 * frameSize R * d + (2 * i + 5) < 2 ^ (w + 1) := by
      have h1 : 2 * i + 5 < 2 * frameSize R := by simp [frameSize]; omega
      have h2 : 2 * frameSize R * (d + 1) = 2 * frameSize R * d + 2 * frameSize R := by ring
      omega
    set addr := 2 * frameSize R * d + (2 * i + 5)
    set st1 : State := { stH with mem := Function.update stH.mem addr 0 }
    have hstore : Runs (w + 1) H ω
        (.store (.bin .add (.reg regTmp) (.const (2 * i + 5))) (.const 0))
        stH .normal st1 5 := by
      rw [runs_store_iff]
      exact ⟨addr, 0, Expr.eval_add (Expr.eval_reg_of_eq htmp) (Expr.eval_const hci) haddr,
        Expr.eval_const (Nat.two_pow_pos _), rfl, rfl, by simp⟩
    obtain ⟨st2, c2, hrun2, hc2, hreg2, hpos2, hset2, hpres2⟩ :=
      ih (i := i + 1) (stH := st1) htmp (by omega)
    refine ⟨st2, 5 + c2 + 1, ?_, by omega, hreg2, hpos2, ?_, ?_⟩
    · simp only [emitZeroRegs]
      rw [runs_seq_iff]
      exact Or.inr ⟨st1, 5, c2, hstore, hrun2, rfl⟩
    · intro j hj
      cases j with
      | zero =>
        have hne : ∀ k < n, 2 * frameSize R * d + 2 * (i + 0) + 5 ≠
            2 * frameSize R * d + 2 * (i + 1 + k) + 5 := fun k _ => by omega
        rw [hpres2 _ hne]
        have haddr_eq : 2 * frameSize R * d + 2 * (i + 0) + 5 = addr := by
          simp only [addr]; omega
        rw [haddr_eq]
        simp [st1]
      | succ j =>
        have hidx : 2 * frameSize R * d + 2 * (i + (j + 1)) + 5 =
            2 * frameSize R * d + 2 * (i + 1 + j) + 5 := by omega
        rw [hidx]
        exact hset2 j (by omega)
    · intro x hx
      have hne2 : ∀ k < n, x ≠ 2 * frameSize R * d + 2 * (i + 1 + k) + 5 := by
        intro k hk; have := hx (k + 1) (by omega); omega
      have hne1 : x ≠ addr := by have := hx 0 (by omega); simp only [addr]; omega
      rw [hpres2 x hne2]
      simp [st1, Function.update_of_ne hne1]

end WordRAM.Derec
