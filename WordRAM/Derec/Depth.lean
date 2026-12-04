module

public import WordRAM.Space

/-!
# The depth of the call stack

The model keeps the frames of the running procedures on a call stack outside memory. This file
measures that stack: `execD` is `exec` with a budget `d` of frames. A call with budget `0` stops
the run with no answer; otherwise the callee runs with budget `d - 1`. Everything else is as in
`exec`. `RunsToD w p D input ω out cost` says that the run of `RunsTo` never has more than `D`
frames at once (the frame of procedure `0` included).

This file is a tool for proofs, not part of the model: `execD` gives the same results as `exec`
(`execD_sound`), and only the existence of the bound matters. Two sources of bounds:
* a program without recursion runs within depth `p.procs.length` (`IsNonRecursive.runsToD`);
* a program with guarded recursion runs within depth `p.procs.length * (w + 1)`
  (`WordRAM/Derec/Guard.lean`).
-/

@[expose] public section

namespace WordRAM

/-- `exec` with a budget of frames: the first argument `d` is the number of calls that may still
be nested. A call with budget `0` has no result; otherwise its callee runs with budget `d - 1`. -/
def execD (w : ℕ) (p : Program) (ω : ℕ → Bool) :
    ℕ → ℕ → Stmt → State → Option (Outcome × State × ℕ)
  | _, 0, _, _ => none
  | d, fuel + 1, s, st =>
    match s with
    | .nop => some (.normal, st, 1)
    | .assign r e =>
      match e.eval w st with
      | none => none
      | some v => some (.normal, { st with regs := Function.update st.regs r v }, e.size + 1)
    | .store a e =>
      match a.eval w st, e.eval w st with
      | some x, some v =>
        some (.normal, { st with mem := Function.update st.mem x v }, a.size + e.size + 1)
      | _, _ => none
    | .rand r =>
      some (.normal,
        { st with regs := Function.update st.regs r (readWord ω st.pos w), pos := st.pos + w }, 1)
    | .seq s t =>
      match execD w p ω d fuel s st with
      | none => none
      | some (.returned v, st', c) => some (.returned v, st', c + 1)
      | some (.normal, st', c) =>
        match execD w p ω d fuel t st' with
        | none => none
        | some (o, st'', c') => some (o, st'', c + c' + 1)
    | .cond e s t =>
      match e.eval w st with
      | none => none
      | some v =>
        match execD w p ω d fuel (if v = 0 then t else s) st with
        | none => none
        | some (o, st', c) => some (o, st', e.size + c + 1)
    | .loop e body =>
      match e.eval w st with
      | none => none
      | some v =>
        if v = 0 then some (.normal, st, e.size + 1) else
        match execD w p ω d fuel body st with
        | none => none
        | some (.returned u, st', c) => some (.returned u, st', e.size + c + 1)
        | some (.normal, st', c) =>
          match execD w p ω d fuel (.loop e body) st' with
          | none => none
          | some (o, st'', c') => some (o, st'', e.size + c + c' + 1)
    | .call r f args =>
      match d, evalArgs w st args, p.procs[f]? with
      | d + 1, some vs, some body =>
        match execD w p ω d fuel body { st with regs := fun i => vs.getD i 0 } with
        | none => none
        | some (o, st', c) =>
          let u := match o with
            | .returned u => u
            | .normal => 0
          some (.normal, { st' with regs := Function.update st.regs r u }, argsSize args + c + 1)
      | _, _, _ => none
    | .ret e =>
      match e.eval w st with
      | none => none
      | some v => some (.returned v, st, e.size + 1)

/-- `run` with a budget of `D` frames, the frame of procedure `0` included. -/
def runD (w : ℕ) (p : Program) (ω : ℕ → Bool) (input : List ℕ) (D fuel : ℕ) :
    Option (List ℕ × ℕ) :=
  match execD w p ω D fuel (.call 0 0 [.const input.length])
      { mem := initMem input, regs := fun _ => 0, pos := 0 } with
  | none => none
  | some (_, st, c) => some ((List.range (st.regs 0)).map st.mem, c)

/-- `RunsToD w p D input ω out cost`: the run of `RunsTo w p input ω out cost`, with never more
than `D` frames on the call stack. -/
def RunsToD (w : ℕ) (p : Program) (D : ℕ) (input : List ℕ) (ω : ℕ → Bool) (out : List ℕ)
    (cost : ℕ) : Prop :=
  ∃ fuel, runD w p ω input D fuel = some (out, cost)

/-- A result with a budget of frames is the result of `exec`. -/
theorem execD_sound {w : ℕ} {p : Program} {ω : ℕ → Bool} {d fuel : ℕ} {s : Stmt} {st : State}
    {r : Outcome × State × ℕ} (h : execD w p ω d fuel s st = some r) :
    exec w p ω fuel s st = some r := by
  induction fuel generalizing d s st r with
  | zero => simp [execD] at h
  | succ fuel ih =>
    cases s with
    | nop => simpa [execD, exec] using h
    | assign reg e =>
      simp only [execD, exec] at h ⊢
      cases he : e.eval w st <;> simp [he] at h ⊢; exact h
    | store a e =>
      simp only [execD, exec] at h ⊢
      cases ha : a.eval w st <;> cases he : e.eval w st <;> simp [ha, he] at h ⊢; exact h
    | rand reg => simpa [execD, exec] using h
    | seq s₁ s₂ =>
      simp only [execD, exec] at h ⊢
      cases hs₁ : execD w p ω d fuel s₁ st with
      | none => simp [hs₁] at h
      | some res₁ =>
        rw [ih hs₁]
        rcases res₁ with ⟨o₁, st₁, c₁⟩
        cases o₁ with
        | returned v => simpa [hs₁] using h
        | normal =>
          simp only [hs₁] at h ⊢
          cases hs₂ : execD w p ω d fuel s₂ st₁ with
          | none => simp [hs₂] at h
          | some res₂ =>
            rw [ih hs₂]
            simpa [hs₂] using h
    | cond e s₁ s₂ =>
      simp only [execD, exec] at h ⊢
      cases he : e.eval w st with
      | none => simp [he] at h
      | some v =>
        simp only [he] at h ⊢
        cases hbr : execD w p ω d fuel (if v = 0 then s₂ else s₁) st with
        | none => simp [hbr] at h
        | some res =>
          rw [ih hbr]
          simpa [hbr] using h
    | loop e body =>
      simp only [execD, exec] at h ⊢
      cases he : e.eval w st with
      | none => simp [he] at h
      | some v =>
        simp only [he] at h ⊢
        by_cases hv : v = 0
        · simpa [hv] using h
        · simp only [hv, ↓reduceIte] at h ⊢
          cases hbody : execD w p ω d fuel body st with
          | none => simp [hbody] at h
          | some res₁ =>
            rw [ih hbody]
            rcases res₁ with ⟨o₁, st₁, c₁⟩
            cases o₁ with
            | returned u => simpa [hbody] using h
            | normal =>
              simp only [hbody] at h ⊢
              cases hloop : execD w p ω d fuel (.loop e body) st₁ with
              | none => simp [hloop] at h
              | some res₂ =>
                rw [ih hloop]
                simpa [hloop] using h
    | call reg fn args =>
      simp only [execD, exec] at h ⊢
      cases d with
      | zero => simp at h
      | succ d =>
        cases hargs : evalArgs w st args with
        | none => simp [hargs] at h
        | some vs =>
          cases hproc : p.procs[fn]? with
          | none => simp [hargs, hproc] at h
          | some body =>
            simp only [hargs, hproc] at h ⊢
            cases hbody : execD w p ω d fuel body { st with regs := fun i => vs.getD i 0 } with
            | none => simp only [hbody] at h; cases h
            | some res =>
              rcases res with ⟨o₁, st₁, c₁⟩
              rw [ih hbody]
              simp only [hbody] at h ⊢
              exact h
    | ret e =>
      simp only [execD, exec] at h ⊢
      cases he : e.eval w st <;> simp [he] at h ⊢; exact h

/-- A run within `D` frames is a run. -/
theorem RunsToD.runsTo {w : ℕ} {p : Program} {D : ℕ} {input : List ℕ} {ω : ℕ → Bool}
    {out : List ℕ} {cost : ℕ} (h : RunsToD w p D input ω out cost) :
    RunsTo w p input ω out cost := by
  obtain ⟨fuel, hfuel⟩ := h
  refine ⟨fuel, ?_⟩
  unfold runD at hfuel
  unfold run
  cases hx : execD w p ω D fuel (.call 0 0 [.const input.length])
      { mem := initMem input, regs := fun _ => 0, pos := 0 } with
  | none => simp [hx] at hfuel
  | some res =>
    rw [execD_sound hx]
    simpa [hx] using hfuel

/-- A larger budget keeps a terminating `execD` result. -/
theorem execD_depth_mono {w : ℕ} {p : Program} {ω : ℕ → Bool} {d d' fuel : ℕ} {s : Stmt}
    {st : State} {r : Outcome × State × ℕ} (hd : d ≤ d')
    (h : execD w p ω d fuel s st = some r) :
    execD w p ω d' fuel s st = some r := by
  induction fuel generalizing d d' s st r with
  | zero => simp [execD] at h
  | succ fuel ih =>
    cases s with
    | nop => simpa [execD] using h
    | assign reg e => simpa [execD] using h
    | store a e => simpa [execD] using h
    | rand reg => simpa [execD] using h
    | seq s₁ s₂ =>
      simp only [execD] at h ⊢
      cases hs₁ : execD w p ω d fuel s₁ st with
      | none => simp [hs₁] at h
      | some res₁ =>
        rw [ih hd hs₁]
        rcases res₁ with ⟨o₁, st₁, c₁⟩
        cases o₁ with
        | returned v => simpa [hs₁] using h
        | normal =>
          simp only [hs₁] at h ⊢
          cases hs₂ : execD w p ω d fuel s₂ st₁ with
          | none => simp [hs₂] at h
          | some res₂ =>
            rw [ih hd hs₂]
            simpa [hs₂] using h
    | cond e s₁ s₂ =>
      simp only [execD] at h ⊢
      cases he : e.eval w st with
      | none => simp [he] at h
      | some v =>
        simp only [he] at h ⊢
        cases hbr : execD w p ω d fuel (if v = 0 then s₂ else s₁) st with
        | none => simp [hbr] at h
        | some res =>
          rw [ih hd hbr]
          simpa [hbr] using h
    | loop e body =>
      simp only [execD] at h ⊢
      cases he : e.eval w st with
      | none => simp [he] at h
      | some v =>
        simp only [he] at h ⊢
        by_cases hv : v = 0
        · simpa [hv] using h
        · simp only [hv, ↓reduceIte] at h ⊢
          cases hbody : execD w p ω d fuel body st with
          | none => simp [hbody] at h
          | some res₁ =>
            rw [ih hd hbody]
            rcases res₁ with ⟨o₁, st₁, c₁⟩
            cases o₁ with
            | returned u => simpa [hbody] using h
            | normal =>
              simp only [hbody] at h ⊢
              cases hloop : execD w p ω d fuel (.loop e body) st₁ with
              | none => simp [hloop] at h
              | some res₂ =>
                rw [ih hd hloop]
                simpa [hloop] using h
    | call reg fn args =>
      simp only [execD] at h ⊢
      cases d with
      | zero => simp at h
      | succ d =>
        cases d' with
        | zero => omega
        | succ d' =>
          cases hargs : evalArgs w st args with
          | none => simp [hargs] at h
          | some vs =>
            cases hproc : p.procs[fn]? with
            | none => simp [hargs, hproc] at h
            | some body =>
              simp only [hargs, hproc] at h ⊢
              cases hbody : execD w p ω d fuel body { st with regs := fun i => vs.getD i 0 } with
              | none => simp only [hbody] at h; cases h
              | some res =>
                rw [ih (Nat.le_of_succ_le_succ hd) hbody]
                simpa only [hbody] using h
    | ret e => simpa [execD] using h

/-- A larger budget keeps the run. -/
theorem RunsToD.mono {w : ℕ} {p : Program} {D D' : ℕ} {input : List ℕ} {ω : ℕ → Bool}
    {out : List ℕ} {cost : ℕ} (hD : D ≤ D') (h : RunsToD w p D input ω out cost) :
    RunsToD w p D' input ω out cost := by
  obtain ⟨fuel, hfuel⟩ := h
  refine ⟨fuel, ?_⟩
  unfold runD at hfuel ⊢
  cases hx : execD w p ω D fuel (.call 0 0 [.const input.length])
      { mem := initMem input, regs := fun _ => 0, pos := 0 } with
  | none => simp [hx] at hfuel
  | some res =>
    rw [execD_depth_mono hD hx]
    simpa [hx] using hfuel

private theorem execD_of_isNonRecursive {w : ℕ} {p : Program} (hp : p.IsNonRecursive)
    {ω : ℕ → Bool} {fuel d : ℕ} {s : Stmt} {st : State} {r : Outcome × State × ℕ}
    (hcalls : ∀ g, s.Calls g → p.procs.length - g ≤ d)
    (h : exec w p ω fuel s st = some r) :
    execD w p ω d fuel s st = some r := by
  induction fuel generalizing d s st r with
  | zero => simp [exec] at h
  | succ fuel ih =>
    cases s with
    | nop => simpa [exec, execD] using h
    | assign reg e =>
      simp only [exec, execD] at h ⊢
      cases he : e.eval w st <;> simp [he] at h ⊢; exact h
    | store a e =>
      simp only [exec, execD] at h ⊢
      cases ha : a.eval w st <;> cases he : e.eval w st <;> simp [ha, he] at h ⊢; exact h
    | rand reg => simpa [exec, execD] using h
    | seq s₁ s₂ =>
      simp only [exec, execD] at h ⊢
      cases hs₁ : exec w p ω fuel s₁ st with
      | none => simp [hs₁] at h
      | some res₁ =>
        rw [ih (fun g hg => hcalls g (Or.inl hg)) hs₁]
        rcases res₁ with ⟨o₁, st₁, c₁⟩
        cases o₁ with
        | returned v => simpa [hs₁] using h
        | normal =>
          simp only [hs₁] at h ⊢
          cases hs₂ : exec w p ω fuel s₂ st₁ with
          | none => simp [hs₂] at h
          | some res₂ =>
            rw [ih (fun g hg => hcalls g (Or.inr hg)) hs₂]
            simpa [hs₂] using h
    | cond e s₁ s₂ =>
      simp only [exec, execD] at h ⊢
      cases he : e.eval w st with
      | none => simp [he] at h
      | some v =>
        simp only [he] at h ⊢
        have hbr_calls : ∀ g, (if v = 0 then s₂ else s₁).Calls g → p.procs.length - g ≤ d := by
          intro g hg
          split_ifs at hg
          · exact hcalls g (Or.inr hg)
          · exact hcalls g (Or.inl hg)
        cases hbr : exec w p ω fuel (if v = 0 then s₂ else s₁) st with
        | none => simp [hbr] at h
        | some res =>
          rw [ih hbr_calls hbr]
          simpa [hbr] using h
    | loop e body =>
      simp only [exec, execD] at h ⊢
      cases he : e.eval w st with
      | none => simp [he] at h
      | some v =>
        simp only [he] at h ⊢
        by_cases hv : v = 0
        · simpa [hv] using h
        · simp only [hv, ↓reduceIte] at h ⊢
          cases hbody : exec w p ω fuel body st with
          | none => simp [hbody] at h
          | some res₁ =>
            rw [ih (s := body) hcalls hbody]
            rcases res₁ with ⟨o₁, st₁, c₁⟩
            cases o₁ with
            | returned u => simpa [hbody] using h
            | normal =>
              simp only [hbody] at h ⊢
              cases hloop : exec w p ω fuel (.loop e body) st₁ with
              | none => simp [hloop] at h
              | some res₂ =>
                rw [ih hcalls hloop]
                simpa [hloop] using h
    | call reg fn args =>
      simp only [exec, execD] at h ⊢
      cases hargs : evalArgs w st args with
      | none => simp [hargs] at h
      | some vs =>
        cases hproc : p.procs[fn]? with
        | none => simp [hargs, hproc] at h
        | some body =>
          have hfn_lt : fn < p.procs.length := (List.getElem?_eq_some_iff.mp hproc).1
          have hfn_le : p.procs.length - fn ≤ d := hcalls fn rfl
          obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
          simp only [hargs, hproc] at h ⊢
          cases hbody : exec w p ω fuel body { st with regs := fun i => vs.getD i 0 } with
          | none => simp only [hbody] at h; cases h
          | some res =>
            rcases res with ⟨o₁, st₁, c₁⟩
            have hbody_calls : ∀ g, body.Calls g → p.procs.length - g ≤ d' := by
              intro g hg
              have hlt : fn < g := hp fn body hproc g hg
              omega
            rw [ih hbody_calls hbody]
            simp only [hbody] at h ⊢
            exact h
    | ret e =>
      simp only [exec, execD] at h ⊢
      cases he : e.eval w st <;> simp [he] at h ⊢; exact h

/-- **No recursion, bounded stack.** A run of a program without recursion never has more than
`p.procs.length` frames: along the stack the procedures have increasing indices. -/
theorem Program.IsNonRecursive.runsToD {w : ℕ} {p : Program} (hp : p.IsNonRecursive)
    {input : List ℕ} {ω : ℕ → Bool} {out : List ℕ} {cost : ℕ}
    (h : RunsTo w p input ω out cost) : RunsToD w p p.procs.length input ω out cost := by
  obtain ⟨fuel, hfuel⟩ := h
  refine ⟨fuel, ?_⟩
  unfold run at hfuel
  unfold runD
  cases hx : exec w p ω fuel (.call 0 0 [.const input.length])
      { mem := initMem input, regs := fun _ => 0, pos := 0 } with
  | none => simp [hx] at hfuel
  | some res =>
    have hxD := execD_of_isNonRecursive hp (d := p.procs.length)
      (fun g _ => Nat.sub_le _ g) hx
    rw [hxD]
    simpa [hx] using hfuel

private theorem readWord_congr_aux {ω ω' : ℕ → Bool} {pos w : ℕ}
    (h : ∀ i, pos ≤ i → i < pos + w → ω' i = ω i) :
    readWord ω' pos w = readWord ω pos w := by
  induction w generalizing pos with
  | zero => rfl
  | succ w ih =>
    simp only [readWord]
    rw [h pos le_rfl (by omega), ih fun i hi₁ hi₂ => h i (by omega) (by omega)]

/-- A terminating `execD` advances `st.pos` monotonically by at most `w * 2 ^ fuel`. -/
theorem execD_pos_le {w : ℕ} {p : Program} {ω : ℕ → Bool} {d fuel : ℕ} {s : Stmt} {st : State}
    {o : Outcome} {st' : State} {c : ℕ}
    (h : execD w p ω d fuel s st = some (o, st', c)) :
    st.pos ≤ st'.pos ∧ st'.pos ≤ st.pos + w * 2 ^ fuel := by
  induction fuel generalizing d s st o st' c with
  | zero => simp [execD] at h
  | succ fuel ih =>
    have hpow : 2 ^ fuel ≤ 2 ^ (fuel + 1) :=
      Nat.pow_le_pow_right (by decide) (Nat.le_succ fuel)
    cases s with
    | nop =>
      simp only [execD, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl, _⟩
      exact ⟨le_rfl, Nat.le_add_right _ _⟩
    | assign reg e =>
      simp only [execD] at h
      cases he : e.eval w st with
      | none => simp [he] at h
      | some v =>
        simp only [he, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl, _⟩
        exact ⟨le_rfl, Nat.le_add_right _ _⟩
    | store a e =>
      simp only [execD] at h
      cases ha : a.eval w st <;> cases he : e.eval w st <;> simp [ha, he] at h
      rcases h with ⟨_, rfl, _⟩
      exact ⟨le_rfl, Nat.le_add_right _ _⟩
    | rand reg =>
      simp only [execD, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl, _⟩
      have h1 : 1 ≤ 2 ^ (fuel + 1) := Nat.one_le_two_pow
      exact ⟨Nat.le_add_right _ _, by nlinarith⟩
    | seq s₁ s₂ =>
      simp only [execD] at h
      cases hs₁ : execD w p ω d fuel s₁ st with
      | none => simp [hs₁] at h
      | some res₁ =>
        rcases res₁ with ⟨o₁, st₁, c₁⟩
        have ⟨hge₁, hle₁⟩ := ih hs₁
        cases o₁ with
        | returned v =>
          simp only [hs₁, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl, _⟩
          exact ⟨hge₁, le_trans hle₁ (by gcongr)⟩
        | normal =>
          simp only [hs₁] at h
          cases hs₂ : execD w p ω d fuel s₂ st₁ with
          | none => simp [hs₂] at h
          | some res₂ =>
            rcases res₂ with ⟨o₂, st₂, c₂⟩
            simp only [hs₂, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨_, rfl, _⟩
            have ⟨hge₂, hle₂⟩ := ih hs₂
            refine ⟨le_trans hge₁ hge₂, ?_⟩
            calc
              st₂.pos ≤ st₁.pos + w * 2 ^ fuel := hle₂
              _ ≤ (st.pos + w * 2 ^ fuel) + w * 2 ^ fuel := by gcongr
              _ = st.pos + w * 2 ^ (fuel + 1) := by rw [Nat.pow_succ]; ring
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
          rcases h with ⟨_, rfl, _⟩
          have ⟨hge, hle⟩ := ih hbr
          exact ⟨hge, le_trans hle (by gcongr)⟩
    | loop e body =>
      simp only [execD] at h
      cases he : e.eval w st with
      | none => simp [he] at h
      | some v =>
        simp only [he] at h
        split_ifs at h with hv
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl, _⟩
          exact ⟨le_rfl, Nat.le_add_right _ _⟩
        · cases hbody : execD w p ω d fuel body st with
          | none => simp [hbody] at h
          | some res₁ =>
            rcases res₁ with ⟨o₁, st₁, c₁⟩
            have ⟨hge₁, hle₁⟩ := ih hbody
            cases o₁ with
            | returned u =>
              simp only [hbody, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨_, rfl, _⟩
              exact ⟨hge₁, le_trans hle₁ (by gcongr)⟩
            | normal =>
              simp only [hbody] at h
              cases hloop : execD w p ω d fuel (.loop e body) st₁ with
              | none => simp [hloop] at h
              | some res₂ =>
                rcases res₂ with ⟨o₂, st₂, c₂⟩
                simp only [hloop, Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨_, rfl, _⟩
                have ⟨hge₂, hle₂⟩ := ih hloop
                refine ⟨le_trans hge₁ hge₂, ?_⟩
                calc
                  st₂.pos ≤ st₁.pos + w * 2 ^ fuel := hle₂
                  _ ≤ (st.pos + w * 2 ^ fuel) + w * 2 ^ fuel := by gcongr
                  _ = st.pos + w * 2 ^ (fuel + 1) := by rw [Nat.pow_succ]; ring
    | call reg fn args =>
      simp only [execD] at h
      cases d with
      | zero => simp at h
      | succ d =>
        cases hargs : evalArgs w st args <;> cases hproc : p.procs[fn]? <;>
          simp only [hargs, hproc] at h
        · simp at h
        · simp at h
        · simp at h
        · rename_i vs body
          cases hbody : execD w p ω d fuel body { st with regs := fun i => vs.getD i 0 } with
          | none => simp only [hbody] at h; cases h
          | some res =>
            rcases res with ⟨o₁, st₁, c₁⟩
            simp only [hbody, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨_, rfl, _⟩
            have ⟨hge, hle⟩ := ih hbody
            exact ⟨hge, le_trans hle (by gcongr)⟩
    | ret e =>
      simp only [execD] at h
      cases he : e.eval w st with
      | none => simp [he] at h
      | some v =>
        simp only [he, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl, _⟩
        exact ⟨le_rfl, Nat.le_add_right _ _⟩

/-- A terminating `execD` depends only on the random bits in `[st.pos, st'.pos)`. -/
theorem execD_congr_bits {w : ℕ} {p : Program} {ω ω' : ℕ → Bool} {d fuel : ℕ} {s : Stmt}
    {st : State} {o : Outcome} {st' : State} {c : ℕ}
    (h : execD w p ω d fuel s st = some (o, st', c))
    (heq : ∀ i, st.pos ≤ i → i < st'.pos → ω' i = ω i) :
    execD w p ω' d fuel s st = some (o, st', c) := by
  induction fuel generalizing d s st o st' c with
  | zero => simp [execD] at h
  | succ fuel ih =>
    cases s with
    | nop => simpa [execD] using h
    | assign reg e => simpa [execD] using h
    | store a e => simpa [execD] using h
    | rand reg =>
      simp only [execD, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      have hread : readWord ω' st.pos w = readWord ω st.pos w :=
        readWord_congr_aux fun i hi₁ hi₂ => heq i hi₁ hi₂
      simp [execD, hread]
    | seq s₁ s₂ =>
      simp only [execD] at h ⊢
      cases hs₁ : execD w p ω d fuel s₁ st with
      | none => simp [hs₁] at h
      | some res₁ =>
        rcases res₁ with ⟨o₁, st₁, c₁⟩
        have hle₁ : st.pos ≤ st₁.pos := (execD_pos_le hs₁).1
        cases o₁ with
        | returned v =>
          simp only [hs₁, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          rw [ih hs₁ heq]
        | normal =>
          simp only [hs₁] at h
          cases hs₂ : execD w p ω d fuel s₂ st₁ with
          | none => simp [hs₂] at h
          | some res₂ =>
            rcases res₂ with ⟨o₂, st₂, c₂⟩
            simp only [hs₂, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩
            have hle₂ : st₁.pos ≤ st₂.pos := (execD_pos_le hs₂).1
            have hs₁' := ih hs₁ fun i hi₁ hi₂ => heq i hi₁ (lt_of_lt_of_le hi₂ hle₂)
            have hs₂' := ih hs₂ fun i hi₁ hi₂ => heq i (le_trans hle₁ hi₁) hi₂
            simp only [hs₁', hs₂']
    | cond e s₁ s₂ =>
      simp only [execD] at h ⊢
      cases he : e.eval w st with
      | none => simp [he] at h
      | some v =>
        simp only [he] at h ⊢
        cases hbr : execD w p ω d fuel (if v = 0 then s₂ else s₁) st with
        | none => simp [hbr] at h
        | some res =>
          rcases res with ⟨o₁, st₁, c₁⟩
          simp only [hbr, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          rw [ih hbr heq]
    | loop e body =>
      simp only [execD] at h ⊢
      cases he : e.eval w st with
      | none => simp [he] at h
      | some v =>
        simp only [he] at h ⊢
        split_ifs at h ⊢ with hv
        · exact h
        · cases hbody : execD w p ω d fuel body st with
          | none => simp [hbody] at h
          | some res₁ =>
            rcases res₁ with ⟨o₁, st₁, c₁⟩
            have hle₁ : st.pos ≤ st₁.pos := (execD_pos_le hbody).1
            cases o₁ with
            | returned u =>
              simp only [hbody, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl, rfl⟩
              rw [ih hbody heq]
            | normal =>
              simp only [hbody] at h
              cases hloop : execD w p ω d fuel (.loop e body) st₁ with
              | none => simp [hloop] at h
              | some res₂ =>
                rcases res₂ with ⟨o₂, st₂, c₂⟩
                simp only [hloop, Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl, rfl⟩
                have hle₂ : st₁.pos ≤ st₂.pos := (execD_pos_le hloop).1
                have hb' := ih hbody fun i hi₁ hi₂ => heq i hi₁ (lt_of_lt_of_le hi₂ hle₂)
                have hl' := ih hloop fun i hi₁ hi₂ => heq i (le_trans hle₁ hi₁) hi₂
                simp only [hb', hl']
    | call reg fn args =>
      simp only [execD] at h ⊢
      cases d with
      | zero => simp at h
      | succ d =>
        cases hargs : evalArgs w st args <;> cases hproc : p.procs[fn]? <;>
          simp only [hargs, hproc] at h ⊢
        · exact h
        · exact h
        · exact h
        · rename_i vs body
          cases hbody : execD w p ω d fuel body { st with regs := fun i => vs.getD i 0 } with
          | none => simp only [hbody] at h; cases h
          | some res =>
            rcases res with ⟨o₁, st₁, c₁⟩
            simp only [hbody, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩
            rw [ih hbody heq]
    | ret e => simpa [execD] using h

end WordRAM
