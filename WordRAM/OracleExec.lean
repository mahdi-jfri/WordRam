module

public import WordRAM.Oracle

/-!
# Execution properties and transfer for oracle runs

This file proves the operational lemmas for `execO` and `RunsO` (`WordRAM/Oracle.lean`):

* `execO_fuel_mono`, `execO_cost_pos`, `RunsO.det`, `RunsO.cost_pos`.
* Structural characterizations `runsO_nop_iff`, `runsO_assign_iff`, `runsO_store_iff`,
  `runsO_rand_iff`, `runsO_seq_iff`, `runsO_cond_iff`, `runsO_loop_iff`, `runsO_call_iff`,
  `runsO_call_oracle_iff`, `runsO_call_proc_iff`, `runsO_ret_iff`, and `runsToO_iff_exists_runsO`.
* Call-graph reachability (`Stmt.DirectCalls`, `Program.Reaches`, `Stmt.AllCalls`,
  `Program.NoOracle`) and the transfer theorems `RunsO.transfer` and `runsO_iff_runs_of_allCalls`.
-/

@[expose] public section

namespace WordRAM

/-! ### Fuel monotonicity, determinism, and positive cost -/

/-- Increasing fuel preserves any terminating `execO` result. -/
theorem execO_fuel_mono {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program} {ω : ℕ → Bool}
    {f f' : ℕ} {s : Stmt} {st : State} {ds : σ} {r : Outcome × State × σ × ℕ}
    (h : execO O w p ω f s st ds = some r) (hle : f ≤ f') :
    execO O w p ω f' s st ds = some r := by
  induction f generalizing f' s st ds r with
  | zero => simp [execO] at h
  | succ f ih =>
    cases f' with
    | zero => omega
    | succ f' =>
      have hle' : f ≤ f' := Nat.le_of_succ_le_succ hle
      cases s with
      | nop => simpa [execO] using h
      | assign reg e => simpa [execO] using h
      | store a e => simpa [execO] using h
      | rand reg => simpa [execO] using h
      | seq s₁ s₂ =>
        simp only [execO] at h ⊢
        cases hs₁ : execO O w p ω f s₁ st ds with
        | none => simp [hs₁] at h
        | some res₁ =>
          rw [ih hs₁ hle']
          rcases res₁ with ⟨o₁, st₁, ds₁, c₁⟩
          cases o₁ with
          | returned v => simpa [hs₁] using h
          | normal =>
            simp only [hs₁] at h ⊢
            cases hs₂ : execO O w p ω f s₂ st₁ ds₁ with
            | none => simp [hs₂] at h
            | some res₂ =>
              rw [ih hs₂ hle']
              simpa [hs₂] using h
      | cond e s₁ s₂ =>
        simp only [execO] at h ⊢
        cases he : e.evalOut w O.isPriv st with
        | none => simp [he] at h
        | some v =>
          simp only [he] at h ⊢
          cases hbr : execO O w p ω f (if v = 0 then s₂ else s₁) st ds with
          | none => simp [hbr] at h
          | some res =>
            rw [ih hbr hle']
            simpa [hbr] using h
      | loop e body =>
        simp only [execO] at h ⊢
        cases he : e.evalOut w O.isPriv st with
        | none => simp [he] at h
        | some v =>
          simp only [he] at h ⊢
          by_cases hv : v = 0
          · simpa [hv] using h
          · simp only [hv, ↓reduceIte] at h ⊢
            cases hbody : execO O w p ω f body st ds with
            | none => simp [hbody] at h
            | some res₁ =>
              rw [ih hbody hle']
              rcases res₁ with ⟨o₁, st₁, ds₁, c₁⟩
              cases o₁ with
              | returned u => simpa [hbody] using h
              | normal =>
                simp only [hbody] at h ⊢
                cases hloop : execO O w p ω f (.loop e body) st₁ ds₁ with
                | none => simp [hloop] at h
                | some res₂ =>
                  rw [ih hloop hle']
                  simpa [hloop] using h
      | call reg fn args =>
        simp only [execO] at h ⊢
        cases hargs : evalArgsOut w O.isPriv st args with
        | none => simp [hargs] at h
        | some vs =>
          simp only [hargs] at h ⊢
          cases hO : O.call fn with
          | some fO => simpa [hO] using h
          | none =>
            simp only [hO] at h ⊢
            cases hproc : p.procs[fn]? with
            | none => simp [hproc] at h
            | some body =>
              simp only [hproc] at h ⊢
              cases hbody : execO O w p ω f body { st with regs := fun i => vs.getD i 0 } ds with
              | none => simp only [hbody] at h; cases h
              | some res =>
                rw [ih hbody hle']
                simpa only [hbody] using h
      | ret e => simpa [execO] using h

/-- Every terminating `execO` has positive cost. -/
theorem execO_cost_pos {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program} {ω : ℕ → Bool} {f : ℕ}
    {s : Stmt} {st : State} {ds : σ} {o : Outcome} {st' : State} {ds' : σ} {c : ℕ}
    (h : execO O w p ω f s st ds = some (o, st', ds', c)) : 1 ≤ c := by
  cases f with
  | zero => simp [execO] at h
  | succ f =>
    cases s with
    | nop => simp [execO] at h; omega
    | assign reg e =>
      simp only [execO] at h
      cases he : e.evalOut w O.isPriv st <;> simp [he] at h; omega
    | store a e =>
      simp only [execO] at h
      cases ha : a.evalOut w O.isPriv st <;> cases he : e.evalOut w O.isPriv st <;>
        simp [ha, he] at h
      omega
    | rand reg => simp [execO] at h; omega
    | seq s₁ s₂ =>
      simp only [execO] at h
      cases hs₁ : execO O w p ω f s₁ st ds with
      | none => simp [hs₁] at h
      | some res₁ =>
        rcases res₁ with ⟨o₁, st₁, ds₁, c₁⟩
        cases o₁ with
        | returned v => simp [hs₁] at h; omega
        | normal =>
          simp only [hs₁] at h
          cases hs₂ : execO O w p ω f s₂ st₁ ds₁ with
          | none => simp [hs₂] at h
          | some res₂ => rcases res₂ with ⟨o₂, st₂, ds₂, c₂⟩; simp [hs₂] at h; omega
    | cond e s₁ s₂ =>
      simp only [execO] at h
      cases he : e.evalOut w O.isPriv st with
      | none => simp [he] at h
      | some v =>
        simp only [he] at h
        cases hbr : execO O w p ω f (if v = 0 then s₂ else s₁) st ds with
        | none => simp [hbr] at h
        | some res => rcases res with ⟨o₁, st₁, ds₁, c₁⟩; simp [hbr] at h; omega
    | loop e body =>
      simp only [execO] at h
      cases he : e.evalOut w O.isPriv st with
      | none => simp [he] at h
      | some v =>
        simp only [he] at h
        by_cases hv : v = 0
        · simp [hv] at h; omega
        · simp only [hv, ↓reduceIte] at h
          cases hb : execO O w p ω f body st ds with
          | none => simp [hb] at h
          | some res₁ =>
            rcases res₁ with ⟨o₁, st₁, ds₁, c₁⟩
            cases o₁ with
            | returned u => simp [hb] at h; omega
            | normal =>
              simp only [hb] at h
              cases hl : execO O w p ω f (.loop e body) st₁ ds₁ with
              | none => simp [hl] at h
              | some res₂ => rcases res₂ with ⟨o₂, st₂, ds₂, c₂⟩; simp [hl] at h; omega
    | call reg fn args =>
      simp only [execO] at h
      cases hargs : evalArgsOut w O.isPriv st args with
      | none => simp [hargs] at h
      | some vs =>
        simp only [hargs] at h
        cases hO : O.call fn with
        | some fO =>
          simp only [hO] at h
          cases hm : fO ds vs with
          | none => simp [hm] at h
          | some res =>
            rcases res with ⟨u, ds₁⟩
            simp only [hm] at h
            split_ifs at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            omega
        | none =>
          simp only [hO] at h
          cases hproc : p.procs[fn]? with
          | none => simp [hproc] at h
          | some body =>
            simp only [hproc] at h
            cases hbody : execO O w p ω f body { st with regs := fun i => vs.getD i 0 } ds with
            | none => simp only [hbody] at h; cases h
            | some res =>
              rcases res with ⟨o₁, st₁, ds₁, c₁⟩
              simp only [hbody, Option.some.injEq, Prod.mk.injEq] at h; omega
    | ret e =>
      simp only [execO] at h
      cases he : e.evalOut w O.isPriv st <;> simp [he] at h; omega

/-- `RunsO` is deterministic. -/
theorem RunsO.det {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program} {ω : ℕ → Bool} {s : Stmt}
    {st : State} {ds : σ} {o₁ o₂ : Outcome} {st₁ st₂ : State} {ds₁ ds₂ : σ} {c₁ c₂ : ℕ}
    (h₁ : RunsO O w p ω s st ds o₁ st₁ ds₁ c₁)
    (h₂ : RunsO O w p ω s st ds o₂ st₂ ds₂ c₂) :
    o₁ = o₂ ∧ st₁ = st₂ ∧ ds₁ = ds₂ ∧ c₁ = c₂ := by
  obtain ⟨f₁, hf₁⟩ := h₁
  obtain ⟨f₂, hf₂⟩ := h₂
  have h1 := execO_fuel_mono hf₁ (Nat.le_max_left f₁ f₂)
  have h2 := execO_fuel_mono hf₂ (Nat.le_max_right f₁ f₂)
  rw [h1] at h2
  simpa only [Option.some.injEq, Prod.mk.injEq] using h2

/-- Every `RunsO` has positive cost. -/
theorem RunsO.cost_pos {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program} {ω : ℕ → Bool} {s : Stmt}
    {st : State} {ds : σ} {o : Outcome} {st' : State} {ds' : σ} {c : ℕ}
    (h : RunsO O w p ω s st ds o st' ds' c) : 1 ≤ c := by
  obtain ⟨f, hf⟩ := h
  exact execO_cost_pos hf

/-! ### Structural characterizations of `RunsO` -/

theorem runsO_nop_iff {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program} {ω : ℕ → Bool}
    {st : State} {ds : σ} {o : Outcome} {st' : State} {ds' : σ} {c : ℕ} :
    RunsO O w p ω .nop st ds o st' ds' c ↔ o = .normal ∧ st' = st ∧ ds' = ds ∧ c = 1 := by
  constructor
  · rintro ⟨f, hf⟩
    cases f with
    | zero => simp [execO] at hf
    | succ f =>
      simp only [execO, Option.some.injEq, Prod.mk.injEq] at hf
      exact ⟨hf.1.symm, hf.2.1.symm, hf.2.2.1.symm, hf.2.2.2.symm⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩; exact ⟨1, rfl⟩

theorem runsO_assign_iff {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program} {ω : ℕ → Bool}
    {r : ℕ} {e : Expr} {st : State} {ds : σ} {o : Outcome} {st' : State} {ds' : σ} {c : ℕ} :
    RunsO O w p ω (.assign r e) st ds o st' ds' c ↔
      ∃ v, e.evalOut w O.isPriv st = some v ∧ o = .normal ∧
        st' = { st with regs := Function.update st.regs r v } ∧ ds' = ds ∧ c = e.size + 1 := by
  constructor
  · rintro ⟨f, hf⟩
    cases f with
    | zero => simp [execO] at hf
    | succ f =>
      simp only [execO] at hf
      cases he : e.evalOut w O.isPriv st with
      | none => simp [he] at hf
      | some v =>
        simp only [he, Option.some.injEq, Prod.mk.injEq] at hf
        exact ⟨v, rfl, hf.1.symm, hf.2.1.symm, hf.2.2.1.symm, hf.2.2.2.symm⟩
  · rintro ⟨v, he, rfl, rfl, rfl, rfl⟩; exact ⟨1, by simp [execO, he]⟩

theorem runsO_store_iff {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program} {ω : ℕ → Bool}
    {a e : Expr} {st : State} {ds : σ} {o : Outcome} {st' : State} {ds' : σ} {c : ℕ} :
    RunsO O w p ω (.store a e) st ds o st' ds' c ↔
      ∃ x v, a.evalOut w O.isPriv st = some x ∧ e.evalOut w O.isPriv st = some v ∧
        O.isPriv x = false ∧ o = .normal ∧
        st' = { st with mem := Function.update st.mem x v } ∧ ds' = ds ∧
        c = a.size + e.size + 1 := by
  constructor
  · rintro ⟨f, hf⟩
    cases f with
    | zero => simp [execO] at hf
    | succ f =>
      simp only [execO] at hf
      cases ha : a.evalOut w O.isPriv st with
      | none => simp [ha] at hf
      | some x =>
        cases he : e.evalOut w O.isPriv st with
        | none => simp [ha, he] at hf
        | some v =>
          simp only [ha, he] at hf
          cases hp : O.isPriv x with
          | true => simp [hp] at hf
          | false =>
            simp only [hp, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hf
            exact ⟨x, v, rfl, rfl, hp, hf.1.symm, hf.2.1.symm, hf.2.2.1.symm, hf.2.2.2.symm⟩
  · rintro ⟨x, v, ha, he, hp, rfl, rfl, rfl, rfl⟩
    exact ⟨1, by simp [execO, ha, he, hp]⟩

theorem runsO_rand_iff {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program} {ω : ℕ → Bool}
    {r : ℕ} {st : State} {ds : σ} {o : Outcome} {st' : State} {ds' : σ} {c : ℕ} :
    RunsO O w p ω (.rand r) st ds o st' ds' c ↔
      o = .normal ∧
      st' = { st with regs := Function.update st.regs r (readWord ω st.pos w), pos := st.pos + w } ∧
      ds' = ds ∧ c = 1 := by
  constructor
  · rintro ⟨f, hf⟩
    cases f with
    | zero => simp [execO] at hf
    | succ f =>
      simp only [execO, Option.some.injEq, Prod.mk.injEq] at hf
      exact ⟨hf.1.symm, hf.2.1.symm, hf.2.2.1.symm, hf.2.2.2.symm⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩; exact ⟨1, rfl⟩

theorem runsO_seq_iff {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program} {ω : ℕ → Bool}
    {s t : Stmt} {st : State} {ds : σ} {o : Outcome} {st' : State} {ds' : σ} {c : ℕ} :
    RunsO O w p ω (.seq s t) st ds o st' ds' c ↔
      (∃ v c₁, RunsO O w p ω s st ds (.returned v) st' ds' c₁ ∧ o = .returned v ∧ c = c₁ + 1) ∨
      (∃ st₁ ds₁ c₁ c₂, RunsO O w p ω s st ds .normal st₁ ds₁ c₁ ∧
        RunsO O w p ω t st₁ ds₁ o st' ds' c₂ ∧ c = c₁ + c₂ + 1) := by
  constructor
  · rintro ⟨f, hf⟩
    cases f with
    | zero => simp [execO] at hf
    | succ f =>
      simp only [execO] at hf
      cases hs : execO O w p ω f s st ds with
      | none => simp [hs] at hf
      | some res₁ =>
        rcases res₁ with ⟨o₁, st₁, ds₁, c₁⟩
        cases o₁ with
        | returned v =>
          simp only [hs, Option.some.injEq, Prod.mk.injEq] at hf
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hf
          exact Or.inl ⟨v, c₁, ⟨f, hs⟩, rfl, rfl⟩
        | normal =>
          simp only [hs] at hf
          cases ht : execO O w p ω f t st₁ ds₁ with
          | none => simp [ht] at hf
          | some res₂ =>
            rcases res₂ with ⟨o₂, st₂, ds₂, c₂⟩
            simp only [ht, Option.some.injEq, Prod.mk.injEq] at hf
            obtain ⟨rfl, rfl, rfl, rfl⟩ := hf
            exact Or.inr ⟨st₁, ds₁, c₁, c₂, ⟨f, hs⟩, ⟨f, ht⟩, rfl⟩
  · rintro (⟨v, c₁, ⟨f₁, hf₁⟩, rfl, rfl⟩ | ⟨st₁, ds₁, c₁, c₂, ⟨f₁, hf₁⟩, ⟨f₂, hf₂⟩, rfl⟩)
    · exact ⟨f₁ + 1, by simp [execO, hf₁]⟩
    · refine ⟨max f₁ f₂ + 1, ?_⟩
      have hf₁' := execO_fuel_mono hf₁ (Nat.le_max_left f₁ f₂)
      have hf₂' := execO_fuel_mono hf₂ (Nat.le_max_right f₁ f₂)
      simp [execO, hf₁', hf₂']

theorem runsO_cond_iff {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program} {ω : ℕ → Bool}
    {e : Expr} {s t : Stmt} {st : State} {ds : σ} {o : Outcome} {st' : State} {ds' : σ} {c : ℕ} :
    RunsO O w p ω (.cond e s t) st ds o st' ds' c ↔
      ∃ v c₁, e.evalOut w O.isPriv st = some v ∧
        RunsO O w p ω (if v = 0 then t else s) st ds o st' ds' c₁ ∧
        c = e.size + c₁ + 1 := by
  constructor
  · rintro ⟨f, hf⟩
    cases f with
    | zero => simp [execO] at hf
    | succ f =>
      simp only [execO] at hf
      cases he : e.evalOut w O.isPriv st with
      | none => simp [he] at hf
      | some v =>
        simp only [he] at hf
        cases hbr : execO O w p ω f (if v = 0 then t else s) st ds with
        | none => simp [hbr] at hf
        | some res =>
          rcases res with ⟨o₁, st₁, ds₁, c₁⟩
          simp only [hbr, Option.some.injEq, Prod.mk.injEq] at hf
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hf
          exact ⟨v, c₁, rfl, ⟨f, hbr⟩, rfl⟩
  · rintro ⟨v, c₁, he, ⟨f, hf⟩, rfl⟩; exact ⟨f + 1, by simp [execO, he, hf]⟩

theorem runsO_loop_iff {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program} {ω : ℕ → Bool}
    {e : Expr} {body : Stmt} {st : State} {ds : σ} {o : Outcome} {st' : State} {ds' : σ} {c : ℕ} :
    RunsO O w p ω (.loop e body) st ds o st' ds' c ↔
      (e.evalOut w O.isPriv st = some 0 ∧ o = .normal ∧ st' = st ∧ ds' = ds ∧ c = e.size + 1) ∨
      (∃ v u c₁, e.evalOut w O.isPriv st = some v ∧ v ≠ 0 ∧
        RunsO O w p ω body st ds (.returned u) st' ds' c₁ ∧ o = .returned u ∧
        c = e.size + c₁ + 1) ∨
      (∃ v st₁ ds₁ c₁ c₂, e.evalOut w O.isPriv st = some v ∧ v ≠ 0 ∧
        RunsO O w p ω body st ds .normal st₁ ds₁ c₁ ∧
        RunsO O w p ω (.loop e body) st₁ ds₁ o st' ds' c₂ ∧
        c = e.size + c₁ + c₂ + 1) := by
  constructor
  · rintro ⟨f, hf⟩
    cases f with
    | zero => simp [execO] at hf
    | succ f =>
      simp only [execO] at hf
      cases he : e.evalOut w O.isPriv st with
      | none => simp [he] at hf
      | some v =>
        simp only [he] at hf
        by_cases hv : v = 0
        · subst hv
          simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hf
          exact Or.inl ⟨rfl, hf.1.symm, hf.2.1.symm, hf.2.2.1.symm, hf.2.2.2.symm⟩
        · simp only [hv, ↓reduceIte] at hf
          cases hbody : execO O w p ω f body st ds with
          | none => simp [hbody] at hf
          | some res₁ =>
            rcases res₁ with ⟨o₁, st₁, ds₁, c₁⟩
            cases o₁ with
            | returned u =>
              simp only [hbody, Option.some.injEq, Prod.mk.injEq] at hf
              obtain ⟨rfl, rfl, rfl, rfl⟩ := hf
              exact Or.inr (Or.inl ⟨v, u, c₁, rfl, hv, ⟨f, hbody⟩, rfl, rfl⟩)
            | normal =>
              simp only [hbody] at hf
              cases hloop : execO O w p ω f (.loop e body) st₁ ds₁ with
              | none => simp [hloop] at hf
              | some res₂ =>
                rcases res₂ with ⟨o₂, st₂, ds₂, c₂⟩
                simp only [hloop, Option.some.injEq, Prod.mk.injEq] at hf
                obtain ⟨rfl, rfl, rfl, rfl⟩ := hf
                exact Or.inr (Or.inr ⟨v, st₁, ds₁, c₁, c₂, rfl, hv, ⟨f, hbody⟩, ⟨f, hloop⟩, rfl⟩)
  · rintro (⟨he, rfl, rfl, rfl, rfl⟩ | ⟨v, u, c₁, he, hv, ⟨f, hf⟩, rfl, rfl⟩ |
        ⟨v, st₁, ds₁, c₁, c₂, he, hv, ⟨f₁, hf₁⟩, ⟨f₂, hf₂⟩, rfl⟩)
    · exact ⟨1, by simp [execO, he]⟩
    · exact ⟨f + 1, by simp [execO, he, hv, hf]⟩
    · refine ⟨max f₁ f₂ + 1, ?_⟩
      have hf₁' := execO_fuel_mono hf₁ (Nat.le_max_left f₁ f₂)
      have hf₂' := execO_fuel_mono hf₂ (Nat.le_max_right f₁ f₂)
      simp [execO, he, hv, hf₁', hf₂']

theorem runsO_call_iff {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program} {ω : ℕ → Bool}
    {r f : ℕ} {args : List Expr} {st : State} {ds : σ} {o : Outcome} {st' : State} {ds' : σ}
    {c : ℕ} :
    RunsO O w p ω (.call r f args) st ds o st' ds' c ↔
      ∃ vs u mem' pos' c₁,
        evalArgsOut w O.isPriv st args = some vs ∧
        RunsCallO O w p ω f vs st.mem st.pos ds u mem' pos' ds' c₁ ∧
        o = .normal ∧
        st' = ⟨mem', Function.update st.regs r u, pos'⟩ ∧
        c = argsSize args + c₁ + 1 := by
  constructor
  · rintro ⟨fuel, hf⟩
    cases fuel with
    | zero => simp [execO] at hf
    | succ fuel =>
      simp only [execO] at hf
      cases hargs : evalArgsOut w O.isPriv st args with
      | none => simp [hargs] at hf
      | some vs =>
        simp only [hargs] at hf
        cases hO : O.call f with
        | some fn =>
          simp only [hO] at hf
          cases hfn : fn ds vs with
          | none => simp [hfn] at hf
          | some res =>
            rcases res with ⟨u, ds₁⟩
            simp only [hfn] at hf
            split_ifs at hf with hu
            simp only [Option.some.injEq, Prod.mk.injEq] at hf
            obtain ⟨rfl, rfl, rfl, rfl⟩ := hf
            exact ⟨vs, u, st.mem, st.pos, 0, rfl, by simp [RunsCallO, hO, hfn, hu], rfl, rfl,
              by simp⟩
        | none =>
          simp only [hO] at hf
          cases hproc : p.procs[f]? with
          | none => simp [hproc] at hf
          | some body =>
            simp only [hproc] at hf
            cases hbody : execO O w p ω fuel body { st with regs := fun i => vs.getD i 0 } ds with
            | none => simp only [hbody] at hf; cases hf
            | some res =>
              rcases res with ⟨o₁, st₁, ds₁, c₁⟩
              simp only [hbody, Option.some.injEq, Prod.mk.injEq] at hf
              obtain ⟨rfl, rfl, rfl, rfl⟩ := hf
              exact ⟨vs, o₁.value, st₁.mem, st₁.pos, c₁, rfl,
                by simp only [RunsCallO, hO]; exact ⟨body, o₁, st₁, hproc, ⟨fuel, hbody⟩, rfl, rfl, rfl⟩,
                rfl, rfl, rfl⟩
  · rintro ⟨vs, u, mem', pos', c₁, hargs, hcall, rfl, rfl, rfl⟩
    cases hO : O.call f with
    | some fn =>
      simp only [RunsCallO, hO] at hcall
      obtain ⟨hfn, hu, rfl, rfl, rfl⟩ := hcall
      exact ⟨1, by simp [execO, hargs, hO, hfn, hu]⟩
    | none =>
      simp only [RunsCallO, hO] at hcall
      obtain ⟨body, o₁, st₁, hproc, ⟨fuel, hbody⟩, rfl, rfl, rfl⟩ := hcall
      refine ⟨fuel + 1, ?_⟩
      simp only [execO, hargs, hO, hproc]
      have hbody' : execO O w p ω fuel body { st with regs := fun i => vs.getD i 0 } ds =
          some (o₁, st₁, ds', c₁) := hbody
      rw [hbody']

theorem runsO_call_oracle_iff {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program} {ω : ℕ → Bool}
    {r f : ℕ} {fn : σ → List ℕ → Option (ℕ × σ)} (hO : O.call f = some fn)
    {args : List Expr} {st : State} {ds : σ} {o : Outcome} {st' : State} {ds' : σ} {c : ℕ} :
    RunsO O w p ω (.call r f args) st ds o st' ds' c ↔
      ∃ vs u, evalArgsOut w O.isPriv st args = some vs ∧
        fn ds vs = some (u, ds') ∧ u < 2 ^ w ∧
        o = .normal ∧ st' = { st with regs := Function.update st.regs r u } ∧
        c = argsSize args + 1 := by
  rw [runsO_call_iff]
  simp only [RunsCallO, hO]
  constructor
  · rintro ⟨vs, u, mem', pos', c₁, hargs, ⟨hfn, hu, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
    exact ⟨vs, u, hargs, hfn, hu, rfl, rfl, by simp⟩
  · rintro ⟨vs, u, hargs, hfn, hu, rfl, rfl, rfl⟩
    exact ⟨vs, u, st.mem, st.pos, 0, hargs, ⟨hfn, hu, rfl, rfl, rfl⟩, rfl, rfl, by simp⟩

theorem runsO_call_proc_iff {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program} {ω : ℕ → Bool}
    {r f : ℕ} (hO : O.call f = none) {args : List Expr} {st : State} {ds : σ}
    {o : Outcome} {st' : State} {ds' : σ} {c : ℕ} :
    RunsO O w p ω (.call r f args) st ds o st' ds' c ↔
      ∃ vs body o₁ st₁ c₁,
        evalArgsOut w O.isPriv st args = some vs ∧
        p.procs[f]? = some body ∧
        RunsO O w p ω body (startState vs st.mem st.pos) ds o₁ st₁ ds' c₁ ∧
        o = .normal ∧ st' = { st₁ with regs := Function.update st.regs r o₁.value } ∧
        c = argsSize args + c₁ + 1 := by
  rw [runsO_call_iff]
  simp only [RunsCallO, hO]
  constructor
  · rintro ⟨vs, u, mem', pos', c₁, hargs, ⟨body, o₁, st₁, hproc, hbody, rfl, rfl, rfl⟩,
      rfl, rfl, rfl⟩
    exact ⟨vs, body, o₁, st₁, c₁, hargs, hproc, hbody, rfl, rfl, rfl⟩
  · rintro ⟨vs, body, o₁, st₁, c₁, hargs, hproc, hbody, rfl, rfl, rfl⟩
    exact ⟨vs, o₁.value, st₁.mem, st₁.pos, c₁, hargs,
      ⟨body, o₁, st₁, hproc, hbody, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

theorem runsO_ret_iff {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program} {ω : ℕ → Bool}
    {e : Expr} {st : State} {ds : σ} {o : Outcome} {st' : State} {ds' : σ} {c : ℕ} :
    RunsO O w p ω (.ret e) st ds o st' ds' c ↔
      ∃ v, e.evalOut w O.isPriv st = some v ∧ o = .returned v ∧ st' = st ∧ ds' = ds ∧
        c = e.size + 1 := by
  constructor
  · rintro ⟨f, hf⟩
    cases f with
    | zero => simp [execO] at hf
    | succ f =>
      simp only [execO] at hf
      cases he : e.evalOut w O.isPriv st with
      | none => simp [he] at hf
      | some v =>
        simp only [he, Option.some.injEq, Prod.mk.injEq] at hf
        exact ⟨v, rfl, hf.1.symm, hf.2.1.symm, hf.2.2.1.symm, hf.2.2.2.symm⟩
  · rintro ⟨v, he, rfl, rfl, rfl, rfl⟩; exact ⟨1, by simp [execO, he]⟩

theorem runsToO_iff_exists_runsO {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program} {ds₀ : σ}
    {input : List ℕ} {ω : ℕ → Bool} {out : List ℕ} {ds' : σ} {cost : ℕ} :
    RunsToO O w p ds₀ input ω out ds' cost ↔
      ∃ o st,
        RunsO O w p ω (.call 0 0 [.const input.length])
          { mem := initMem input, regs := fun _ => 0, pos := 0 } ds₀ o st ds' cost ∧
        (List.range (st.regs 0)).all (fun i => !O.isPriv i) = true ∧
        out = (List.range (st.regs 0)).map st.mem := by
  constructor
  · rintro ⟨fuel, hrun⟩
    unfold runO at hrun
    cases hex : execO O w p ω fuel (.call 0 0 [.const input.length])
        { mem := initMem input, regs := fun _ => 0, pos := 0 } ds₀ with
    | none => simp [hex] at hrun
    | some res =>
      rcases res with ⟨o, st, ds₁, c⟩
      simp only [hex] at hrun
      split_ifs at hrun with hall
      simp only [Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl, rfl⟩ := hrun
      exact ⟨o, st, ⟨fuel, hex⟩, hall, rfl⟩
  · rintro ⟨o, st, ⟨fuel, hex⟩, hall, rfl⟩
    refine ⟨fuel, ?_⟩
    simp [runO, hex, hall]

/-! ### Call-graph reachability and transfer between oracles -/

/-- Statement `s` directly contains a call to procedure `f`. -/
def Stmt.DirectCalls (f : ℕ) : Stmt → Prop
  | .seq s t => s.DirectCalls f ∨ t.DirectCalls f
  | .cond _ s t => s.DirectCalls f ∨ t.DirectCalls f
  | .loop _ body => body.DirectCalls f
  | .call _ g _ => g = f
  | _ => False

/-- Procedure `g` is reachable from procedure `f` by zero or more calls in `p`. -/
inductive Program.Reaches (p : Program) (f : ℕ) : ℕ → Prop
  | refl : p.Reaches f f
  | step {g h : ℕ} {body : Stmt} :
      p.Reaches f g → p.procs[g]? = some body → body.DirectCalls h → p.Reaches f h

theorem Program.Reaches.trans {p : Program} {f g h : ℕ}
    (h1 : p.Reaches f g) (h2 : p.Reaches g h) : p.Reaches f h := by
  induction h2 with
  | refl => exact h1
  | step _ hproc hcall ih => exact .step ih hproc hcall

/-- Every procedure reachable from a call inside `s` satisfies `P`. -/
def Stmt.AllCalls (p : Program) (P : ℕ → Prop) (s : Stmt) : Prop :=
  ∀ g, s.DirectCalls g → ∀ h, p.Reaches g h → P h

/-- Procedure `f` of `p` never reaches an oracle index of `O` (directly or through other
procedures). -/
def Program.NoOracle {σ : Type} (O : Oracle σ) (p : Program) (f : ℕ) : Prop :=
  ∀ g, p.Reaches f g → O.call g = none

theorem Stmt.AllCalls.seq_left {p : Program} {P : ℕ → Prop} {s t : Stmt}
    (h : (Stmt.seq s t).AllCalls p P) : s.AllCalls p P :=
  fun g hg => h g (Or.inl hg)

theorem Stmt.AllCalls.seq_right {p : Program} {P : ℕ → Prop} {s t : Stmt}
    (h : (Stmt.seq s t).AllCalls p P) : t.AllCalls p P :=
  fun g hg => h g (Or.inr hg)

theorem Stmt.AllCalls.cond_left {p : Program} {P : ℕ → Prop} {e : Expr} {s t : Stmt}
    (h : (Stmt.cond e s t).AllCalls p P) : s.AllCalls p P :=
  fun g hg => h g (Or.inl hg)

theorem Stmt.AllCalls.cond_right {p : Program} {P : ℕ → Prop} {e : Expr} {s t : Stmt}
    (h : (Stmt.cond e s t).AllCalls p P) : t.AllCalls p P :=
  fun g hg => h g (Or.inr hg)

theorem Stmt.AllCalls.loop_body {p : Program} {P : ℕ → Prop} {e : Expr} {body : Stmt}
    (h : (Stmt.loop e body).AllCalls p P) : body.AllCalls p P :=
  fun g hg => h g hg

theorem Program.NoOracle.body_allCalls {σ : Type} {O : Oracle σ} {p : Program} {f : ℕ} {body : Stmt}
    (hno : p.NoOracle O f) (hproc : p.procs[f]? = some body) :
    body.AllCalls p (fun g => O.call g = none) :=
  fun _ hg h hgh => hno h ((Program.Reaches.step .refl hproc hg).trans hgh)

/-- If two oracles have the same `isPriv` and a statement never reaches any oracle index of either,
then `execO` behaves identically under both and leaves each oracle state unchanged. -/
theorem execO_transfer {σ₁ σ₂ : Type} {O₁ : Oracle σ₁} {O₂ : Oracle σ₂}
    (hpriv : O₁.isPriv = O₂.isPriv) {w : ℕ} {p : Program} {ω : ℕ → Bool} :
    ∀ {fuel : ℕ} {s : Stmt} {st : State} {ds₁ : σ₁} {ds₂ : σ₂}
      {o : Outcome} {st' : State} {ds₁' : σ₁} {c : ℕ},
      s.AllCalls p (fun g => O₁.call g = none ∧ O₂.call g = none) →
      execO O₁ w p ω fuel s st ds₁ = some (o, st', ds₁', c) →
      ds₁' = ds₁ ∧ execO O₂ w p ω fuel s st ds₂ = some (o, st', ds₂, c) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ h; simp [execO] at h
  | succ fuel ih =>
    intro s st ds₁ ds₂ o st' ds₁' c hall h
    cases s with
    | nop =>
      simp only [execO, Option.some.injEq, Prod.mk.injEq] at h ⊢
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h; exact ⟨rfl, rfl, rfl, trivial, rfl⟩
    | assign r e =>
      simp only [execO, hpriv] at h ⊢
      cases he : e.evalOut w O₂.isPriv st with
      | none => simp [he] at h
      | some v =>
        simp only [he, Option.some.injEq, Prod.mk.injEq] at h ⊢
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h; exact ⟨rfl, rfl, rfl, trivial, rfl⟩
    | store a e =>
      simp only [execO, hpriv] at h ⊢
      cases ha : a.evalOut w O₂.isPriv st with
      | none => simp [ha] at h
      | some x =>
        cases he : e.evalOut w O₂.isPriv st with
        | none => simp [ha, he] at h
        | some v =>
          simp only [ha, he] at h ⊢
          cases hp : O₂.isPriv x with
          | true => simp [hp] at h
          | false =>
            simp only [hp, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h ⊢
            obtain ⟨rfl, rfl, rfl, rfl⟩ := h; exact ⟨rfl, rfl, rfl, trivial, rfl⟩
    | rand r =>
      simp only [execO, Option.some.injEq, Prod.mk.injEq] at h ⊢
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h; exact ⟨rfl, rfl, rfl, trivial, rfl⟩
    | seq s t =>
      simp only [execO] at h ⊢
      cases hs : execO O₁ w p ω fuel s st ds₁ with
      | none => simp [hs] at h
      | some res₁ =>
        rcases res₁ with ⟨o₁, st₁, ds₁_mid, c₁⟩
        obtain ⟨rfl, hs₂⟩ := ih (ds₂ := ds₂) hall.seq_left hs
        cases o₁ with
        | returned v =>
          simp only [hs, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h
          simp [hs₂]
        | normal =>
          simp only [hs] at h
          cases ht : execO O₁ w p ω fuel t st₁ ds₁_mid with
          | none => simp [ht] at h
          | some res₂ =>
            rcases res₂ with ⟨o₂, st₂, ds₁_end, c₂⟩
            obtain ⟨rfl, ht₂⟩ := ih (ds₂ := ds₂) hall.seq_right ht
            simp only [ht, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl, rfl⟩ := h
            simp [hs₂, ht₂]
    | cond e s t =>
      simp only [execO, hpriv] at h ⊢
      cases he : e.evalOut w O₂.isPriv st with
      | none => simp [he] at h
      | some v =>
        simp only [he] at h ⊢
        have hbr_all : (if v = 0 then t else s).AllCalls p
            (fun g => O₁.call g = none ∧ O₂.call g = none) := by
          split_ifs; exact hall.cond_right; exact hall.cond_left
        cases hbr : execO O₁ w p ω fuel (if v = 0 then t else s) st ds₁ with
        | none => simp [hbr] at h
        | some res =>
          rcases res with ⟨o₁, st₁, ds₁_end, c₁⟩
          obtain ⟨rfl, hbr₂⟩ := ih (ds₂ := ds₂) hbr_all hbr
          simp only [hbr, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h
          simp [hbr₂]
    | loop e body =>
      simp only [execO, hpriv] at h ⊢
      cases he : e.evalOut w O₂.isPriv st with
      | none => simp [he] at h
      | some v =>
        simp only [he] at h ⊢
        by_cases hv : v = 0
        · simp only [hv, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h ⊢
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h; exact ⟨rfl, rfl, rfl, trivial, rfl⟩
        · simp only [hv, ↓reduceIte] at h ⊢
          cases hb : execO O₁ w p ω fuel body st ds₁ with
          | none => simp [hb] at h
          | some res₁ =>
            rcases res₁ with ⟨o₁, st₁, ds₁_mid, c₁⟩
            obtain ⟨rfl, hb₂⟩ := ih (ds₂ := ds₂) hall.loop_body hb
            cases o₁ with
            | returned u =>
              simp only [hb, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl, rfl⟩ := h
              simp [hb₂]
            | normal =>
              simp only [hb] at h
              cases hl : execO O₁ w p ω fuel (.loop e body) st₁ ds₁_mid with
              | none => simp [hl] at h
              | some res₂ =>
                rcases res₂ with ⟨o₂, st₂, ds₁_end, c₂⟩
                obtain ⟨rfl, hl₂⟩ := ih (ds₂ := ds₂) hall hl
                simp only [hl, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl, rfl, rfl⟩ := h
                simp [hb₂, hl₂]
    | call r f args =>
      simp only [execO, hpriv] at h ⊢
      cases hargs : evalArgsOut w O₂.isPriv st args with
      | none => simp [hargs] at h
      | some vs =>
        have ⟨hO₁, hO₂⟩ := hall f rfl f .refl
        simp only [hargs, hO₁, hO₂] at h ⊢
        cases hproc : p.procs[f]? with
        | none => simp [hproc] at h
        | some body =>
          simp only [hproc] at h ⊢
          have hbody_all : body.AllCalls p (fun g => O₁.call g = none ∧ O₂.call g = none) :=
            fun _ hg k hgk => hall f rfl k ((Program.Reaches.step .refl hproc hg).trans hgk)
          cases hbody : execO O₁ w p ω fuel body { st with regs := fun i => vs.getD i 0 } ds₁ with
          | none => simp only [hbody] at h; cases h
          | some res =>
            rcases res with ⟨o₁, st₁, ds₁_end, c₁⟩
            obtain ⟨rfl, hbody₂⟩ := ih (ds₂ := ds₂) hbody_all hbody
            simp only [hbody, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl, rfl⟩ := h
            refine ⟨rfl, ?_⟩
            rw [hbody₂]
    | ret e =>
      simp only [execO, hpriv] at h ⊢
      cases he : e.evalOut w O₂.isPriv st with
      | none => simp [he] at h
      | some v =>
        simp only [he, Option.some.injEq, Prod.mk.injEq] at h ⊢
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h; exact ⟨rfl, rfl, rfl, trivial, rfl⟩

/-- **Transfer theorem for `RunsO`**: two oracles with the same `isPriv` agree identically on
every statement whose reachable calls avoid both oracles, and leave the oracle state unchanged. -/
theorem RunsO.transfer {σ₁ σ₂ : Type} {O₁ : Oracle σ₁} {O₂ : Oracle σ₂}
    (hpriv : O₁.isPriv = O₂.isPriv) {w : ℕ} {p : Program} {ω : ℕ → Bool} {s : Stmt}
    {st : State} {ds₁ : σ₁} {ds₂ : σ₂} {o : Outcome} {st' : State} {ds₁' : σ₁} {c : ℕ}
    (hall : s.AllCalls p (fun g => O₁.call g = none ∧ O₂.call g = none))
    (hrun : RunsO O₁ w p ω s st ds₁ o st' ds₁' c) :
    ds₁' = ds₁ ∧ RunsO O₂ w p ω s st ds₂ o st' ds₂ c := by
  obtain ⟨fuel, hf⟩ := hrun
  obtain ⟨rfl, hf₂⟩ := execO_transfer hpriv hall hf
  exact ⟨rfl, fuel, hf₂⟩

/-- For an oracle with `O.isPriv = fun _ => false`, any statement whose reachable calls avoid `O`
has the exact same runs as in `exec` (leaving `ds` unchanged). -/
theorem runsO_iff_runs_of_allCalls {σ : Type} {O : Oracle σ} (hpriv : O.isPriv = fun _ => false)
    {w : ℕ} {p : Program} {ω : ℕ → Bool} {s : Stmt} {st : State} {ds : σ}
    {o : Outcome} {st' : State} {ds' : σ} {c : ℕ}
    (hall : s.AllCalls p (fun g => O.call g = none)) :
    RunsO O w p ω s st ds o st' ds' c ↔ Runs w p ω s st o st' c ∧ ds' = ds := by
  constructor
  · intro hrun
    have ⟨rfl, hnone⟩ := hrun.transfer (O₂ := Oracle.none) hpriv (ds₂ := ())
      (fun g hg k hgk => ⟨hall g hg k hgk, rfl⟩)
    exact ⟨runsO_none_iff.mp hnone, rfl⟩
  · rintro ⟨hrun, rfl⟩
    have hnone : RunsO Oracle.none w p ω s st () o st' () c := runsO_none_iff.mpr hrun
    exact (hnone.transfer (O₂ := O) hpriv.symm (ds₂ := ds')
      (fun g hg k hgk => ⟨rfl, hall g hg k hgk⟩)).2

end WordRAM
