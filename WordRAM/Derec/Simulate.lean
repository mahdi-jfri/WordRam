module

public import WordRAM.Derec.SimExec

/-!
# Input/output phases and the main derecursion theorem

This file proves the three remaining phases of `compileHost Q` (`runs_moveInput`, `runs_initFrame0`,
`runs_moveOutput`) and combines them with `sim_execD` to prove `compileHost_runsTo`, which gives
the exact statement of `derec_runsToD`.
-/

@[expose] public section

namespace WordRAM.Derec

open WordRAM

/-! ### Phase 1: moving the input to even cells -/

private theorem runs_moveInput_loop {w : ℕ} {H : Program} {ω : ℕ → Bool} {x : List ℕ}
    (hw : 2 < 2 ^ (w + 1)) (hn : x.length < 2 ^ w) :
    ∀ m, m ≤ x.length → ∀ (st : State),
      st.regs regVal = m →
      (∀ a < m, st.mem a = initMem x a) →
      (∀ a, m ≤ a → st.mem (2 * a) = initMem x a) →
      ∃ st', Runs (w + 1) H ω
        (.loop (.reg regVal)
          (.seq (.assign regVal (.bin .sub (.reg regVal) (.const 1)))
            (.store (.bin .mul (.const 2) (.reg regVal)) (.load (.reg regVal)))))
        st .normal st' (13 * m + 2) ∧
        st'.regs regLen = st.regs regLen ∧
        st'.pos = st.pos ∧
        (∀ a, st'.mem (2 * a) = initMem x a) := by
  intro m
  induction m with
  | zero =>
    intro _ st hval _ hge
    refine ⟨st, ?_, rfl, rfl, fun a => hge a (Nat.zero_le a)⟩
    rw [runs_loop_iff]
    exact Or.inl ⟨Expr.eval_reg_of_eq hval, rfl, rfl, by simp⟩
  | succ m ih =>
    intro hm st hval hlt hge
    have hm1_lt : m + 1 < 2 ^ (w + 1) := by rw [pow_succ]; omega
    have h2m_lt : 2 * m < 2 ^ (w + 1) := by rw [pow_succ]; omega
    set st1 : State := { st with regs := Function.update st.regs regVal m }
    have h1 : Runs (w + 1) H ω (.assign regVal (.bin .sub (.reg regVal) (.const 1)))
        st .normal st1 4 := by
      rw [runs_assign_iff]
      exact ⟨m, Expr.eval_eq_of_eq
        (Expr.eval_sub (Expr.eval_reg_of_eq hval) (Expr.eval_const (by omega)) hm1_lt) (by omega),
        rfl, rfl, by simp⟩
    set st2 : State := { st1 with mem := Function.update st1.mem (2 * m) (initMem x m) }
    have h2 : Runs (w + 1) H ω (.store (.bin .mul (.const 2) (.reg regVal)) (.load (.reg regVal)))
        st1 .normal st2 6 := by
      rw [runs_store_iff]
      refine ⟨2 * m, initMem x m,
        Expr.eval_mul (Expr.eval_const hw) (Expr.eval_reg_of_eq (by simp [st1])) h2m_lt,
        Expr.eval_load_of_eq (Expr.eval_reg_of_eq (by simp [st1])) (hlt m (by omega)),
        rfl, rfl, by simp⟩
    have hbody : Runs (w + 1) H ω
        (.seq (.assign regVal (.bin .sub (.reg regVal) (.const 1)))
          (.store (.bin .mul (.const 2) (.reg regVal)) (.load (.reg regVal))))
        st .normal st2 11 := by
      rw [runs_seq_iff]; exact Or.inr ⟨st1, 4, 6, h1, h2, rfl⟩
    have hlt2 : ∀ a < m, st2.mem a = initMem x a := fun a ha => by
      simp only [st2, st1, Function.update_of_ne (show a ≠ 2 * m by omega), hlt a (by omega)]
    have hge2 : ∀ a, m ≤ a → st2.mem (2 * a) = initMem x a := fun a ha => by
      by_cases ham : a = m
      · subst ham; simp [st2]
      · simp only [st2, st1, Function.update_of_ne (show 2 * a ≠ 2 * m by omega), hge a (by omega)]
    obtain ⟨st', hrest, hlen', hpos', heven'⟩ := ih (by omega) st2 (by simp [st2, st1]) hlt2 hge2
    refine ⟨st', ?_, ?_, ?_, heven'⟩
    · rw [runs_loop_iff]
      exact Or.inr (Or.inr ⟨m + 1, st2, 11, 13 * m + 2, Expr.eval_reg_of_eq hval,
        by omega, hbody, hrest, by simp; omega⟩)
    · rw [hlen']; simp only [st2, st1, Function.update_of_ne (by decide : regLen ≠ regVal)]
    · exact hpos'

theorem runs_moveInput {w : ℕ} {H : Program} {ω : ℕ → Bool} {x : List ℕ}
    (hw : 2 < 2 ^ (w + 1)) (hn : x.length < 2 ^ w) :
    ∃ st', Runs (w + 1) H ω moveInput
      { mem := initMem x, regs := fun i => [x.length].getD i 0, pos := 0 }
      .normal st' (13 * x.length + 5) ∧
      st'.regs regLen = x.length ∧
      st'.pos = 0 ∧
      (∀ a, st'.mem (2 * a) = initMem x a) := by
  set st0 : State := { mem := initMem x, regs := fun i => [x.length].getD i 0, pos := 0 }
  set st1 : State := { st0 with regs := Function.update st0.regs regVal x.length }
  have h1 : Runs (w + 1) H ω (.assign regVal (.reg regLen)) st0 .normal st1 2 := by
    rw [runs_assign_iff]
    exact ⟨x.length, Expr.eval_reg_of_eq (by simp [st0, regLen]), rfl, rfl, by simp⟩
  have hge1 : ∀ a, x.length ≤ a → st1.mem (2 * a) = initMem x a := fun a ha => by
    simp only [st1, st0, initMem, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by omega : x.length ≤ 2 * a),
      List.getElem?_eq_none ha]
  obtain ⟨st', hloop, hlen', hpos', heven'⟩ :=
    runs_moveInput_loop (H := H) (ω := ω) hw hn x.length le_rfl st1 (by simp [st1])
      (fun _ _ => rfl) hge1
  refine ⟨st', ?_, ?_, hpos', heven'⟩
  · simp only [moveInput]
    rw [runs_seq_iff]
    exact Or.inr ⟨st1, 2, 13 * x.length + 2, h1, hloop, by omega⟩
  · rw [hlen']
    simp only [st1, Function.update_of_ne (by decide : regLen ≠ regVal)]
    rfl

/-! ### Phase 2: initializing frame `0` -/

theorem runs_initFrame0 {w R entry0 n : ℕ} {H : Program} {ω : ℕ → Bool} {st : State}
    (hR : 1 ≤ R)
    (hF : 2 * frameSize R < 2 ^ (w + 1))
    (hentry : entry0 < 2 ^ (w + 1))
    (hlen : st.regs regLen = n) :
    ∃ st' c, Runs (w + 1) H ω (initFrame0 R entry0) st .normal st' c ∧
      c ≤ 6 * R + 22 ∧
      st'.pos = st.pos ∧
      st'.regs regSP = 0 ∧
      st'.regs regPC = entry0 ∧
      (∀ a, st'.mem (2 * a) = st.mem (2 * a)) ∧
      st'.mem 1 = 0 ∧
      st'.mem 3 = 0 ∧
      (∀ r < R, st'.mem (2 * r + 5) = [n].getD r 0) := by
  have h5 : 5 < 2 ^ (w + 1) := by simp [frameSize] at hF; omega
  set st1 : State := { st with regs := Function.update st.regs regSP 0 }
  have hr1 : Runs (w + 1) H ω (.assign regSP (.const 0)) st .normal st1 2 := by
    rw [runs_assign_iff]; exact ⟨0, Expr.eval_const (Nat.two_pow_pos _), rfl, rfl, by simp⟩
  set st2 : State := { st1 with regs := Function.update st1.regs regTmp 0 }
  have hr2 : Runs (w + 1) H ω (.assign regTmp (.const 0)) st1 .normal st2 2 := by
    rw [runs_assign_iff]; exact ⟨0, Expr.eval_const (Nat.two_pow_pos _), rfl, rfl, by simp⟩
  set st3 : State := { st2 with mem := Function.update st2.mem 1 0 }
  have hr3 : Runs (w + 1) H ω (.store (.const 1) (.const 0)) st2 .normal st3 3 := by
    rw [runs_store_iff]
    exact ⟨1, 0, Expr.eval_const (by omega), Expr.eval_const (Nat.two_pow_pos _), rfl, rfl, by simp⟩
  set st4 : State := { st3 with mem := Function.update st3.mem 3 0 }
  have hr4 : Runs (w + 1) H ω (.store (.const 3) (.const 0)) st3 .normal st4 3 := by
    rw [runs_store_iff]
    exact ⟨3, 0, Expr.eval_const (by omega), Expr.eval_const (Nat.two_pow_pos _), rfl, rfl, by simp⟩
  have hlen4 : st4.regs regLen = n := by
    simp only [st4, st3, st2, st1,
      Function.update_of_ne (by decide : regLen ≠ regTmp),
      Function.update_of_ne (by decide : regLen ≠ regSP), hlen]
  set st5 : State := { st4 with mem := Function.update st4.mem 5 n }
  have hr5 : Runs (w + 1) H ω (.store (.const 5) (.reg regLen)) st4 .normal st5 3 := by
    rw [runs_store_iff]
    exact ⟨5, n, Expr.eval_const h5, Expr.eval_reg_of_eq hlen4, rfl, rfl, by simp⟩
  obtain ⟨st6, c6, hr6, hc6, hreg6, hpos6, hset6, hpres6⟩ :=
    runs_emitZeroRegs (H := H) (ω := ω) (R := R) (d := 0) (i := 1) (n := R - 1) (stH := st5)
      hF (by omega) (by simp [st5, st4, st3, st2]) (by omega)
  set st7 : State := { st6 with regs := Function.update st6.regs regPC entry0 }
  have hr7 : Runs (w + 1) H ω (.assign regPC (.const entry0)) st6 .normal st7 2 := by
    rw [runs_assign_iff]; exact ⟨entry0, Expr.eval_const hentry, rfl, rfl, by simp⟩
  have hr67 : Runs (w + 1) H ω (.seq (emitZeroRegs 1 (R - 1)) (.assign regPC (.const entry0)))
      st5 .normal st7 (c6 + 2 + 1) := by
    rw [runs_seq_iff]; exact Or.inr ⟨st6, c6, 2, hr6, hr7, rfl⟩
  have hr57 : Runs (w + 1) H ω
      (.seq (.store (.const 5) (.reg regLen))
        (.seq (emitZeroRegs 1 (R - 1)) (.assign regPC (.const entry0))))
      st4 .normal st7 (3 + (c6 + 2 + 1) + 1) := by
    rw [runs_seq_iff]; exact Or.inr ⟨st5, 3, _, hr5, hr67, rfl⟩
  have hr47 : Runs (w + 1) H ω
      (.seq (.store (.const 3) (.const 0))
        (.seq (.store (.const 5) (.reg regLen))
          (.seq (emitZeroRegs 1 (R - 1)) (.assign regPC (.const entry0)))))
      st3 .normal st7 (3 + (3 + (c6 + 2 + 1) + 1) + 1) := by
    rw [runs_seq_iff]; exact Or.inr ⟨st4, 3, _, hr4, hr57, rfl⟩
  have hr37 : Runs (w + 1) H ω
      (.seq (.store (.const 1) (.const 0))
        (.seq (.store (.const 3) (.const 0))
          (.seq (.store (.const 5) (.reg regLen))
            (.seq (emitZeroRegs 1 (R - 1)) (.assign regPC (.const entry0))))))
      st2 .normal st7 (3 + (3 + (3 + (c6 + 2 + 1) + 1) + 1) + 1) := by
    rw [runs_seq_iff]; exact Or.inr ⟨st3, 3, _, hr3, hr47, rfl⟩
  have hr27 : Runs (w + 1) H ω
      (.seq (.assign regTmp (.const 0))
        (.seq (.store (.const 1) (.const 0))
          (.seq (.store (.const 3) (.const 0))
            (.seq (.store (.const 5) (.reg regLen))
              (.seq (emitZeroRegs 1 (R - 1)) (.assign regPC (.const entry0)))))))
      st1 .normal st7 (2 + (3 + (3 + (3 + (c6 + 2 + 1) + 1) + 1) + 1) + 1) := by
    rw [runs_seq_iff]; exact Or.inr ⟨st2, 2, _, hr2, hr37, rfl⟩
  have hall : Runs (w + 1) H ω (initFrame0 R entry0) st .normal st7
      (2 + (2 + (3 + (3 + (3 + (c6 + 2 + 1) + 1) + 1) + 1) + 1) + 1) := by
    simp only [initFrame0]
    rw [runs_seq_iff]
    exact Or.inr ⟨st1, 2, _, hr1, hr27, rfl⟩
  refine ⟨st7, _, hall, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [st7, hpos6, st5, st4, st3, st2, st1]
  · simp only [st7, Function.update_of_ne (by decide : regSP ≠ regPC), hreg6,
      st5, st4, st3, st2, st1, Function.update_of_ne (by decide : regSP ≠ regTmp),
      Function.update_self]
  · simp [st7]
  · intro a
    simp only [st7]
    rw [hpres6 (2 * a) (fun j _ => by omega)]
    simp [st5, st4, st3, st2, st1,
      Function.update_of_ne (show 2 * a ≠ 5 by omega),
      Function.update_of_ne (show 2 * a ≠ 3 by omega)]
  · simp only [st7]
    rw [hpres6 1 (fun j _ => by omega)]
    simp [st5, st4, st3]
  · simp only [st7]
    rw [hpres6 3 (fun j _ => by omega)]
    simp [st5, st4]
  · intro r hr
    simp only [st7]
    cases r with
    | zero =>
      rw [hpres6 5 (fun j _ => by omega)]
      simp [st5]
    | succ r' =>
      have h0 := hset6 r' (by omega)
      have hidx : 2 * frameSize R * 0 + 2 * (1 + r') + 5 = 2 * (r' + 1) + 5 := by omega
      rw [hidx] at h0
      rw [h0]
      rfl

/-! ### Phase 4: moving the output from even cells back to `0, …, l - 1` -/

private theorem runs_moveOutput_loop {w l : ℕ} {H : Program} {ω : ℕ → Bool}
    {outMem : ℕ → ℕ} (hw : 2 < 2 ^ (w + 1)) (hl : l < 2 ^ w) :
    ∀ rem i, i + rem = l → ∀ (st : State),
      st.regs regTmp = i →
      st.regs regVal = l →
      (∀ j < i, st.mem j = outMem j) →
      (∀ j, i ≤ j → st.mem (2 * j) = outMem j) →
      ∃ st', Runs (w + 1) H ω
        (.loop (.bin .lt (.reg regTmp) (.reg regVal))
          (.seq (.store (.reg regTmp) (.load (.bin .mul (.const 2) (.reg regTmp))))
            (.assign regTmp (.bin .add (.reg regTmp) (.const 1)))))
        st .normal st' (15 * rem + 4) ∧
        st'.regs regVal = l ∧
        (∀ j < l, st'.mem j = outMem j) := by
  intro rem
  induction rem with
  | zero =>
    intro i hi st htmp hval hlt _
    refine ⟨st, ?_, hval, fun j hj => hlt j (by omega)⟩
    rw [runs_loop_iff]
    refine Or.inl ⟨?_, rfl, rfl, by simp⟩
    exact Expr.eval_lt_false (Expr.eval_reg_of_eq htmp) (Expr.eval_reg_of_eq hval) (by omega)
      (by omega)
  | succ rem ih =>
    intro i hi st htmp hval hlt hge
    have h2i_lt : 2 * i < 2 ^ (w + 1) := by rw [pow_succ]; omega
    have hi1_lt : i + 1 < 2 ^ (w + 1) := by rw [pow_succ]; omega
    set st1 : State := { st with mem := Function.update st.mem i (outMem i) }
    have h1 : Runs (w + 1) H ω (.store (.reg regTmp) (.load (.bin .mul (.const 2) (.reg regTmp))))
        st .normal st1 6 := by
      rw [runs_store_iff]
      refine ⟨i, outMem i, Expr.eval_reg_of_eq htmp,
        Expr.eval_load_of_eq (Expr.eval_mul (Expr.eval_const hw) (Expr.eval_reg_of_eq htmp) h2i_lt)
          (hge i le_rfl),
        rfl, rfl, by simp⟩
    set st2 : State := { st1 with regs := Function.update st1.regs regTmp (i + 1) }
    have h2 : Runs (w + 1) H ω (.assign regTmp (.bin .add (.reg regTmp) (.const 1)))
        st1 .normal st2 4 := by
      rw [runs_assign_iff]
      exact ⟨i + 1, Expr.eval_add (Expr.eval_reg_of_eq htmp) (Expr.eval_const (by omega)) hi1_lt,
        rfl, rfl, by simp⟩
    have hbody : Runs (w + 1) H ω
        (.seq (.store (.reg regTmp) (.load (.bin .mul (.const 2) (.reg regTmp))))
          (.assign regTmp (.bin .add (.reg regTmp) (.const 1))))
        st .normal st2 11 := by
      rw [runs_seq_iff]; exact Or.inr ⟨st1, 6, 4, h1, h2, rfl⟩
    have hval2 : st2.regs regVal = l := by
      simp only [st2, st1, Function.update_of_ne (by decide : regVal ≠ regTmp), hval]
    have hlt2 : ∀ j < i + 1, st2.mem j = outMem j := fun j hj => by
      by_cases hji : j = i
      · subst hji; simp [st2, st1]
      · simp only [st2, st1, Function.update_of_ne hji, hlt j (by omega)]
    have hge2 : ∀ j, i + 1 ≤ j → st2.mem (2 * j) = outMem j := fun j hj => by
      simp only [st2, st1, Function.update_of_ne (show 2 * j ≠ i by omega), hge j (by omega)]
    obtain ⟨st', hrest, hval', hmem'⟩ := ih (i + 1) (by omega) st2 (by simp [st2]) hval2 hlt2 hge2
    refine ⟨st', ?_, hval', hmem'⟩
    rw [runs_loop_iff]
    exact Or.inr (Or.inr ⟨1, st2, 11, 15 * rem + 4,
      Expr.eval_lt_true (Expr.eval_reg_of_eq htmp) (Expr.eval_reg_of_eq hval) (by omega)
        (by omega),
      by omega, hbody, hrest, by simp; omega⟩)

theorem runs_moveOutput {w l : ℕ} {H : Program} {ω : ℕ → Bool} {outMem : ℕ → ℕ} {st : State}
    (hw : 2 < 2 ^ (w + 1)) (hl : l < 2 ^ w)
    (hval : st.regs regVal = l)
    (heven : ∀ a, st.mem (2 * a) = outMem a) :
    ∃ st', Runs (w + 1) H ω moveOutput st (.returned l) st' (15 * l + 10) ∧
      (∀ j < l, st'.mem j = outMem j) := by
  set st1 : State := { st with regs := Function.update st.regs regTmp 0 }
  have h1 : Runs (w + 1) H ω (.assign regTmp (.const 0)) st .normal st1 2 := by
    rw [runs_assign_iff]; exact ⟨0, Expr.eval_const (Nat.two_pow_pos _), rfl, rfl, by simp⟩
  have hval1 : st1.regs regVal = l := by
    simp only [st1, Function.update_of_ne (by decide : regVal ≠ regTmp), hval]
  obtain ⟨st2, hloop, hval2, hmem2⟩ :=
    runs_moveOutput_loop (H := H) (ω := ω) hw hl l 0 (Nat.zero_add l) st1 (by simp [st1]) hval1
      (fun _ hj => by omega) (fun a _ => heven a)
  have hret : Runs (w + 1) H ω (.ret (.reg regVal)) st2 (.returned l) st2 2 := by
    rw [runs_ret_iff]; exact ⟨l, Expr.eval_reg_of_eq hval2, rfl, rfl, by simp⟩
  have h23 : Runs (w + 1) H ω
      (.seq (.loop (.bin .lt (.reg regTmp) (.reg regVal))
          (.seq (.store (.reg regTmp) (.load (.bin .mul (.const 2) (.reg regTmp))))
            (.assign regTmp (.bin .add (.reg regTmp) (.const 1)))))
        (.ret (.reg regVal))) st1 (.returned l) st2 (15 * l + 4 + 2 + 1) := by
    rw [runs_seq_iff]; exact Or.inr ⟨st2, 15 * l + 4, 2, hloop, hret, rfl⟩
  refine ⟨st2, ?_, hmem2⟩
  simp only [moveOutput]
  rw [runs_seq_iff]
  exact Or.inr ⟨st1, 2, 15 * l + 4 + 2 + 1, h1, h23, by omega⟩

/-! ### Putting all four phases together -/

/-- The compiled host program `compileHost Q` simulates any bounded-depth run of `Q` at one more
bit of word size, with the same output and linear overhead. -/
theorem compileHost_runsTo (Q : Program) :
    ∃ H : Program, H.IsNonRecursive ∧ ∃ A B C F W : ℕ, ∀ w, W ≤ w →
      ∀ x : List ℕ, (∀ v ∈ x, v < 2 ^ w) → ∀ D : ℕ, F * D ≤ 2 ^ w →
        ∀ (ω : ℕ → Bool) (y : List ℕ) (k : ℕ),
          RunsToD w Q D x (subBits (w + 1) w 1 ω) y k →
            ∃ cost, RunsTo (w + 1) H x ω y cost ∧
              cost ≤ A * k + B * (x.length + y.length) + C := by
  refine ⟨compileHost Q, compileHost_isNonRecursive Q,
    simStepConst Q, 15, 6 * progRegBound Q + 50, frameSize (progRegBound Q),
    (compileProg Q).length + frameSize (progRegBound Q) + 3, ?_⟩
  intro w hw x hx D hD ω y k ⟨fuel, hrunD⟩
  -- Unpack `runD` into the execution of procedure 0
  simp only [runD] at hrunD
  cases fuel with
  | zero => simp [execD] at hrunD
  | succ fuel =>
    simp only [execD] at hrunD
    cases D with
    | zero => simp at hrunD
    | succ d₀ =>
      cases hargs : evalArgs w { mem := initMem x, regs := fun _ => 0, pos := 0 } [.const x.length] with
      | none => simp [hargs] at hrunD
      | some vs =>
        cases hproc0 : Q.procs[0]? with
        | none => simp [hargs, hproc0] at hrunD
        | some body0 =>
          simp only [hargs, hproc0] at hrunD
          cases hbody0 : execD w Q (subBits (w + 1) w 1 ω) d₀ fuel body0
              { mem := initMem x, regs := fun i => vs.getD i 0, pos := 0 } with
          | none => simp only [hbody0] at hrunD; cases hrunD
          | some res0 =>
            rcases res0 with ⟨o₀, stQ', c₀⟩
            simp only [hbody0, Option.some.injEq, Prod.mk.injEq] at hrunD
            rcases hrunD with ⟨ry, rk⟩
            -- Extract `x.length < 2 ^ w` and `vs = [x.length]`
            have hxn : x.length < 2 ^ w ∧ vs = [x.length] := by
              simp only [evalArgs, Expr.eval] at hargs
              split_ifs at hargs with hlt
              · simp only [Option.some.injEq] at hargs
                exact ⟨hlt, hargs.symm⟩
            rcases hxn with ⟨hxlen, rfl⟩
            -- Word-size facts from `W ≤ w`
            have hpowW : (compileProg Q).length + frameSize (progRegBound Q) + 3 < 2 ^ w :=
              lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by omega) hw)
            have hw2 : 2 < 2 ^ (w + 1) := by rw [pow_succ]; omega
            have hF_lt : 2 * frameSize (progRegBound Q) < 2 ^ (w + 1) := by rw [pow_succ]; omega
            have hM_lt : (compileProg Q).length < 2 ^ (w + 1) := by rw [pow_succ]; omega
            set C : SimCtx := ⟨Q, w, d₀ + 1, ω, hw2, hF_lt, hM_lt, hD⟩
            have hinitMem_lt : ∀ a, initMem x a < 2 ^ w := fun a => getD_lt_two_pow hx a
            have hinitReg_lt : ∀ r, ([x.length].getD r 0) < 2 ^ w :=
              getD_lt_two_pow (by simpa using hxlen)
            have ⟨hmQ', hrQ', ho₀_lt⟩ := execD_lt_two_pow hbody0 hinitMem_lt hinitReg_lt
            have hyLen : y.length = o₀.value := by
              rw [← ry]
              cases o₀ <;> simp [Outcome.value]
            have hy_eq : y = (List.range o₀.value).map stQ'.mem := by
              rw [← ry]
              cases o₀ <;> simp [Outcome.value]
            have hk_eq : k = c₀ + 2 := by
              rw [← rk]; simp [argsSize]; omega
            -- Phase 1: moveInput
            obtain ⟨st1, hmvIn, hlen1, hpos1, heven1⟩ :=
              runs_moveInput (H := compileHost Q) (ω := ω) hw2 hxlen
            -- Phase 2: initFrame0
            have hentry0_le : procEntry Q.procs 0 + stmtLen body0 ≤ (compileProg Q).length :=
              procEntry_add_stmtLen_le Q hproc0
            have hentry0_lt : procEntry Q.procs 0 < 2 ^ (w + 1) := by
              have := one_le_stmtLen body0; omega
            obtain ⟨st2, c2, hinitF, hc2, hpos2, hsp2, hpc2, heven2, hlbl2, hoff2, hregs2⟩ :=
              runs_initFrame0 (H := compileHost Q) (ω := ω) (one_le_progRegBound Q) hF_lt
                hentry0_lt hlen1
            -- Phase 3: mainLoop via sim_execD
            have hcode0 := codeAt_compileProg Q hproc0
            have hinv2 : SimInv C 0 0 0
                { mem := initMem x, regs := fun i => [x.length].getD i 0, pos := 0 } st2 :=
              ⟨hinitMem_lt, hinitReg_lt, fun a => (heven2 a).trans (heven1 a),
                by simpa [SimCtx.F] using hregs2, by simpa [SimCtx.F] using hsp2,
                by simpa [SimCtx.F] using hlbl2, by simpa [SimCtx.F] using hoff2,
                ⟨0, by simp, by rw [hpos2, hpos1]; simp⟩⟩
            obtain ⟨st3, c3, hsr3, hc3, heven3, hpos3, hrest3⟩ :=
              sim_execD C hbody0 (depth := 0) (retLbl := 0) (retOff := 0)
                (start := procEntry Q.procs 0) (next := procEntry Q.procs 0 + stmtLen body0)
                (show 0 + d₀ < d₀ + 1 by omega) hcode0.left
                (by have := one_le_procEntry Q.procs 0; omega)
                hentry0_le (stmtRegBound_le_progRegBound hproc0) rfl hinv2 hpc2
            -- Finish Phase 3: either already halted (returned) or run trailing `ret 0` (normal)
            have hphase3 : ∃ st4 c4, Runs (w + 1) (compileHost Q) ω (mainLoop Q) st2 .normal st4 c4 ∧
                c4 ≤ simStepConst Q * k + 2 ∧
                st4.regs regVal = o₀.value ∧
                (∀ a, st4.mem (2 * a) = stQ'.mem a) := by
              have hCQ : C.Q = Q := rfl
              rw [hCQ] at hc3
              have hAk : simStepConst Q * k = simStepConst Q * c₀ + 2 * simStepConst Q := by
                rw [hk_eq]; ring
              cases o₀ with
              | returned v =>
                rcases hrest3 with ⟨hpc3, hval3⟩
                refine ⟨st3, c3 + 2, hsr3.to_loop hpc3, by omega, hval3, heven3⟩
              | normal =>
                rcases hrest3 with ⟨hpc3, hsp3, hregs3, hlbl3, hoff3, _⟩
                have hinv3 : SimInv C 0 0 0 stQ' st3 :=
                  ⟨hmQ', hrQ', heven3, hregs3, hsp3, hlbl3, hoff3, hpos3⟩
                have hcodeRet : C.code[procEntry Q.procs 0 + stmtLen body0 - 1]? =
                    some (.ret (.const 0)) := by
                  have hr := hcode0.right
                  simp only [compileStmt_length] at hr
                  exact hr.get
                obtain ⟨st4, cRet, hsrRet, hcRet, heven4, _, hpc4, hval4⟩ :=
                  stepRun_ret_const_zero C (depth := 0) (retLbl := 0) (retOff := 0)
                    (show 0 < d₀ + 1 by omega)
                    (by have := one_le_procEntry Q.procs 0; omega) hentry0_le hcodeRet rfl hinv3 hpc3
                refine ⟨st4, c3 + cRet + 2, (hsr3.trans hsrRet).to_loop hpc4, ?_, hval4, heven4⟩
                have hA : 4 * C.code.length + 35 ≤ simStepConst Q := by
                  rw [C.simStepConst_eq]; omega
                omega
            obtain ⟨st4, c4, hloop, hc4, hval4, heven4⟩ := hphase3
            -- Phase 4: moveOutput
            obtain ⟨st5, hmvOut, hmem5⟩ :=
              runs_moveOutput (H := compileHost Q) (ω := ω) hw2 ho₀_lt hval4 heven4
            -- Combine all 4 phases into `hostBody Q`
            have h34 : Runs (w + 1) (compileHost Q) ω (.seq (mainLoop Q) moveOutput)
                st2 (.returned o₀.value) st5 (c4 + (15 * o₀.value + 10) + 1) := by
              rw [runs_seq_iff]; exact Or.inr ⟨st4, c4, 15 * o₀.value + 10, hloop, hmvOut, rfl⟩
            have h24 : Runs (w + 1) (compileHost Q) ω
                (.seq (initFrame0 (progRegBound Q) (procEntry Q.procs 0))
                  (.seq (mainLoop Q) moveOutput))
                st1 (.returned o₀.value) st5 (c2 + (c4 + (15 * o₀.value + 10) + 1) + 1) := by
              rw [runs_seq_iff]; exact Or.inr ⟨st2, c2, _, hinitF, h34, rfl⟩
            have hbodyH : Runs (w + 1) (compileHost Q) ω (hostBody Q)
                { mem := initMem x, regs := fun i => [x.length].getD i 0, pos := 0 }
                (.returned o₀.value) st5
                ((13 * x.length + 5) + (c2 + (c4 + (15 * o₀.value + 10) + 1) + 1) + 1) := by
              simp only [hostBody]
              rw [runs_seq_iff]
              exact Or.inr ⟨st1, 13 * x.length + 5, _, hmvIn, h24, rfl⟩
            -- Wrap in top-level `.call 0 0 [.const x.length]` for `RunsTo`
            set cTotal := 1 + ((13 * x.length + 5) + (c2 + (c4 + (15 * o₀.value + 10) + 1) + 1) + 1) + 1
            have hcallH : Runs (w + 1) (compileHost Q) ω (.call 0 0 [.const x.length])
                { mem := initMem x, regs := fun _ => 0, pos := 0 }
                .normal { st5 with regs := Function.update (fun _ => 0) 0 o₀.value } cTotal := by
              rw [runs_call_iff]
              refine ⟨[x.length], hostBody Q, .returned o₀.value, st5, _, ?_, rfl, hbodyH,
                rfl, rfl, by simp [cTotal, argsSize]⟩
              simp [evalArgs, Expr.eval, show x.length < 2 ^ (w + 1) by rw [pow_succ]; omega]
            rcases hcallH with ⟨fH, hfH⟩
            refine ⟨cTotal, ⟨fH, ?_⟩, by omega⟩
            simp only [run, hfH, Function.update_self, Option.some.injEq, Prod.mk.injEq, and_true]
            rw [hy_eq]
            exact List.map_congr_left fun j hj => hmem5 j (List.mem_range.mp hj)

end WordRAM.Derec
