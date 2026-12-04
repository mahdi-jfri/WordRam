module

public import WordRAM.Derec.SimBase

/-!
# Instruction execution lemmas for the derecursion simulation

This file proves one exact operational lemma (`runs_emitInstr_*`) for each of the seven `Instr`
constructors emitted by `emitInstr`:
* `nop`, `assign`, `store`, `rand`, `branch`, `call`,
* `ret` at depth `0` (halting the main loop with the return value in `regVal`), and
* `ret` at depth `depth + 1` (popping the frame, writing the caller's destination register, and
  jumping to the saved return label).
-/

@[expose] public section

namespace WordRAM.Derec

open WordRAM

theorem runs_emitInstr_nop {w R next : ℕ} {H : Program} {ω : ℕ → Bool} {entry : ℕ → ℕ}
    {stH : State} (hnext : next < 2 ^ (w + 1)) :
    Runs (w + 1) H ω (emitInstr R entry (.nop next)) stH .normal
      { stH with regs := Function.update stH.regs regPC next } 2 := by
  rw [emitInstr, runs_assign_iff]
  exact ⟨next, Expr.eval_const hnext, rfl, rfl, by simp⟩

theorem runs_emitInstr_assign {w R depth r next v : ℕ} {H : Program} {ω : ℕ → Bool}
    {entry : ℕ → ℕ} {e : Expr} {stQ stH : State}
    (hw : 2 < 2 ^ (w + 1))
    (hF : 2 * frameSize R < 2 ^ (w + 1))
    (hdepth : 2 * frameSize R * (depth + 1) ≤ 2 ^ (w + 1))
    (hnext : next < 2 ^ (w + 1))
    (hr : r < R)
    (hmemQ : ∀ a, stQ.mem a < 2 ^ w) (hregQ : ∀ r', stQ.regs r' < 2 ^ w)
    (heven : ∀ a, stH.mem (2 * a) = stQ.mem a)
    (hregs : ∀ r' < R, stH.mem (2 * frameSize R * depth + 2 * r' + 5) = stQ.regs r')
    (hsp : stH.regs regSP = 2 * frameSize R * depth)
    (hb : exprRegBound e ≤ R)
    (he : e.eval w stQ = some v) :
    ∃ c, Runs (w + 1) H ω (emitInstr R entry (.assign r e next)) stH .normal
      { mem := Function.update stH.mem (2 * frameSize R * depth + 2 * r + 5) v,
        regs := Function.update stH.regs regPC next,
        pos := stH.pos } c ∧ c ≤ 4 * e.size + 7 := by
  have htr := trExpr_eval hw hF hdepth hmemQ hregQ heven hregs hsp hb he
  have hcr : 2 * r + 5 < 2 ^ (w + 1) := by simp [frameSize] at hF; omega
  have haddr : 2 * frameSize R * depth + (2 * r + 5) < 2 ^ (w + 1) := by
    have h1 : 2 * r + 5 < 2 * frameSize R := by simp [frameSize]; omega
    have h2 : 2 * frameSize R * (depth + 1) = 2 * frameSize R * depth + 2 * frameSize R := by ring
    omega
  set st1 : State :=
    { stH with mem := Function.update stH.mem (2 * frameSize R * depth + (2 * r + 5)) v }
  have h1 : Runs (w + 1) H ω
      (.store (.bin .add (.reg regSP) (.const (2 * r + 5))) (trExpr R e))
      stH .normal st1 ((trExpr R e).size + 4) := by
    rw [runs_store_iff]
    exact ⟨_, v, Expr.eval_add (Expr.eval_reg_of_eq hsp) (Expr.eval_const hcr) haddr,
      htr, rfl, rfl, by simp; omega⟩
  have h2 : Runs (w + 1) H ω (.assign regPC (.const next)) st1 .normal
      { st1 with regs := Function.update st1.regs regPC next } 2 := by
    rw [runs_assign_iff]
    exact ⟨next, Expr.eval_const hnext, rfl, rfl, by simp⟩
  refine ⟨(trExpr R e).size + 4 + 2 + 1, ?_, by have := trExpr_size_le R e; omega⟩
  simp only [emitInstr]
  rw [runs_seq_iff]
  refine Or.inr ⟨st1, _, 2, h1, ?_, rfl⟩
  have heq : 2 * frameSize R * depth + (2 * r + 5) = 2 * frameSize R * depth + 2 * r + 5 := by omega
  simpa [st1, heq] using h2

theorem runs_emitInstr_store {w R depth next x v : ℕ} {H : Program} {ω : ℕ → Bool}
    {entry : ℕ → ℕ} {a e : Expr} {stQ stH : State}
    (hw : 2 < 2 ^ (w + 1))
    (hF : 2 * frameSize R < 2 ^ (w + 1))
    (hdepth : 2 * frameSize R * (depth + 1) ≤ 2 ^ (w + 1))
    (hnext : next < 2 ^ (w + 1))
    (hmemQ : ∀ a', stQ.mem a' < 2 ^ w) (hregQ : ∀ r', stQ.regs r' < 2 ^ w)
    (heven : ∀ a', stH.mem (2 * a') = stQ.mem a')
    (hregs : ∀ r' < R, stH.mem (2 * frameSize R * depth + 2 * r' + 5) = stQ.regs r')
    (hsp : stH.regs regSP = 2 * frameSize R * depth)
    (hba : exprRegBound a ≤ R) (hbe : exprRegBound e ≤ R)
    (ha : a.eval w stQ = some x) (he : e.eval w stQ = some v) :
    ∃ c, Runs (w + 1) H ω (emitInstr R entry (.store a e next)) stH .normal
      { mem := Function.update stH.mem (2 * x) v,
        regs := Function.update stH.regs regPC next,
        pos := stH.pos } c ∧ c ≤ 4 * (a.size + e.size) + 6 := by
  have hx : x < 2 ^ w := expr_eval_lt_two_pow hmemQ hregQ ha
  have htra := trExpr_eval hw hF hdepth hmemQ hregQ heven hregs hsp hba ha
  have htre := trExpr_eval hw hF hdepth hmemQ hregQ heven hregs hsp hbe he
  have hmul : 2 * x < 2 ^ (w + 1) := by rw [pow_succ]; omega
  set st1 : State := { stH with mem := Function.update stH.mem (2 * x) v }
  have h1 : Runs (w + 1) H ω
      (.store (.bin .mul (.const 2) (trExpr R a)) (trExpr R e))
      stH .normal st1 ((trExpr R a).size + (trExpr R e).size + 3) := by
    rw [runs_store_iff]
    exact ⟨2 * x, v, Expr.eval_mul (Expr.eval_const hw) htra hmul, htre, rfl, rfl, by simp; omega⟩
  have h2 : Runs (w + 1) H ω (.assign regPC (.const next)) st1 .normal
      { st1 with regs := Function.update st1.regs regPC next } 2 := by
    rw [runs_assign_iff]
    exact ⟨next, Expr.eval_const hnext, rfl, rfl, by simp⟩
  refine ⟨(trExpr R a).size + (trExpr R e).size + 3 + 2 + 1, ?_,
    by have := trExpr_size_le R a; have := trExpr_size_le R e; omega⟩
  simp only [emitInstr]
  rw [runs_seq_iff]
  exact Or.inr ⟨st1, _, 2, h1, h2, rfl⟩

theorem runs_emitInstr_rand {w R depth r next k : ℕ} {H : Program} {ω : ℕ → Bool}
    {entry : ℕ → ℕ} {stH : State}
    (hw : 2 < 2 ^ (w + 1))
    (hF : 2 * frameSize R < 2 ^ (w + 1))
    (hdepth : 2 * frameSize R * (depth + 1) ≤ 2 ^ (w + 1))
    (hnext : next < 2 ^ (w + 1))
    (hr : r < R)
    (hsp : stH.regs regSP = 2 * frameSize R * depth)
    (hpos : stH.pos = k * (w + 1)) :
    ∃ regs', Runs (w + 1) H ω (emitInstr R entry (.rand r next)) stH .normal
      { mem := Function.update stH.mem (2 * frameSize R * depth + 2 * r + 5)
          (readWord (subBits (w + 1) w 1 ω) (k * w) w),
        regs := regs',
        pos := (k + 1) * (w + 1) } 12 ∧
      regs' regPC = next ∧ regs' regSP = 2 * frameSize R * depth := by
  have hcr : 2 * r + 5 < 2 ^ (w + 1) := by simp [frameSize] at hF; omega
  have haddr : 2 * frameSize R * depth + (2 * r + 5) < 2 ^ (w + 1) := by
    have h1 : 2 * r + 5 < 2 * frameSize R := by simp [frameSize]; omega
    have h2 : 2 * frameSize R * (depth + 1) = 2 * frameSize R * depth + 2 * frameSize R := by ring
    omega
  set rwVal := readWord ω stH.pos (w + 1)
  have hrw_lt : rwVal < 2 ^ (w + 1) := readWord_lt ω stH.pos (w + 1)
  have hdiv_eq : rwVal / 2 = readWord (subBits (w + 1) w 1 ω) (k * w) w := by
    rw [readWord_subBits]
    change readWord ω stH.pos (w + 1) / 2 = readWord ω (1 + k * (w + 1)) w
    rw [hpos, readWord_succ]
    have hpos1 : k * (w + 1) + 1 = 1 + k * (w + 1) := by omega
    rw [hpos1]
    cases ω (k * (w + 1)) <;> simp; omega
  set st1 : State :=
    { stH with regs := Function.update stH.regs regVal rwVal, pos := stH.pos + (w + 1) }
  have h1 : Runs (w + 1) H ω (.rand regVal) stH .normal st1 1 := by
    rw [runs_rand_iff]; exact ⟨rfl, rfl, rfl⟩
  have hsp1 : st1.regs regSP = 2 * frameSize R * depth := by
    simp only [st1, Function.update_of_ne (by decide : regSP ≠ regVal), hsp]
  set st2 : State :=
    { st1 with mem := Function.update st1.mem (2 * frameSize R * depth + (2 * r + 5)) (rwVal / 2) }
  have h2 : Runs (w + 1) H ω
      (.store (.bin .add (.reg regSP) (.const (2 * r + 5))) (.bin .div (.reg regVal) (.const 2)))
      st1 .normal st2 7 := by
    rw [runs_store_iff]
    refine ⟨_, rwVal / 2,
      Expr.eval_add (Expr.eval_reg_of_eq hsp1) (Expr.eval_const hcr) haddr,
      Expr.eval_div (Expr.eval_reg_of_eq (by simp [st1])) (Expr.eval_const hw) hrw_lt,
      rfl, rfl, by simp⟩
  set st3 : State := { st2 with regs := Function.update st2.regs regPC next }
  have h3 : Runs (w + 1) H ω (.assign regPC (.const next)) st2 .normal st3 2 := by
    rw [runs_assign_iff]
    exact ⟨next, Expr.eval_const hnext, rfl, rfl, by simp⟩
  have h23 : Runs (w + 1) H ω
      (.seq (.store (.bin .add (.reg regSP) (.const (2 * r + 5))) (.bin .div (.reg regVal) (.const 2)))
        (.assign regPC (.const next))) st1 .normal st3 10 := by
    rw [runs_seq_iff]
    exact Or.inr ⟨st2, 7, 2, h2, h3, rfl⟩
  have hall : Runs (w + 1) H ω (emitInstr R entry (.rand r next)) stH .normal st3 12 := by
    simp only [emitInstr]
    rw [runs_seq_iff]
    exact Or.inr ⟨st1, 1, 10, h1, h23, rfl⟩
  have hst3 : st3 =
      { mem := Function.update stH.mem (2 * frameSize R * depth + 2 * r + 5)
          (readWord (subBits (w + 1) w 1 ω) (k * w) w),
        regs := st3.regs,
        pos := (k + 1) * (w + 1) } := by
    have heq1 : 2 * frameSize R * depth + (2 * r + 5) = 2 * frameSize R * depth + 2 * r + 5 := by
      omega
    have heq2 : stH.pos + (w + 1) = (k + 1) * (w + 1) := by rw [hpos]; ring
    simp only [st3, st2, st1, heq1, hdiv_eq, heq2]
  refine ⟨st3.regs, hst3 ▸ hall, ?_, ?_⟩
  · simp [st3]
  · simp only [st3, st2, Function.update_of_ne (by decide : regSP ≠ regPC), hsp1]

theorem runs_emitInstr_branch {w R depth lTrue lFalse v : ℕ} {H : Program} {ω : ℕ → Bool}
    {entry : ℕ → ℕ} {e : Expr} {stQ stH : State}
    (hw : 2 < 2 ^ (w + 1))
    (hF : 2 * frameSize R < 2 ^ (w + 1))
    (hdepth : 2 * frameSize R * (depth + 1) ≤ 2 ^ (w + 1))
    (hlT : lTrue < 2 ^ (w + 1)) (hlF : lFalse < 2 ^ (w + 1))
    (hmemQ : ∀ a, stQ.mem a < 2 ^ w) (hregQ : ∀ r', stQ.regs r' < 2 ^ w)
    (heven : ∀ a, stH.mem (2 * a) = stQ.mem a)
    (hregs : ∀ r' < R, stH.mem (2 * frameSize R * depth + 2 * r' + 5) = stQ.regs r')
    (hsp : stH.regs regSP = 2 * frameSize R * depth)
    (hb : exprRegBound e ≤ R)
    (he : e.eval w stQ = some v) :
    ∃ c, Runs (w + 1) H ω (emitInstr R entry (.branch e lTrue lFalse)) stH .normal
      { stH with regs := Function.update stH.regs regPC (if v = 0 then lFalse else lTrue) } c ∧
      c ≤ 4 * e.size + 3 := by
  have htr := trExpr_eval hw hF hdepth hmemQ hregQ heven hregs hsp hb he
  refine ⟨(trExpr R e).size + 2 + 1, ?_, by have := trExpr_size_le R e; omega⟩
  simp only [emitInstr]
  rw [runs_cond_iff]
  refine ⟨v, 2, htr, ?_, rfl⟩
  split_ifs with hv
  · rw [runs_assign_iff]; exact ⟨lFalse, Expr.eval_const hlF, rfl, rfl, by simp⟩
  · rw [runs_assign_iff]; exact ⟨lTrue, Expr.eval_const hlT, rfl, rfl, by simp⟩

theorem runs_emitInstr_call {w R depth r f next : ℕ} {H : Program} {ω : ℕ → Bool}
    {entry : ℕ → ℕ} {args : List Expr} {vs : List ℕ} {stQ stH : State}
    (hw : 2 < 2 ^ (w + 1))
    (hF : 2 * frameSize R < 2 ^ (w + 1))
    (hdepth : 2 * frameSize R * (depth + 2) ≤ 2 ^ (w + 1))
    (hnext : next < 2 ^ (w + 1))
    (hentry : entry f < 2 ^ (w + 1))
    (hr : r < R)
    (hlen : args.length ≤ R)
    (hmemQ : ∀ a, stQ.mem a < 2 ^ w) (hregQ : ∀ r', stQ.regs r' < 2 ^ w)
    (heven : ∀ a, stH.mem (2 * a) = stQ.mem a)
    (hregs : ∀ r' < R, stH.mem (2 * frameSize R * depth + 2 * r' + 5) = stQ.regs r')
    (hsp : stH.regs regSP = 2 * frameSize R * depth)
    (hb : argsRegBound args ≤ R)
    (hargs : evalArgs w stQ args = some vs) :
    ∃ stH' c, Runs (w + 1) H ω (emitInstr R entry (.call r f args next)) stH .normal stH' c ∧
      c ≤ 4 * argsSize args + 6 * R + 26 ∧
      stH'.pos = stH.pos ∧
      stH'.regs regSP = 2 * frameSize R * (depth + 1) ∧
      stH'.regs regPC = entry f ∧
      (∀ a, stH'.mem (2 * a) = stQ.mem a) ∧
      stH'.mem (2 * frameSize R * (depth + 1) + 1) = next ∧
      stH'.mem (2 * frameSize R * (depth + 1) + 3) = 2 * r + 5 ∧
      (∀ i < R, stH'.mem (2 * frameSize R * (depth + 1) + 2 * i + 5) = vs.getD i 0) ∧
      (∀ j < frameSize R * (depth + 1), stH'.mem (2 * j + 1) = stH.mem (2 * j + 1)) := by
  have hvsLen : vs.length = args.length := evalArgs_length hargs
  set base := 2 * frameSize R * (depth + 1)
  have hbase_even : base = 2 * (frameSize R * (depth + 1)) := by simp only [base]; ring
  have hbase_eq : 2 * frameSize R * depth + 2 * frameSize R = base := by simp only [base]; ring
  have hF_ge : 4 ≤ 2 * frameSize R := by simp [frameSize]; omega
  have hdepth_split : 2 * frameSize R * (depth + 2) = base + 2 * frameSize R := by
    simp only [base]; ring
  have hbase_lt : base < 2 ^ (w + 1) := by omega
  have hbase1 : base + 1 < 2 ^ (w + 1) := by omega
  have hbase3 : base + 3 < 2 ^ (w + 1) := by omega
  have hcr : 2 * r + 5 < 2 ^ (w + 1) := by simp [frameSize] at hF; omega
  have h3lt : 3 < 2 ^ (w + 1) := by simp [frameSize] at hF; omega
  -- Step 1: regTmp := regSP + 2 * F
  set st1 : State := { stH with regs := Function.update stH.regs regTmp base }
  have hr1 : Runs (w + 1) H ω (.assign regTmp (.bin .add (.reg regSP) (.const (2 * frameSize R))))
      stH .normal st1 4 := by
    rw [runs_assign_iff]
    exact ⟨base, Expr.eval_eq_of_eq
      (Expr.eval_add (Expr.eval_reg_of_eq hsp) (Expr.eval_const hF) (by omega)) hbase_eq,
      rfl, rfl, by simp⟩
  -- Step 2: mem[regTmp + 1] := next
  set st2 : State := { st1 with mem := Function.update st1.mem (base + 1) next }
  have hr2 : Runs (w + 1) H ω (.store (.bin .add (.reg regTmp) (.const 1)) (.const next))
      st1 .normal st2 5 := by
    rw [runs_store_iff]
    exact ⟨base + 1, next,
      Expr.eval_add (Expr.eval_reg_of_eq (by simp [st1])) (Expr.eval_const (by omega)) hbase1,
      Expr.eval_const hnext, rfl, rfl, by simp⟩
  -- Step 3: mem[regTmp + 3] := 2 * r + 5
  set st3 : State := { st2 with mem := Function.update st2.mem (base + 3) (2 * r + 5) }
  have hr3 : Runs (w + 1) H ω (.store (.bin .add (.reg regTmp) (.const 3)) (.const (2 * r + 5)))
      st2 .normal st3 5 := by
    rw [runs_store_iff]
    exact ⟨base + 3, 2 * r + 5,
      Expr.eval_add (Expr.eval_reg_of_eq (by simp [st2, st1])) (Expr.eval_const h3lt) hbase3,
      Expr.eval_const hcr, rfl, rfl, by simp⟩
  -- Step 4: emitArgs R args 0
  have heven3 : ∀ a, st3.mem (2 * a) = stQ.mem a := fun a => by
    have hne3 : 2 * a ≠ base + 3 := by omega
    have hne1 : 2 * a ≠ base + 1 := by omega
    simp only [st3, st2, st1, Function.update_of_ne hne3, Function.update_of_ne hne1, heven]
  have hregs3 : ∀ r' < R, st3.mem (2 * frameSize R * depth + 2 * r' + 5) = stQ.regs r' := by
    intro r' hr'
    have hlt : 2 * frameSize R * depth + 2 * r' + 5 < base := by
      have : 2 * r' + 5 < 2 * frameSize R := by simp [frameSize]; omega
      omega
    simp only [st3, st2, st1,
      Function.update_of_ne (show 2 * frameSize R * depth + 2 * r' + 5 ≠ base + 3 by omega),
      Function.update_of_ne (show 2 * frameSize R * depth + 2 * r' + 5 ≠ base + 1 by omega),
      hregs r' hr']
  have hsp3 : st3.regs regSP = 2 * frameSize R * depth := by
    simp only [st3, st2, st1, Function.update_of_ne (by decide : regSP ≠ regTmp), hsp]
  have htmp3 : st3.regs regTmp = base := by simp [st3, st2, st1]
  obtain ⟨st4, c4, hr4, hc4, hreg4, hpos4, hset4, hpres4⟩ :=
    runs_emitArgs (i := 0) (stH := st3) hw hF hdepth hmemQ hregQ heven3 hregs3 hsp3 htmp3
      (by omega) hb hargs
  -- Step 5: emitZeroRegs args.length (R - args.length)
  obtain ⟨st5, c5, hr5, hc5, hreg5, hpos5, hset5, hpres5⟩ :=
    runs_emitZeroRegs (d := depth + 1) (i := args.length) (n := R - args.length) (stH := st4)
      hF hdepth (by rw [hreg4]; exact htmp3) (by omega)
  -- Step 6: regSP := regTmp
  set st6 : State := { st5 with regs := Function.update st5.regs regSP base }
  have hr6 : Runs (w + 1) H ω (.assign regSP (.reg regTmp)) st5 .normal st6 2 := by
    rw [runs_assign_iff]
    exact ⟨base, Expr.eval_reg_of_eq (by rw [hreg5, hreg4]; exact htmp3), rfl, rfl, by simp⟩
  -- Step 7: regPC := entry f
  set st7 : State := { st6 with regs := Function.update st6.regs regPC (entry f) }
  have hr7 : Runs (w + 1) H ω (.assign regPC (.const (entry f))) st6 .normal st7 2 := by
    rw [runs_assign_iff]
    exact ⟨entry f, Expr.eval_const hentry, rfl, rfl, by simp⟩
  -- Combine all 7 steps
  have hr67 : Runs (w + 1) H ω (.seq (.assign regSP (.reg regTmp)) (.assign regPC (.const (entry f))))
      st5 .normal st7 5 := by
    rw [runs_seq_iff]; exact Or.inr ⟨st6, 2, 2, hr6, hr7, rfl⟩
  have hr57 : Runs (w + 1) H ω
      (.seq (emitZeroRegs args.length (R - args.length))
        (.seq (.assign regSP (.reg regTmp)) (.assign regPC (.const (entry f)))))
      st4 .normal st7 (c5 + 5 + 1) := by
    rw [runs_seq_iff]; exact Or.inr ⟨st5, c5, 5, hr5, hr67, rfl⟩
  have hr47 : Runs (w + 1) H ω
      (.seq (emitArgs R args 0)
        (.seq (emitZeroRegs args.length (R - args.length))
          (.seq (.assign regSP (.reg regTmp)) (.assign regPC (.const (entry f))))))
      st3 .normal st7 (c4 + (c5 + 5 + 1) + 1) := by
    rw [runs_seq_iff]; exact Or.inr ⟨st4, c4, _, hr4, hr57, rfl⟩
  have hr37 : Runs (w + 1) H ω
      (.seq (.store (.bin .add (.reg regTmp) (.const 3)) (.const (2 * r + 5)))
        (.seq (emitArgs R args 0)
          (.seq (emitZeroRegs args.length (R - args.length))
            (.seq (.assign regSP (.reg regTmp)) (.assign regPC (.const (entry f)))))))
      st2 .normal st7 (5 + (c4 + (c5 + 5 + 1) + 1) + 1) := by
    rw [runs_seq_iff]; exact Or.inr ⟨st3, 5, _, hr3, hr47, rfl⟩
  have hr27 : Runs (w + 1) H ω
      (.seq (.store (.bin .add (.reg regTmp) (.const 1)) (.const next))
        (.seq (.store (.bin .add (.reg regTmp) (.const 3)) (.const (2 * r + 5)))
          (.seq (emitArgs R args 0)
            (.seq (emitZeroRegs args.length (R - args.length))
              (.seq (.assign regSP (.reg regTmp)) (.assign regPC (.const (entry f))))))))
      st1 .normal st7 (5 + (5 + (c4 + (c5 + 5 + 1) + 1) + 1) + 1) := by
    rw [runs_seq_iff]; exact Or.inr ⟨st2, 5, _, hr2, hr37, rfl⟩
  have hall : Runs (w + 1) H ω (emitInstr R entry (.call r f args next))
      stH .normal st7 (4 + (5 + (5 + (c4 + (c5 + 5 + 1) + 1) + 1) + 1) + 1) := by
    simp only [emitInstr]
    rw [runs_seq_iff]
    exact Or.inr ⟨st1, 4, _, hr1, hr27, rfl⟩
  refine ⟨st7, _, hall, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [st7, st6, hpos5, hpos4, st3, st2, st1]
  · simp only [st7, st6, Function.update_of_ne (by decide : regSP ≠ regPC), Function.update_self,
      base]
  · simp [st7]
  · intro a
    simp only [st7, st6]
    rw [hpres5 (2 * a) (fun j _ => by change 2 * a ≠ base + 2 * (args.length + j) + 5; omega),
      hpres4 (2 * a) (fun j _ => by change 2 * a ≠ base + 2 * (0 + j) + 5; omega)]
    exact heven3 a
  · simp only [st7, st6]
    rw [hpres5 (base + 1) (fun j _ => by change base + 1 ≠ base + 2 * (args.length + j) + 5; omega),
      hpres4 (base + 1) (fun j _ => by change base + 1 ≠ base + 2 * (0 + j) + 5; omega)]
    simp [st3, st2]
  · simp only [st7, st6]
    rw [hpres5 (base + 3) (fun j _ => by change base + 3 ≠ base + 2 * (args.length + j) + 5; omega),
      hpres4 (base + 3) (fun j _ => by change base + 3 ≠ base + 2 * (0 + j) + 5; omega)]
    simp [st3]
  · intro i hi
    simp only [st7, st6]
    by_cases hia : i < args.length
    · rw [hpres5 _ (fun j _ => by omega)]
      simpa using hset4 i hia
    · have hzero := hset5 (i - args.length) (by omega)
      have hidx : args.length + (i - args.length) = i := by omega
      rw [hidx] at hzero
      rw [hzero]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      rfl
  · intro j hj
    have hlt : 2 * j + 1 < base := by omega
    simp only [st7, st6]
    rw [hpres5 (2 * j + 1) (fun k _ => by change 2 * j + 1 ≠ base + 2 * (args.length + k) + 5; omega),
      hpres4 (2 * j + 1) (fun k _ => by change 2 * j + 1 ≠ base + 2 * (0 + k) + 5; omega)]
    simp [st3, st2, st1,
      Function.update_of_ne (show 2 * j + 1 ≠ base + 3 by omega),
      Function.update_of_ne (show 2 * j + 1 ≠ base + 1 by omega)]

theorem runs_emitInstr_ret_zero {w R v : ℕ} {H : Program} {ω : ℕ → Bool}
    {entry : ℕ → ℕ} {e : Expr} {stQ stH : State}
    (hw : 2 < 2 ^ (w + 1))
    (hF : 2 * frameSize R < 2 ^ (w + 1))
    (hmemQ : ∀ a, stQ.mem a < 2 ^ w) (hregQ : ∀ r', stQ.regs r' < 2 ^ w)
    (heven : ∀ a, stH.mem (2 * a) = stQ.mem a)
    (hregs : ∀ r' < R, stH.mem (2 * r' + 5) = stQ.regs r')
    (hsp : stH.regs regSP = 0)
    (hret0 : stH.mem 1 = 0)
    (hb : exprRegBound e ≤ R)
    (he : e.eval w stQ = some v) :
    ∃ stH' c, Runs (w + 1) H ω (emitInstr R entry (.ret e)) stH .normal stH' c ∧
      c ≤ 4 * e.size + 12 ∧
      stH'.mem = stH.mem ∧ stH'.pos = stH.pos ∧
      stH'.regs regPC = 0 ∧ stH'.regs regVal = v := by
  have htr := trExpr_eval (depth := 0) hw hF (by omega) hmemQ hregQ heven
    (by simpa using hregs) (by simpa using hsp) hb he
  set st1 : State := { stH with regs := Function.update stH.regs regVal v }
  have hr1 : Runs (w + 1) H ω (.assign regVal (trExpr R e)) stH .normal st1 ((trExpr R e).size + 1) := by
    rw [runs_assign_iff]; exact ⟨v, htr, rfl, rfl, rfl⟩
  set st2 : State := { st1 with regs := Function.update st1.regs regTmp 0 }
  have hr2 : Runs (w + 1) H ω (.assign regTmp (.load (.bin .add (.reg regSP) (.const 1))))
      st1 .normal st2 5 := by
    rw [runs_assign_iff]
    refine ⟨0, ?_, rfl, rfl, by simp⟩
    have hsp1 : st1.regs regSP = 0 := by
      simp only [st1, Function.update_of_ne (by decide : regSP ≠ regVal), hsp]
    rw [Expr.eval_load (Expr.eval_add (Expr.eval_reg_of_eq hsp1) (Expr.eval_const (by omega)) (by omega))]
    simp [st1, hret0]
  set st3 : State := { st2 with regs := Function.update st2.regs regPC 0 }
  have hr3 : Runs (w + 1) H ω
      (.cond (.reg regTmp)
        (.seq (.assign regOff (.load (.bin .add (.reg regSP) (.const 3))))
          (.seq (.assign regSP (.bin .sub (.reg regSP) (.const (2 * frameSize R))))
            (.seq (.store (.bin .add (.reg regSP) (.reg regOff)) (.reg regVal))
              (.assign regPC (.reg regTmp)))))
        (.assign regPC (.const 0))) st2 .normal st3 4 := by
    rw [runs_cond_iff]
    refine ⟨0, 2, Expr.eval_reg_of_eq (by simp [st2]), ?_, by simp⟩
    simp only [↓reduceIte]
    rw [runs_assign_iff]
    exact ⟨0, Expr.eval_const (Nat.two_pow_pos _), rfl, rfl, by simp⟩
  have hr23 : Runs (w + 1) H ω
      (.seq (.assign regTmp (.load (.bin .add (.reg regSP) (.const 1))))
        (.cond (.reg regTmp)
          (.seq (.assign regOff (.load (.bin .add (.reg regSP) (.const 3))))
            (.seq (.assign regSP (.bin .sub (.reg regSP) (.const (2 * frameSize R))))
              (.seq (.store (.bin .add (.reg regSP) (.reg regOff)) (.reg regVal))
                (.assign regPC (.reg regTmp)))))
          (.assign regPC (.const 0)))) st1 .normal st3 10 := by
    rw [runs_seq_iff]; exact Or.inr ⟨st2, 5, 4, hr2, hr3, rfl⟩
  have hall : Runs (w + 1) H ω (emitInstr R entry (.ret e)) stH .normal st3
      ((trExpr R e).size + 1 + 10 + 1) := by
    simp only [emitInstr]
    rw [runs_seq_iff]
    exact Or.inr ⟨st1, _, 10, hr1, hr23, rfl⟩
  refine ⟨st3, _, hall, by have := trExpr_size_le R e; omega, rfl, rfl, ?_, ?_⟩
  · simp [st3]
  · simp only [st3, st2, st1, Function.update_of_ne (by decide : regVal ≠ regPC),
      Function.update_of_ne (by decide : regVal ≠ regTmp), Function.update_self]

theorem runs_emitInstr_ret_succ {w R depth retLbl retReg v : ℕ} {H : Program} {ω : ℕ → Bool}
    {entry : ℕ → ℕ} {e : Expr} {stQ stH : State}
    (hw : 2 < 2 ^ (w + 1))
    (hF : 2 * frameSize R < 2 ^ (w + 1))
    (hdepth : 2 * frameSize R * (depth + 2) ≤ 2 ^ (w + 1))
    (hretLbl : retLbl ≠ 0)
    (hretReg : retReg < R)
    (hmemQ : ∀ a, stQ.mem a < 2 ^ w) (hregQ : ∀ r', stQ.regs r' < 2 ^ w)
    (heven : ∀ a, stH.mem (2 * a) = stQ.mem a)
    (hregs : ∀ r' < R, stH.mem (2 * frameSize R * (depth + 1) + 2 * r' + 5) = stQ.regs r')
    (hsp : stH.regs regSP = 2 * frameSize R * (depth + 1))
    (hlbl : stH.mem (2 * frameSize R * (depth + 1) + 1) = retLbl)
    (hoff : stH.mem (2 * frameSize R * (depth + 1) + 3) = 2 * retReg + 5)
    (hb : exprRegBound e ≤ R)
    (he : e.eval w stQ = some v) :
    ∃ stH' c, Runs (w + 1) H ω (emitInstr R entry (.ret e)) stH .normal stH' c ∧
      c ≤ 4 * e.size + 29 ∧
      stH'.pos = stH.pos ∧
      stH'.regs regPC = retLbl ∧
      stH'.regs regSP = 2 * frameSize R * depth ∧
      stH'.mem = Function.update stH.mem (2 * frameSize R * depth + (2 * retReg + 5)) v := by
  have htr := trExpr_eval (depth := depth + 1) hw hF hdepth hmemQ hregQ heven hregs hsp hb he
  set base := 2 * frameSize R * (depth + 1)
  have hF_ge : 4 ≤ 2 * frameSize R := by simp [frameSize]; omega
  have hdepth_split : 2 * frameSize R * (depth + 2) = base + 2 * frameSize R := by
    simp only [base]; ring
  have hbase_lt : base < 2 ^ (w + 1) := by omega
  have hbase1 : base + 1 < 2 ^ (w + 1) := by omega
  have hbase3 : base + 3 < 2 ^ (w + 1) := by omega
  have h3lt : 3 < 2 ^ (w + 1) := by simp [frameSize] at hF; omega
  have hsub : base - 2 * frameSize R = 2 * frameSize R * depth := by
    have : base = 2 * frameSize R * depth + 2 * frameSize R := by simp only [base]; ring
    omega
  have hdst : 2 * frameSize R * depth + (2 * retReg + 5) < 2 ^ (w + 1) := by
    have h1 : 2 * retReg + 5 < 2 * frameSize R := by simp [frameSize]; omega
    have h2 : base = 2 * frameSize R * depth + 2 * frameSize R := by simp only [base]; ring
    omega
  set st1 : State := { stH with regs := Function.update stH.regs regVal v }
  have hr1 : Runs (w + 1) H ω (.assign regVal (trExpr R e)) stH .normal st1 ((trExpr R e).size + 1) := by
    rw [runs_assign_iff]; exact ⟨v, htr, rfl, rfl, rfl⟩
  have hsp1 : st1.regs regSP = base := by
    simp only [st1, Function.update_of_ne (by decide : regSP ≠ regVal), hsp]
  set st2 : State := { st1 with regs := Function.update st1.regs regTmp retLbl }
  have hr2 : Runs (w + 1) H ω (.assign regTmp (.load (.bin .add (.reg regSP) (.const 1))))
      st1 .normal st2 5 := by
    rw [runs_assign_iff]
    refine ⟨retLbl, ?_, rfl, rfl, by simp⟩
    rw [Expr.eval_load (Expr.eval_add (Expr.eval_reg_of_eq hsp1) (Expr.eval_const (by omega)) hbase1)]
    simp [st1, base, hlbl]
  have hsp2 : st2.regs regSP = base := by
    simp only [st2, Function.update_of_ne (by decide : regSP ≠ regTmp), hsp1]
  set st3 : State := { st2 with regs := Function.update st2.regs regOff (2 * retReg + 5) }
  have hr3 : Runs (w + 1) H ω (.assign regOff (.load (.bin .add (.reg regSP) (.const 3))))
      st2 .normal st3 5 := by
    rw [runs_assign_iff]
    refine ⟨2 * retReg + 5, ?_, rfl, rfl, by simp⟩
    rw [Expr.eval_load (Expr.eval_add (Expr.eval_reg_of_eq hsp2) (Expr.eval_const h3lt) hbase3)]
    simp [st2, st1, base, hoff]
  have hsp3 : st3.regs regSP = base := by
    simp only [st3, Function.update_of_ne (by decide : regSP ≠ regOff), hsp2]
  set st4 : State := { st3 with regs := Function.update st3.regs regSP (2 * frameSize R * depth) }
  have hr4 : Runs (w + 1) H ω (.assign regSP (.bin .sub (.reg regSP) (.const (2 * frameSize R))))
      st3 .normal st4 4 := by
    rw [runs_assign_iff]
    exact ⟨2 * frameSize R * depth,
      Expr.eval_eq_of_eq (Expr.eval_sub (Expr.eval_reg_of_eq hsp3) (Expr.eval_const hF) hbase_lt) hsub,
      rfl, rfl, by simp⟩
  set st5 : State :=
    { st4 with mem := Function.update st4.mem (2 * frameSize R * depth + (2 * retReg + 5)) v }
  have hr5 : Runs (w + 1) H ω (.store (.bin .add (.reg regSP) (.reg regOff)) (.reg regVal))
      st4 .normal st5 5 := by
    rw [runs_store_iff]
    have hoff4 : st4.regs regOff = 2 * retReg + 5 := by
      simp only [st4, st3, Function.update_of_ne (by decide : regOff ≠ regSP), Function.update_self]
    have hval4 : st4.regs regVal = v := by
      simp only [st4, st3, st2, st1,
        Function.update_of_ne (by decide : regVal ≠ regSP),
        Function.update_of_ne (by decide : regVal ≠ regOff),
        Function.update_of_ne (by decide : regVal ≠ regTmp), Function.update_self]
    refine ⟨2 * frameSize R * depth + (2 * retReg + 5), v,
      Expr.eval_add (Expr.eval_reg_of_eq (by simp [st4])) (Expr.eval_reg_of_eq hoff4) hdst,
      Expr.eval_reg_of_eq hval4, rfl, rfl, by simp⟩
  set st6 : State := { st5 with regs := Function.update st5.regs regPC retLbl }
  have hr6 : Runs (w + 1) H ω (.assign regPC (.reg regTmp)) st5 .normal st6 2 := by
    rw [runs_assign_iff]
    have htmp5 : st5.regs regTmp = retLbl := by
      simp only [st5, st4, st3, st2,
        Function.update_of_ne (by decide : regTmp ≠ regSP),
        Function.update_of_ne (by decide : regTmp ≠ regOff), Function.update_self]
    exact ⟨retLbl, Expr.eval_reg_of_eq htmp5, rfl, rfl, by simp⟩
  have hr56 : Runs (w + 1) H ω
      (.seq (.store (.bin .add (.reg regSP) (.reg regOff)) (.reg regVal))
        (.assign regPC (.reg regTmp))) st4 .normal st6 8 := by
    rw [runs_seq_iff]; exact Or.inr ⟨st5, 5, 2, hr5, hr6, rfl⟩
  have hr46 : Runs (w + 1) H ω
      (.seq (.assign regSP (.bin .sub (.reg regSP) (.const (2 * frameSize R))))
        (.seq (.store (.bin .add (.reg regSP) (.reg regOff)) (.reg regVal))
          (.assign regPC (.reg regTmp)))) st3 .normal st6 13 := by
    rw [runs_seq_iff]; exact Or.inr ⟨st4, 4, 8, hr4, hr56, rfl⟩
  have hr36 : Runs (w + 1) H ω
      (.seq (.assign regOff (.load (.bin .add (.reg regSP) (.const 3))))
        (.seq (.assign regSP (.bin .sub (.reg regSP) (.const (2 * frameSize R))))
          (.seq (.store (.bin .add (.reg regSP) (.reg regOff)) (.reg regVal))
            (.assign regPC (.reg regTmp))))) st2 .normal st6 19 := by
    rw [runs_seq_iff]; exact Or.inr ⟨st3, 5, 13, hr3, hr46, rfl⟩
  have hrCond : Runs (w + 1) H ω
      (.cond (.reg regTmp)
        (.seq (.assign regOff (.load (.bin .add (.reg regSP) (.const 3))))
          (.seq (.assign regSP (.bin .sub (.reg regSP) (.const (2 * frameSize R))))
            (.seq (.store (.bin .add (.reg regSP) (.reg regOff)) (.reg regVal))
              (.assign regPC (.reg regTmp)))))
        (.assign regPC (.const 0))) st2 .normal st6 21 := by
    rw [runs_cond_iff]
    refine ⟨retLbl, 19, Expr.eval_reg_of_eq (by simp [st2]), ?_, by simp⟩
    simp [hretLbl, hr36]
  have hr26 : Runs (w + 1) H ω
      (.seq (.assign regTmp (.load (.bin .add (.reg regSP) (.const 1))))
        (.cond (.reg regTmp)
          (.seq (.assign regOff (.load (.bin .add (.reg regSP) (.const 3))))
            (.seq (.assign regSP (.bin .sub (.reg regSP) (.const (2 * frameSize R))))
              (.seq (.store (.bin .add (.reg regSP) (.reg regOff)) (.reg regVal))
                (.assign regPC (.reg regTmp)))))
          (.assign regPC (.const 0)))) st1 .normal st6 27 := by
    rw [runs_seq_iff]; exact Or.inr ⟨st2, 5, 21, hr2, hrCond, rfl⟩
  have hall : Runs (w + 1) H ω (emitInstr R entry (.ret e)) stH .normal st6
      ((trExpr R e).size + 1 + 27 + 1) := by
    simp only [emitInstr]
    rw [runs_seq_iff]
    exact Or.inr ⟨st1, _, 27, hr1, hr26, rfl⟩
  refine ⟨st6, _, hall, by have := trExpr_size_le R e; omega, rfl, ?_, ?_, rfl⟩
  · simp [st6]
  · simp only [st6, st5, st4, Function.update_of_ne (by decide : regSP ≠ regPC), Function.update_self]

end WordRAM.Derec
