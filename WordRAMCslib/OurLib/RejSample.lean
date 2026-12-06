module

public import WordRAM.Exec
public import WordRAM.Wide.Pos
public import WordRAMCslib.Defs
import WordRAMCslib.Prob.Rejection

/-!
# Rejection sampling for uniform numbers in `[0, k]`

`rejSample (k, mask)` samples uniformly from `[0, k]` at word size `w` (`mask = 2 ^ w - 1`) via
rejection sampling (`rejLimit`, `rejIndex`). `rejSample_call_some` and `rejSample_call_none`
characterize calls when `rejIndex` accepts or diverges.
-/

public section

open WordRAM

namespace WordRAMCslib.OurLib

private def rejLoop : Stmt :=
  .loop (.bin .lt (.reg 4) (.reg 2)) (.rand 2)

/-- Rejection sampler for a uniform number in `[0, k]`, given `k < 2 ^ w` and `mask = 2 ^ w - 1`. -/
def rejSample : Stmt :=
  .cond (.bin .eq (.reg 0) (.reg 1)) (.seq (.rand 2) (.ret (.reg 2)))
    (.seq (.assign 3 (.bin .add (.reg 0) (.const 1)))
      (.seq (.assign 4 (.bin .add
          (.bin .mul (.bin .div (.bin .sub (.reg 1) (.reg 0)) (.reg 3)) (.reg 3)) (.reg 0)))
        (.seq (.rand 2) (.seq rejLoop (.ret (.bin .mod (.reg 2) (.reg 3)))))))

/-- `rejSample` makes no procedure calls. -/
theorem rejSample_calls (j : ℕ) : ¬ rejSample.Calls j := by
  simp [rejSample, rejLoop, Stmt.Calls]

private def rejState (mem : ℕ → ℕ) (w k : ℕ) (ω : ℕ → Bool) (pos : ℕ) : State :=
  { mem
    pos := pos + w
    regs := Function.update
      (Function.update
        (Function.update (fun i => ([k, 2 ^ w - 1] : List ℕ).getD i 0) 3 (k + 1))
        4 (rejLimit w k))
      2 (readWord ω pos w) }

variable {w : ℕ} {p : Program} {ω : ℕ → Bool} {mem : ℕ → ℕ} {k : ℕ}

private theorem exec_rejLoop_skip (hw : 1 ≤ w) : ∀ n pos,
    (∀ i < n, rejLimit w k < readWord ω (pos + i * w) w) →
    exec w p ω (n + 1) rejLoop (rejState mem w k ω pos) =
      (exec w p ω 1 rejLoop (rejState mem w k ω (pos + n * w))).map
        fun (o, s, c) => (o, s, c + 5 * n)
  | 0, _, _ => by simp
  | n + 1, pos, h => by
    conv_lhs => rw [rejLoop, exec]
    have hlt0 : rejLimit w k < readWord ω pos w := by simpa using h 0 (by omega)
    have hcond : (Expr.bin .lt (.reg 4) (.reg 2)).eval w (rejState mem w k ω pos) = some 1 := by
      simp [Expr.eval, BinOp.eval, rejState, hlt0, Nat.one_lt_two_pow (by omega : w ≠ 0)]
    have hrand : exec w p ω (n + 1) (.rand 2) (rejState mem w k ω pos) =
        some (.normal, rejState mem w k ω (pos + w), 1) := by
      simp [exec, rejState]
    have hstep : ∀ i < n, rejLimit w k < readWord ω (pos + w + i * w) w := fun i hi => by
      simpa [show pos + (i + 1) * w = pos + w + i * w by ring] using h (i + 1) (by omega)
    simp only [hcond, hrand, Nat.one_ne_zero, ↓reduceIte]
    rw [show (.loop (.bin .lt (.reg 4) (.reg 2)) (.rand 2)) = rejLoop from rfl,
      exec_rejLoop_skip hw n (pos + w) hstep, show pos + w + n * w = pos + (n + 1) * w by ring]
    cases exec w p ω 1 rejLoop (rejState mem w k ω (pos + (n + 1) * w)) <;> simp [Expr.size]
    omega

private theorem exec_rejSample_ne {pos : ℕ} (hw : 1 ≤ w) (hk : k < 2 ^ w) (hne : k ≠ 2 ^ w - 1)
    (n : ℕ) (h : ∀ i < n, rejLimit w k < readWord ω (pos + i * w) w) :
    exec w p ω (n + 6) rejSample (startState [k, 2 ^ w - 1] mem pos) =
      if readWord ω (pos + n * w) w ≤ rejLimit w k then
        some (.returned (readWord ω (pos + n * w) w % (k + 1)),
          rejState mem w k ω (pos + n * w), 5 * n + 31)
      else none := by
  rw [show n + 6 = (n + 1) + 5 from rfl]
  generalize hf : n + 1 = f
  have hsub : 2 ^ w - 1 - k < 2 ^ w := by omega
  simp only [rejSample, exec, Expr.eval, BinOp.eval, startState, hne, Nat.two_pow_pos w,
    Nat.one_lt_two_pow (by omega : w ≠ 0), show k + 1 < 2 ^ w by omega, hsub,
    lt_of_le_of_lt (Nat.div_le_self (2 ^ w - 1 - k) (k + 1)) hsub,
    lt_of_le_of_lt (Nat.div_mul_le_self (2 ^ w - 1 - k) (k + 1)) hsub,
    show (2 ^ w - 1 - k) / (k + 1) * (k + 1) + k < 2 ^ w from rejLimit_lt hk,
    ↓reduceIte, List.getD_cons_zero, List.getD_cons_succ, Function.update_self,
    Function.update_of_ne (by decide : (0 : ℕ) ≠ 3),
    Function.update_of_ne (by decide : (1 : ℕ) ≠ 3)]
  subst hf
  rw [show (2 ^ w - 1 - k) / (k + 1) * (k + 1) + k = rejLimit w k from rfl,
    show { mem := mem, regs := _, pos := pos + w } = rejState mem w k ω pos from rfl,
    exec_rejLoop_skip hw n pos h]
  by_cases hle : readWord ω (pos + n * w) w ≤ rejLimit w k
  · simp [rejLoop, exec, Expr.eval, Expr.size, BinOp.eval, rejState, hle, Nat.not_lt.mpr hle,
      Nat.two_pow_pos w, lt_trans (Nat.mod_lt _ (Nat.succ_pos k)) (by omega : k + 1 < 2 ^ w)]
    omega
  · simp [rejLoop, exec, Expr.eval, BinOp.eval, rejState, hle, Nat.lt_of_not_le hle,
      Nat.one_lt_two_pow (by omega : w ≠ 0)]

/-- Calling `rejSample` when `rejIndex w k ω st.pos = some j`. -/
theorem rejSample_call_some {r f : ℕ} {args : List Expr} {st : State} {j : ℕ}
    (hp : p.procs[f]? = some rejSample) (hw : 1 ≤ w) (hk : k < 2 ^ w)
    (hargs : evalArgs w st args = some [k, 2 ^ w - 1]) (hj : rejIndex w k ω st.pos = some j) :
    ∃ st' cost, Runs w p ω (.call r f args) st .normal st' cost ∧
      st'.mem = st.mem ∧ st'.pos = st.pos + (j + 1) * w ∧
      st'.regs = Function.update st.regs r (readWord ω (st.pos + j * w) w % (k + 1)) ∧
      cost ≤ argsSize args + 31 * (j + 1) + 1 := by
  suffices ∃ s₁ c₁, Runs w p ω rejSample (startState [k, 2 ^ w - 1] st.mem st.pos)
      (.returned (readWord ω (st.pos + j * w) w % (k + 1))) s₁ c₁ ∧
      s₁.mem = st.mem ∧ s₁.pos = st.pos + (j + 1) * w ∧ c₁ ≤ 5 * j + 31 by
    obtain ⟨s₁, c₁, hr, hm, hp', hc⟩ := this
    exact ⟨{ s₁ with regs := Function.update st.regs r _ }, argsSize args + c₁ + 1,
      runs_call_iff.mpr ⟨_, _, _, s₁, c₁, hargs, hp, hr, rfl, rfl, rfl⟩, hm, hp', rfl, by omega⟩
  by_cases hmask : k = 2 ^ w - 1
  · subst hmask
    obtain rfl : j = 0 :=
      Option.some.inj (hj.symm.trans (rejIndex_two_pow_sub_one le_rfl ω st.pos))
    simp only [Nat.zero_mul, Nat.add_zero, show 2 ^ w - 1 + 1 = 2 ^ w by omega,
      Nat.mod_eq_of_lt (readWord_lt ω st.pos w)]
    let s₀ := startState [2 ^ w - 1, 2 ^ w - 1] st.mem st.pos
    exact ⟨{ s₀ with regs := Function.update s₀.regs 2 (readWord ω st.pos w), pos := st.pos + w },
      8, ⟨3, by simp [rejSample, exec, Expr.eval, Expr.size, BinOp.eval, s₀, startState,
        Nat.one_lt_two_pow (by omega : w ≠ 0)]⟩, rfl, by simp, by omega⟩
  · obtain ⟨hle, hmin⟩ := rejIndex_eq_some_iff.mp hj
    exact ⟨rejState st.mem w k ω (st.pos + j * w), 5 * j + 31,
      ⟨j + 6, by simp [exec_rejSample_ne hw hk hmask j hmin, hle]⟩,
      rfl, by simp [rejState]; ring, le_rfl⟩

/-- Calling `rejSample` when `rejIndex w k ω st.pos = none` does not halt. -/
theorem rejSample_call_none {r f : ℕ} {args : List Expr} {st : State}
    (hp : p.procs[f]? = some rejSample) (hw : 1 ≤ w) (hk : k < 2 ^ w)
    (hargs : evalArgs w st args = some [k, 2 ^ w - 1]) (hnone : rejIndex w k ω st.pos = none) :
    ∀ o st' cost, ¬ Runs w p ω (.call r f args) st o st' cost := by
  intro _ _ _ hrun
  obtain ⟨_, _, _, _, _, hargs', hp', ⟨fuel, hf⟩, -, -, -⟩ := runs_call_iff.mp hrun
  cases hargs.symm.trans hargs'
  cases hp.symm.trans hp'
  have hne : k ≠ 2 ^ w - 1 := fun h => by
    subst h
    exact nomatch (rejIndex_two_pow_sub_one le_rfl ω st.pos).symm.trans hnone
  have hf' := exec_fuel_mono hf (Nat.le_add_right fuel 6)
  simp [exec_rejSample_ne hw hk hne fuel fun i _ => rejIndex_eq_none_iff.mp hnone i,
    Nat.not_le.mpr (rejIndex_eq_none_iff.mp hnone fuel)] at hf'

end WordRAMCslib.OurLib
