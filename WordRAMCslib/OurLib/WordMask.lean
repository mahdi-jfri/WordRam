module

public import WordRAM.Exec
public import WordRAM.Space

/-!
# The all-ones word

`wordMask (k)` computes `2 ^ k - 1` for `1 ≤ k ≤ w` as `h + (h - 1)` with `h = 2 ^ (k - 1)`
without overflowing `2 ^ w`, in at most `13` steps (`wordMask_runs`).
-/

public section

open WordRAM

namespace WordRAMCslib.OurLib

/-- Compute `2 ^ k - 1` without overflow for `1 ≤ k ≤ w`, leaving memory unchanged. -/
def wordMask : Stmt :=
  .seq (.assign 1 (.bin .shiftLeft (.const 1) (.bin .sub (.reg 0) (.const 1))))
    (.ret (.bin .add (.reg 1) (.bin .sub (.reg 1) (.const 1))))

/-- `wordMask` makes no procedure calls. -/
theorem wordMask_calls (j : ℕ) : ¬ wordMask.Calls j := by
  simp [wordMask, Stmt.Calls]

/-- `wordMask` returns `2 ^ k - 1`, preserves memory and bit position, and costs at most `13`. -/
theorem wordMask_runs {w : ℕ} {p : Program} {f : ℕ} (_hp : p.procs[f]? = some wordMask)
    {k pos : ℕ} {mem : ℕ → ℕ} (ω : ℕ → Bool) (hk1 : 1 ≤ k) (hkw : k ≤ w)
    (_hmem : ∀ addr, mem addr < 2 ^ w) :
    ∃ o st' cost, Runs w p ω wordMask (startState [k] mem pos) o st' cost ∧
      o.value = 2 ^ k - 1 ∧ st'.mem = mem ∧ st'.pos = pos ∧ cost ≤ 13 := by
  have h2k : 2 ^ (k - 1) + 2 ^ (k - 1) = 2 ^ k := by
    rw [← two_mul, ← pow_succ', Nat.sub_add_cancel hk1]
  have h2kw : 2 ^ k ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hkw
  have hpos : 1 ≤ 2 ^ (k - 1) := Nat.two_pow_pos _
  let s₀ := startState [k] mem pos
  refine ⟨.returned (2 ^ k - 1),
    { s₀ with regs := Function.update s₀.regs 1 (2 ^ (k - 1)) },
    13, ⟨2, ?_⟩, rfl, rfl, rfl, le_rfl⟩
  simp [wordMask, exec, Expr.eval, Expr.size, BinOp.eval, s₀, startState,
    Nat.one_lt_two_pow (by omega : w ≠ 0),
    lt_of_le_of_lt (le_trans (Nat.sub_le k 1) hkw) Nat.lt_two_pow_self, Nat.shiftLeft_eq,
    show 2 ^ (k - 1) < 2 ^ w by omega, show 2 ^ (k - 1) - 1 < 2 ^ w by omega,
    show 2 ^ (k - 1) + (2 ^ (k - 1) - 1) = 2 ^ k - 1 by omega, show 2 ^ k - 1 < 2 ^ w by omega]

end WordRAMCslib.OurLib
