module

public import WordRAM.Derec.Guard

/-!
# Examples of programs without recursion and with guarded recursion

`twoProcs` has no recursion. `halving` has guarded recursion: procedure `1` calls itself with its
counter (register `0`) shifted right by one bit while the counter is more than `1`, so it nests
about `log₂` of its first counter deep.
-/

@[expose] public section

namespace WordRAM.DerecExamples

open WordRAM

/-- Procedure `0` calls procedure `1`, which returns `0`. -/
def twoProcs : Program := ⟨[.call 0 1 [], .ret (.const 0)]⟩

example : twoProcs.IsNonRecursive := by
  intro i s hs j hj
  match i, hs with
  | 0, hs => cases hs; simp [Stmt.Calls] at hj; omega
  | 1, hs => cases hs; simp [Stmt.Calls] at hj

/-- Procedure `0` calls procedure `1` with the length of the input as the counter. Procedure `1`,
guarded by register `0`, calls itself with the counter halved while it is more than `1`. -/
def halving : Program :=
  ⟨[.seq (.call 1 1 [.reg 0]) (.ret (.const 0)),
    guarded 0 (.cond (.bin .lt (.const 1) (.reg 0))
      (.call 1 1 [.bin .shiftRight (.reg 0) (.const 1)]) .nop)]⟩

example : halving.IsGuarded := by
  refine ⟨fun f => if f = 0 then 2 else 1, fun f => if f = 1 then some 0 else none, ?_⟩
  intro f s hs
  match f, hs with
  | 0, hs =>
    cases hs
    exact ⟨fun g hg => by simp [Stmt.Calls] at hg; subst hg; simp, fun i hi => by simp at hi⟩
  | 1, hs =>
    cases hs
    refine ⟨fun g hg => ?_, fun i hi => ?_⟩
    · simp [guarded, Stmt.diverge, Stmt.Calls] at hg
      subst hg
      simp
    · simp at hi
      subst hi
      exact ⟨_, rfl, by simp [Stmt.Writes], by simp [Stmt.HalvesAt]⟩

end WordRAM.DerecExamples
