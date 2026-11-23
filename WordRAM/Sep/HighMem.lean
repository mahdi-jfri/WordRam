module

public import WordRAM.Sep.Tri

/-!
# Memory above `2 ^ w` plays no role

Every address that a program reads or writes is the value of an expression, which is a word when
the registers and the memory hold words. So the cells at `2 ^ w` and above are never used, and a
run stays a run when their contents change (`Runs.withHigh`).

The bridges for the heap discipline need this. `heapContract` and `DSRep.Implements` assume
that *every* cell from the heap pointer on is zero, also those at `2 ^ w` and above, while a
triple owns only cells below `2 ^ w` and must work whatever the other cells hold.
-/

@[expose] public section

namespace WordRAM

/-- The memory `m` below `2 ^ w`, and `m₂` from `2 ^ w` on. -/
def memMix (w : ℕ) (m m₂ : ℕ → ℕ) : ℕ → ℕ := fun a => if a < 2 ^ w then m a else m₂ a

/-- The state `st`, with the cells from `2 ^ w` on taken from `m₂`. -/
def State.withHigh (st : State) (w : ℕ) (m₂ : ℕ → ℕ) : State :=
  { st with mem := memMix w st.mem m₂ }

theorem memMix_of_lt {w a : ℕ} {m m₂ : ℕ → ℕ} (h : a < 2 ^ w) : memMix w m m₂ a = m a := by
  simp [memMix, h]

theorem memMix_of_ge {w a : ℕ} {m m₂ : ℕ → ℕ} (h : 2 ^ w ≤ a) : memMix w m m₂ a = m₂ a := by
  simp [memMix, Nat.not_lt.mpr h]

/-- Moving the high cells there and back. -/
theorem memMix_memMix (w : ℕ) (m m₂ m₃ : ℕ → ℕ) : memMix w (memMix w m m₂) m₃ = memMix w m m₃ := by
  funext a; by_cases h : a < 2 ^ w <;> simp [memMix, h]

theorem memMix_self (w : ℕ) (m : ℕ → ℕ) : memMix w m m = m := by
  funext a; by_cases h : a < 2 ^ w <;> simp [memMix, h]

theorem memMix_update {w x v : ℕ} (hx : x < 2 ^ w) (m m₂ : ℕ → ℕ) :
    Function.update (memMix w m m₂) x v = memMix w (Function.update m x v) m₂ := by
  funext a
  by_cases ha : a = x
  · subst ha; simp [memMix, hx]
  · simp [memMix, Function.update_of_ne ha]

/-- With zeros from `2 ^ w` on, a memory of words stays a memory of words. -/
theorem WordsOk.withHigh_zero {w : ℕ} {st : State} (hw : WordsOk w st) :
    WordsOk w (st.withHigh w fun _ => 0) := by
  refine ⟨hw.1, fun a => ?_⟩
  by_cases h : a < 2 ^ w
  · simp only [State.withHigh, memMix_of_lt h]; exact hw.2 a
  · simp only [State.withHigh, memMix_of_ge (Nat.not_lt.mp h)]; exact Nat.two_pow_pos w

theorem Expr.eval_withHigh {w : ℕ} {st : State} (hw : WordsOk w st) (m₂ : ℕ → ℕ) (e : Expr) :
    e.eval w (st.withHigh w m₂) = e.eval w st := by
  induction e with
  | const k => rfl
  | reg r => rfl
  | load a ih =>
    simp only [Expr.eval, ih]
    cases ha : a.eval w st with
    | none => rfl
    | some x =>
      simp only [Option.map_some]
      exact congrArg some (memMix_of_lt (Expr.eval_lt hw.1 hw.2 ha))
  | bin op a b iha ihb => simp only [Expr.eval, iha, ihb]

theorem evalArgs_withHigh {w : ℕ} {st : State} (hw : WordsOk w st) (m₂ : ℕ → ℕ)
    (args : List Expr) : evalArgs w (st.withHigh w m₂) args = evalArgs w st args := by
  induction args with
  | nil => rfl
  | cons e es ih => simp only [evalArgs, Expr.eval_withHigh hw, ih]

/-- **A run does not see the cells from `2 ^ w` on.** A run from a state of words is also a run
from the same state with other contents from `2 ^ w` on, with the same outcome and cost, and an
end state that differs in the same way. -/
theorem Runs.withHigh {w : ℕ} {p : Program} {ω : ℕ → Bool} (m₂ : ℕ → ℕ) :
    ∀ {k : ℕ} {s : Stmt} {st : State} {o : Outcome} {st' : State},
      Runs w p ω s st o st' k → WordsOk w st →
      Runs w p ω s (st.withHigh w m₂) o (st'.withHigh w m₂) k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro s st o st' hrun hw
  cases s with
  | nop =>
    obtain ⟨rfl, rfl, rfl⟩ := runs_nop_iff.mp hrun
    exact runs_nop_iff.mpr ⟨rfl, rfl, rfl⟩
  | assign r e =>
    obtain ⟨v, he, rfl, rfl, rfl⟩ := runs_assign_iff.mp hrun
    exact runs_assign_iff.mpr ⟨v, by rw [Expr.eval_withHigh hw, he], rfl, rfl, rfl⟩
  | store a e =>
    obtain ⟨x, v, ha, he, rfl, rfl, rfl⟩ := runs_store_iff.mp hrun
    refine runs_store_iff.mpr ⟨x, v, by rw [Expr.eval_withHigh hw, ha],
      by rw [Expr.eval_withHigh hw, he], rfl, ?_, rfl⟩
    simp only [State.withHigh, memMix_update (Expr.eval_lt hw.1 hw.2 ha)]
  | rand r =>
    obtain ⟨rfl, rfl, rfl⟩ := runs_rand_iff.mp hrun
    exact runs_rand_iff.mpr ⟨rfl, rfl, rfl⟩
  | seq s t =>
    rcases runs_seq_iff.mp hrun with ⟨v, c₁, h₁, rfl, rfl⟩ | ⟨st₁, c₁, c₂, h₁, h₂, rfl⟩
    · exact runs_seq_iff.mpr (Or.inl ⟨v, c₁, ih c₁ (by omega) h₁ hw, rfl, rfl⟩)
    · have hw₁ := (Runs.wordsOk h₁ hw).1
      exact runs_seq_iff.mpr (Or.inr ⟨_, c₁, c₂, ih c₁ (by omega) h₁ hw,
        ih c₂ (by omega) h₂ hw₁, rfl⟩)
  | cond e s t =>
    obtain ⟨v, c₁, he, h₁, rfl⟩ := runs_cond_iff.mp hrun
    exact runs_cond_iff.mpr ⟨v, c₁, by rw [Expr.eval_withHigh hw, he],
      ih c₁ (by omega) h₁ hw, rfl⟩
  | loop e body =>
    rcases runs_loop_iff.mp hrun with ⟨he, rfl, rfl, rfl⟩ | ⟨v, u, c₁, he, hv, h₁, rfl, rfl⟩ |
      ⟨v, st₁, c₁, c₂, he, hv, h₁, h₂, rfl⟩
    · exact runs_loop_iff.mpr (Or.inl ⟨by rw [Expr.eval_withHigh hw, he], rfl, rfl, rfl⟩)
    · exact runs_loop_iff.mpr (Or.inr (Or.inl ⟨v, u, c₁, by rw [Expr.eval_withHigh hw, he], hv,
        ih c₁ (by omega) h₁ hw, rfl, rfl⟩))
    · have hw₁ := (Runs.wordsOk h₁ hw).1
      exact runs_loop_iff.mpr (Or.inr (Or.inr ⟨v, _, c₁, c₂, by rw [Expr.eval_withHigh hw, he],
        hv, ih c₁ (by omega) h₁ hw, ih c₂ (by omega) h₂ hw₁, rfl⟩))
  | call r f args =>
    obtain ⟨vs, body, o₁, st₁, c₁, hargs, hproc, h₁, rfl, rfl, rfl⟩ := runs_call_iff.mp hrun
    have hvs := evalArgs_lt hw.1 hw.2 hargs
    have hstart : WordsOk w (startState vs st.mem st.pos) := by
      refine ⟨fun i => ?_, hw.2⟩
      simp only [startState]
      rcases Nat.lt_or_ge i vs.length with hi | hi
      · rw [List.getD_eq_getElem _ _ hi]; exact hvs _ (List.getElem_mem hi)
      · rw [List.getD_eq_default _ _ hi]; exact Nat.two_pow_pos w
    exact runs_call_iff.mpr ⟨vs, body, o₁, st₁.withHigh w m₂, c₁,
      by rw [evalArgs_withHigh hw, hargs], hproc, ih c₁ (by omega) h₁ hstart, rfl, rfl, rfl⟩
  | ret e =>
    obtain ⟨v, he, rfl, rfl, rfl⟩ := runs_ret_iff.mp hrun
    exact runs_ret_iff.mpr ⟨v, by rw [Expr.eval_withHigh hw, he], rfl, rfl, rfl⟩

/-- A run from the state with zeros from `2 ^ w` on gives a run from the state itself. -/
theorem Runs.of_withHigh_zero {w : ℕ} {p : Program} {ω : ℕ → Bool} {s : Stmt} {st : State}
    {o : Outcome} {st' : State} {k : ℕ} (hrun : Runs w p ω s (st.withHigh w fun _ => 0) o st' k)
    (hw : WordsOk w st) : Runs w p ω s st o (st'.withHigh w st.mem) k := by
  have := hrun.withHigh st.mem hw.withHigh_zero
  rwa [State.withHigh, State.withHigh, memMix_memMix, memMix_self] at this

end WordRAM
