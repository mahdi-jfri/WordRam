module

public import WordRAM.Sep.Rules

/-!
# Specifications of procedures

A procedure is specified by a `Spec α`: a pre on the arguments and a post on the arguments and
the returned value. Both may name a value `x : α` that is not in memory, such as the
mathematical object that a data structure in memory represents. The cost of a procedure is the
credits in its pre. An amortized bound is a potential `$ (φ s)` inside the assertion that
represents a data structure.

* `Meets w p f S`: the body of procedure `f` satisfies the triple of `S` for every named value
  and every list of arguments. The body starts with the arguments in its registers.
* `Tri.call`: the call rule. It frames everything the callee's pre does not name.
* `meets_of_rec`: the rule for recursive procedures, by a measure on the named value and the
  arguments. `meets_of_below` is the same rule with a `Meets` goal, which `sep_enter` takes.
-/

@[expose] public section

open WordRAM.Sep

namespace WordRAM

universe u

/-- A specification of a procedure. `α` holds the values it may name.
* `pre x args`: what the caller owns and gives to the procedure, including the credits that pay
  for its steps.
* `post x args v`: what the caller owns again when the procedure returns `v`. -/
structure Spec (α : Type u) where
  pre : α → List ℕ → Assn
  post : α → List ℕ → ℕ → Assn

/-- The registers at the start of a procedure called with arguments `args`. -/
def argRegs (args : List ℕ) : Regs := fun i => args.getD i 0

/-- Procedure `f` of `p` meets `S` at word size `w`: for every named value `x` and arguments
`args`, its body, started with the arguments in its registers and owning `S.pre x args`, ends
owning `S.post x args v`, where `v` is the value it returns. -/
def Meets {α : Type u} (w : ℕ) (p : Program) (f : ℕ) (S : Spec α) : Prop :=
  ∃ body, p.procs[f]? = some body ∧ ∀ x args,
    Tri w p (fun ρ => ⌜ρ = argRegs args⌝ * S.pre x args) body (fun o _ => S.post x args o.value)

/-- A called procedure starts in a state of words: its arguments are words, and the other
registers hold `0`. -/
theorem wordsOk_startState {w : ℕ} {vs : List ℕ} {mem : ℕ → ℕ} {pos : ℕ}
    (hvs : ∀ v ∈ vs, v < 2 ^ w) (hmem : ∀ a, mem a < 2 ^ w) :
    WordsOk w (startState vs mem pos) := by
  refine ⟨fun i => ?_, hmem⟩
  simp only [startState]
  rcases Nat.lt_or_ge i vs.length with hi | hi
  · rw [List.getD_eq_getElem _ _ hi]; exact hvs _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ hi]; exact Nat.two_pow_pos w

namespace Meets

variable {α : Type u} {w : ℕ} {p : Program} {f : ℕ}

/-- Consequence for specifications: a stronger pre (up to garbage) and a weaker post (up to
garbage). -/
theorem conseq {S S' : Spec α} (hS : Meets w p f S)
    (hpre : ∀ x args, S'.pre x args ≤ S.pre x args * Assn.gc)
    (hpost : ∀ x args v, S.post x args v ≤ S'.post x args v * Assn.gc) : Meets w p f S' := by
  obtain ⟨body, hproc, ht⟩ := hS
  refine ⟨body, hproc, fun x args => (ht x args).conseq (fun ρ => ?_) fun o _ => hpost x args _⟩
  rw [mul_assoc]; exact Assn.mul_le_mul_of_le le_rfl (hpre x args)

/-- The body triple of a procedure that meets a specification. -/
theorem tri {S : Spec α} (hS : Meets w p f S) {body : Stmt} (hproc : p.procs[f]? = some body)
    (x : α) (args : List ℕ) :
    Tri w p (fun ρ => ⌜ρ = argRegs args⌝ * S.pre x args) body
      (fun o _ => S.post x args o.value) := by
  obtain ⟨body', hproc', ht⟩ := hS
  rw [hproc] at hproc'; cases hproc'; exact ht x args

end Meets

/-- **The call rule.** The arguments have the values `vs`, and the caller owns the callee's pre
`S.pre x vs` and a frame `F`. The call pays `argsSize args + 1` from the credits `c`; the
callee's steps are paid by the credits in its pre. At the end the caller owns the callee's post
and `F`, and register `r` holds the returned value. -/
theorem Tri.call {α : Type u} {w : ℕ} {p : Program} {f r : ℕ} {args : List Expr} {S : Spec α}
    (hf : Meets w p f S) {x : α} {vs : List ℕ} {ρ : Regs} {c : ℤ} {F : Assn}
    (hargs : EvalsArgs w ρ (S.pre x vs * F) args vs) :
    Tri w p (fun ρ' => ⌜ρ' = ρ⌝ * $ c * (S.pre x vs * F)) (.call r f args)
      (fun o ρ' => ⨆ v, ⌜o = .normal ∧ ρ' = Function.update ρ r v⌝ *
        $ (c - (argsSize args + 1)) * (S.post x vs v * F)) := by
  intro st ω h hf' c₀ hpre hd hin hok hw
  obtain ⟨rfl, hH⟩ := Assn.pure_credits_apply.mp hpre
  have hvs := hargs.eval rfl hH hin.of_union_left
  obtain ⟨body, hproc, ht⟩ := hf
  obtain ⟨hp, hF, cp, cF, hdpF, rfl, hc, hP, hFF⟩ := hH
  have hd' := Heap.disjoint_union_left.mp hd
  rw [Heap.union_assoc] at hin
  have hok' := Heap.addrOk_union.mp hok
  obtain ⟨o₁, st₁, k₁, h₁, c₁, hrun₁, hq₁, hd₁, hin₁, hok₁, hk₁⟩ :=
    ht x vs (startState vs st.mem st.pos) ω hp (hF.union hf') cp
      (Assn.pure_mul_apply.mpr ⟨rfl, hP⟩) (Heap.disjoint_union_right.mpr ⟨hdpF, hd'.1⟩) hin
      hok'.1 (wordsOk_startState (evalArgs_lt hw.1 hw.2 hvs) hw.2)
  have hd₁' := Heap.disjoint_union_right.mp hd₁
  refine ⟨.normal, { st₁ with regs := Function.update st.regs r o₁.value },
    argsSize args + k₁ + 1, h₁.union hF, c₁ + cF + (c - (argsSize args + 1)),
    runs_call_iff.mpr ⟨vs, body, o₁, st₁, k₁, hvs, hproc, hrun₁, rfl, rfl, rfl⟩, ?_,
    Heap.disjoint_union_left.mpr ⟨hd₁'.2, hd'.2⟩, by rwa [Heap.union_assoc],
    Heap.addrOk_union.mpr ⟨hok₁, hok'.2⟩, by push_cast; omega⟩
  rw [Assn.iSup_mul, Assn.iSup_apply]
  refine ⟨o₁.value, Assn.pure_credits_mul_gc_apply ⟨rfl, rfl⟩ ?_⟩
  rw [mul_right_comm]
  exact Assn.mul_intro hd₁'.1 hq₁ hFF

/-- The specification `S` for the calls whose measure `μ x args` is below `n`. -/
def Spec.below {α : Type u} (S : Spec α) (μ : α → List ℕ → ℕ) (n : ℕ) : Spec α where
  pre x args := ⌜μ x args < n⌝ * S.pre x args
  post := S.post

/-- **Recursive procedures.** Prove the body on a call of measure `n`, assuming that the procedure
meets its specification on every call of smaller measure. -/
theorem meets_of_rec {α : Type u} {w : ℕ} {p : Program} {f : ℕ} {S : Spec α} {body : Stmt}
    (μ : α → List ℕ → ℕ) (hproc : p.procs[f]? = some body)
    (hbody : ∀ n, Meets w p f (S.below μ n) → ∀ x args, μ x args = n →
      Tri w p (fun ρ => ⌜ρ = argRegs args⌝ * S.pre x args) body
        (fun o _ => S.post x args o.value)) :
    Meets w p f S := by
  have reorder : ∀ (n : ℕ) x args ρ, ⌜ρ = argRegs args⌝ * (S.below μ n).pre x args ≤
      ⌜μ x args < n⌝ * (⌜ρ = argRegs args⌝ * S.pre x args) :=
    fun _ _ _ _ => le_of_eq (mul_left_comm _ _ _)
  have hall : ∀ n, Meets w p f (S.below μ n) := by
    intro n
    induction n with
    | zero =>
      exact ⟨body, hproc, fun x args => Tri.mono_pre
        (Tri.pure_pre fun h => absurd h (Nat.not_lt_zero _)) (reorder 0 x args)⟩
    | succ n ih =>
      refine ⟨body, hproc, fun x args => Tri.mono_pre ?_ (reorder (n + 1) x args)⟩
      refine Tri.pure_pre fun hlt => hbody (μ x args) ?_ x args rfl
      refine ih.conseq (fun x' args' => ?_) (fun _ _ _ => Assn.le_mul_gc _)
      refine le_trans ?_ (Assn.le_mul_gc _)
      exact Assn.pure_mul_le.mpr fun h => Assn.le_pure_mul (by omega) le_rfl
  refine ⟨body, hproc, fun x args => ?_⟩
  refine ((hall (μ x args + 1)).tri hproc x args).mono_pre fun ρ => ?_
  exact le_trans (Assn.le_pure_mul (Nat.lt_succ_self _) le_rfl) (le_of_eq (mul_left_comm _ _ _))

/-- **Recursive procedures**, in the form that `sep_enter` takes: prove the specification for
the calls of measure below `N + 1` from the specification for the calls of measure below `N`.
The goal is `Meets w p f (S.below μ (N + 1))`, not a `Tri` goal as in `meets_of_rec`. -/
theorem meets_of_below {α : Type u} {w : ℕ} {p : Program} {f : ℕ} {S : Spec α} {body : Stmt}
    (μ : α → List ℕ → ℕ) (hproc : p.procs[f]? = some body)
    (hstep : ∀ N, Meets w p f (S.below μ N) → Meets w p f (S.below μ (N + 1))) :
    Meets w p f S := by
  have hall : ∀ N, Meets w p f (S.below μ N) := by
    intro N
    induction N with
    | zero =>
      refine ⟨body, hproc, fun x args => Tri.mono_pre (Tri.pure_pre fun h => absurd h
        (Nat.not_lt_zero _)) fun ρ => le_of_eq (mul_left_comm _ _ _)⟩
    | succ N ih => exact hstep N ih
  refine ⟨body, hproc, fun x args => ?_⟩
  refine ((hall (μ x args + 1)).tri hproc x args).mono_pre fun ρ => ?_
  exact le_trans (Assn.le_pure_mul (Nat.lt_succ_self _) le_rfl) (le_of_eq (mul_left_comm _ _ _))

end WordRAM
