module

public import WordRAM.Derec.Depth
import WordRAM.Sep.Tri

/-!
# Guarded recursion: recursion of logarithmic depth

A recursive procedure is *guarded* when one of its registers is a counter that halves at each
recursive call and stops the procedure at zero:

* its body is `guarded i rest`: if register `i` is zero, it never ends (`Stmt.diverge`);
  otherwise it runs `rest`;
* `rest` never writes register `i` (`Stmt.Writes`), and every call of the procedure itself in
  `rest` passes, as argument `i`, register `i` shifted right by one bit (`Stmt.HalvesAt`).

A counter is a word, less than `2 ^ w`, so at most `w` frames of one guarded procedure follow
each other on the stack of a run that halts. A program has *guarded recursion*
(`Program.IsGuarded`) when every call goes to a procedure of smaller rank, except the recursive
calls of guarded procedures. Then a halting run never has more than `p.procs.length * (w + 1)`
frames (`Program.IsGuarded.runsToD`): the procedures along the stack have decreasing ranks, and
each one has at most `w + 1` consecutive frames.

The counter costs a proof of a program almost nothing: the contract of a guarded procedure has
one more precondition, for example `2 ^ (levels left) ≤ counter`, where the levels left are the
depth of the recursion below the call, and the counter is a value that the program has, such as
the size of its input. A program without recursion has guarded recursion, with no counter
(`Program.IsNonRecursive.isGuarded`).
-/

@[expose] public section

namespace WordRAM

/-- The statement `s` may write register `r` of the running procedure: by `assign r`, `rand r`,
or as the register of the result of `call r`. -/
def Stmt.Writes (r : ℕ) : Stmt → Prop
  | .assign q _ => q = r
  | .rand q => q = r
  | .call q _ _ => q = r
  | .seq s t => s.Writes r ∨ t.Writes r
  | .cond _ s t => s.Writes r ∨ t.Writes r
  | .loop _ body => body.Writes r
  | _ => False

/-- Every call of procedure `f` in `s` passes, as argument `i`, the value of register `i` shifted
right by one bit. -/
def Stmt.HalvesAt (f i : ℕ) : Stmt → Prop
  | .call _ g args => g = f → args[i]? = some (.bin .shiftRight (.reg i) (.const 1))
  | .seq s t => s.HalvesAt f i ∧ t.HalvesAt f i
  | .cond _ s t => s.HalvesAt f i ∧ t.HalvesAt f i
  | .loop _ body => body.HalvesAt f i
  | _ => True

/-- The statement that never ends: a loop whose test is always `1`. -/
def Stmt.diverge : Stmt :=
  .loop (.const 1) .nop

/-- The body of a guarded procedure with counter register `i`: it never ends if register `i` is
zero, and runs `rest` otherwise. -/
def guarded (i : ℕ) (rest : Stmt) : Stmt :=
  .cond (.reg i) rest Stmt.diverge

/-- The program `p` has *guarded recursion*. There are a rank of the procedures and a counter
register for some of them (the guarded procedures) such that for every procedure `f`, with body
`s`:
* every call in `s` goes to a procedure of smaller rank, or to `f` itself if `f` is guarded;
* if `f` is guarded with counter `i`, then `s = guarded i rest`, where `rest` never writes
  register `i` and every call of `f` in `rest` passes register `i` shifted right by one bit as
  argument `i`. -/
def Program.IsGuarded (p : Program) : Prop :=
  ∃ (rank : ℕ → ℕ) (counter : ℕ → Option ℕ), ∀ (f : ℕ) (s : Stmt), p.procs[f]? = some s →
    (∀ g, s.Calls g → rank g < rank f ∨ (g = f ∧ (counter f).isSome)) ∧
    ∀ i, counter f = some i → ∃ rest, s = guarded i rest ∧ ¬ rest.Writes i ∧ rest.HalvesAt f i

/-- A program without recursion has guarded recursion: rank `p.procs.length - f`, no counter. -/
theorem Program.IsNonRecursive.isGuarded {p : Program} (hp : p.IsNonRecursive) : p.IsGuarded := by
  refine ⟨fun f => p.procs.length - f, fun _ => none, fun f s hs => ⟨fun g hg => Or.inl ?_, ?_⟩⟩
  · have hf : f < p.procs.length := (List.getElem?_eq_some_iff.mp hs).1
    have hfg : f < g := hp f s hs g hg
    dsimp only
    omega
  · intro i hi
    simp at hi

/-- Number of procedures in `p` whose rank is strictly less than `r`. -/
private def rankCount (p : Program) (rank : ℕ → ℕ) (r : ℕ) : ℕ :=
  ((Finset.range p.procs.length).filter (fun g => rank g < r)).card

private theorem rankCount_lt_of_lt {p : Program} {rank : ℕ → ℕ} {g r : ℕ}
    (hg : g < p.procs.length) (hgr : rank g < r) :
    rankCount p rank (rank g) + 1 ≤ rankCount p rank r := by
  unfold rankCount
  have hss : (Finset.range p.procs.length).filter (fun h => rank h < rank g) ⊂
      (Finset.range p.procs.length).filter (fun h => rank h < r) := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun h hh => ?_, fun heq => ?_⟩
    · rw [Finset.mem_filter] at hh ⊢
      exact ⟨hh.1, lt_trans hh.2 hgr⟩
    have hmem : g ∈ (Finset.range p.procs.length).filter (fun h => rank h < r) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hg, hgr⟩
    rw [← heq, Finset.mem_filter] at hmem
    exact lt_irrefl _ hmem.2
  exact Finset.card_lt_card hss

private theorem rankCount_succ_le {p : Program} {rank : ℕ → ℕ} {f : ℕ}
    (hf : f < p.procs.length) :
    rankCount p rank (rank f) + 1 ≤ p.procs.length := by
  unfold rankCount
  have hss : (Finset.range p.procs.length).filter (fun h => rank h < rank f) ⊂
      Finset.range p.procs.length := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
    have hmem : f ∈ Finset.range p.procs.length := Finset.mem_range.mpr hf
    rw [← heq, Finset.mem_filter] at hmem
    exact lt_irrefl _ hmem.2
  have hcard := Finset.card_lt_card hss
  simpa using hcard

private theorem exec_diverge_none {w : ℕ} {p : Program} {ω : ℕ → Bool} {st : State} :
    ∀ fuel, exec w p ω fuel Stmt.diverge st = none
  | 0 => rfl
  | fuel + 1 => by
    conv_lhs => unfold Stmt.diverge exec
    simp only [Expr.eval]
    split_ifs with h1
    · cases fuel with
      | zero => rfl
      | succ fuel =>
        have hnop : exec w p ω (fuel + 1) .nop st = some (.normal, st, 1) := rfl
        have hrec : exec w p ω (fuel + 1) (.loop (.const 1) .nop) st = none :=
          exec_diverge_none (w := w) (p := p) (ω := ω) (st := st) (fuel + 1)
        simp [hnop, hrec]
    · rfl

private theorem exec_guarded_ne_zero {w : ℕ} {p : Program} {ω : ℕ → Bool} {fuel i : ℕ}
    {rest : Stmt} {st : State} {r : Outcome × State × ℕ}
    (h : exec w p ω fuel (guarded i rest) st = some r) : st.regs i ≠ 0 := by
  cases fuel with
  | zero => simp [exec] at h
  | succ fuel =>
    intro h0
    simp only [guarded, exec, Expr.eval, h0, ↓reduceIte, exec_diverge_none] at h
    cases h

private theorem exec_regs_eq_of_not_writes {w : ℕ} {p : Program} {ω : ℕ → Bool} {fuel i : ℕ}
    {s : Stmt} {st : State} {o : Outcome} {st' : State} {c : ℕ}
    (h : exec w p ω fuel s st = some (o, st', c)) (hnw : ¬ s.Writes i) :
    st'.regs i = st.regs i := by
  induction fuel generalizing s st o st' c with
  | zero => simp [exec] at h
  | succ fuel ih =>
    cases s with
    | nop =>
      simp only [exec, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl, _⟩; rfl
    | assign q e =>
      simp only [exec] at h
      cases he : e.eval w st with
      | none => simp [he] at h
      | some v =>
        simp only [he, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl, _⟩
        have hne : i ≠ q := fun h => hnw h.symm
        simp [Function.update_of_ne hne]
    | store a e =>
      simp only [exec] at h
      cases ha : a.eval w st <;> cases he : e.eval w st <;> simp [ha, he] at h
      rcases h with ⟨_, rfl, _⟩; rfl
    | rand q =>
      simp only [exec, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl, _⟩
      have hne : i ≠ q := fun h => hnw h.symm
      simp [Function.update_of_ne hne]
    | seq s₁ s₂ =>
      simp only [Stmt.Writes, not_or] at hnw
      simp only [exec] at h
      cases hs₁ : exec w p ω fuel s₁ st with
      | none => simp [hs₁] at h
      | some res₁ =>
        rcases res₁ with ⟨o₁, st₁, c₁⟩
        have h1 := ih hs₁ hnw.1
        cases o₁ with
        | returned v =>
          simp only [hs₁, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl, _⟩; exact h1
        | normal =>
          simp only [hs₁] at h
          cases hs₂ : exec w p ω fuel s₂ st₁ with
          | none => simp [hs₂] at h
          | some res₂ =>
            rcases res₂ with ⟨o₂, st₂, c₂⟩
            simp only [hs₂, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨_, rfl, _⟩
            exact (ih hs₂ hnw.2).trans h1
    | cond e s₁ s₂ =>
      simp only [Stmt.Writes, not_or] at hnw
      simp only [exec] at h
      cases he : e.eval w st with
      | none => simp [he] at h
      | some v =>
        simp only [he] at h
        cases hbr : exec w p ω fuel (if v = 0 then s₂ else s₁) st with
        | none => simp [hbr] at h
        | some res =>
          rcases res with ⟨o₁, st₁, c₁⟩
          simp only [hbr, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl, _⟩
          have hnw_br : ¬ (if v = 0 then s₂ else s₁).Writes i := by
            split_ifs
            · exact hnw.2
            · exact hnw.1
          exact ih hbr hnw_br
    | loop e body =>
      simp only [exec] at h
      cases he : e.eval w st with
      | none => simp [he] at h
      | some v =>
        simp only [he] at h
        by_cases hv : v = 0
        · simp only [hv, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl, _⟩; rfl
        · simp only [hv, ↓reduceIte] at h
          cases hbody : exec w p ω fuel body st with
          | none => simp [hbody] at h
          | some res₁ =>
            rcases res₁ with ⟨o₁, st₁, c₁⟩
            have h1 := ih (s := body) hbody hnw
            cases o₁ with
            | returned u =>
              simp only [hbody, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨_, rfl, _⟩; exact h1
            | normal =>
              simp only [hbody] at h
              cases hloop : exec w p ω fuel (.loop e body) st₁ with
              | none => simp [hloop] at h
              | some res₂ =>
                rcases res₂ with ⟨o₂, st₂, c₂⟩
                simp only [hloop, Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨_, rfl, _⟩
                exact (ih hloop hnw).trans h1
    | call q fn args =>
      simp only [exec] at h
      cases hargs : evalArgs w st args <;> cases hproc : p.procs[fn]? <;>
        simp only [hargs, hproc] at h
      · simp at h
      · simp at h
      · simp at h
      · rename_i vs body
        cases hbody : exec w p ω fuel body { st with regs := fun k => vs.getD k 0 } with
        | none => simp only [hbody] at h; cases h
        | some res =>
          rcases res with ⟨o₁, st₁, c₁⟩
          simp only [hbody, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl, _⟩
          have hne : i ≠ q := fun h => hnw h.symm
          simp [Function.update_of_ne hne]
    | ret e =>
      simp only [exec] at h
      cases he : e.eval w st with
      | none => simp [he] at h
      | some v =>
        simp only [he, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl, _⟩; rfl

private theorem evalArgs_getD {w : ℕ} {st : State} {args : List Expr} {vs : List ℕ} {i : ℕ}
    {e : Expr} (hargs : evalArgs w st args = some vs) (hi : args[i]? = some e) :
    ∃ v, e.eval w st = some v ∧ vs.getD i 0 = v := by
  induction args generalizing vs i with
  | nil => simp at hi
  | cons a as ih =>
    simp only [evalArgs] at hargs
    cases ha : a.eval w st <;> cases has : evalArgs w st as <;> simp [ha, has] at hargs
    subst hargs
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      exact ⟨_, ha, rfl⟩
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi
      simpa using ih has hi

private theorem eval_shiftRight_one {w : ℕ} {st : State} {i v : ℕ}
    (h : Expr.eval w st (.bin .shiftRight (.reg i) (.const 1)) = some v) :
    v = st.regs i / 2 := by
  simp only [Expr.eval, BinOp.eval] at h
  by_cases h1 : 1 < 2 ^ w
  · simp only [h1, ↓reduceIte] at h
    by_cases hlt : st.regs i >>> 1 < 2 ^ w
    · simp only [hlt, ↓reduceIte, Option.some.injEq] at h
      rw [← h, Nat.shiftRight_eq_div_pow, pow_one]
    · simp [hlt] at h
  · simp [h1] at h

private theorem log2_le_of_lt_two_pow {x w : ℕ} (hx : x < 2 ^ w) : Nat.log 2 x ≤ w := by
  rcases Nat.eq_zero_or_pos x with rfl | hpos
  · simp
  · exact (Nat.log_lt_of_lt_pow hpos.ne' hx).le

/-- Stack-budget invariant for a statement `s` running from state `st` with budget `d` in a guarded
program: either every call goes to a procedure with at most `B - 1` strictly lower-ranked
procedures and `B * (w + 1) ≤ d`, or we are inside a guarded procedure `f` with counter register
`i`, where `rankCount p rank (rank f) * (w + 1) + Nat.log 2 (st.regs i) ≤ d`. -/
private def GuardInv (w : ℕ) (p : Program) (rank : ℕ → ℕ) (counter : ℕ → Option ℕ)
    (s : Stmt) (st : State) (d : ℕ) : Prop :=
  (∃ B, B * (w + 1) ≤ d ∧
    ∀ g, s.Calls g → g < p.procs.length → rankCount p rank (rank g) + 1 ≤ B) ∨
  (∃ f i, counter f = some i ∧
    rankCount p rank (rank f) * (w + 1) + Nat.log 2 (st.regs i) ≤ d ∧
    (∀ g, s.Calls g → rank g < rank f ∨ g = f) ∧
    ¬ s.Writes i ∧ s.HalvesAt f i)

private theorem guardInv_of_fresh_call {w : ℕ} {p : Program} {rank : ℕ → ℕ}
    {counter : ℕ → Option ℕ}
    (hG : ∀ (f : ℕ) (s : Stmt), p.procs[f]? = some s →
      (∀ g, s.Calls g → rank g < rank f ∨ (g = f ∧ (counter f).isSome)) ∧
      ∀ i, counter f = some i → ∃ rest, s = guarded i rest ∧ ¬ rest.Writes i ∧ rest.HalvesAt f i)
    {g d : ℕ} {body : Stmt} {st_cal : State}
    (hproc : p.procs[g]? = some body)
    (hw : WordsOk w st_cal)
    (hd : (rankCount p rank (rank g) + 1) * (w + 1) ≤ d) :
    ∃ d', d = d' + 1 ∧ GuardInv w p rank counter body st_cal d' := by
  have hd_pos : 1 ≤ d := by
    have : 1 ≤ (rankCount p rank (rank g) + 1) * (w + 1) :=
      Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    omega
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have hd' : rankCount p rank (rank g) * (w + 1) + w ≤ d' := by
    have hmul : (rankCount p rank (rank g) + 1) * (w + 1) =
        rankCount p rank (rank g) * (w + 1) + w + 1 := by ring
    omega
  obtain ⟨hcalls, hguard⟩ := hG g body hproc
  cases hc : counter g with
  | none =>
    refine ⟨d', rfl, Or.inl ⟨rankCount p rank (rank g), by omega, fun h hh hlt => ?_⟩⟩
    rcases hcalls h hh with hrank | ⟨_, his⟩
    · exact rankCount_lt_of_lt hlt hrank
    · simp [hc] at his
  | some j =>
    obtain ⟨rest, rfl, hnw, hha⟩ := hguard j hc
    have hlog : Nat.log 2 (st_cal.regs j) ≤ w := log2_le_of_lt_two_pow (hw.1 j)
    refine ⟨d', rfl, Or.inr ⟨g, j, hc, by omega, ?_, ?_, ?_⟩⟩
    · intro h hh
      rcases hcalls h hh with hrank | ⟨heq, _⟩
      · exact Or.inl hrank
      · exact Or.inr heq
    · simpa [guarded, Stmt.Writes, Stmt.diverge] using hnw
    · simpa [guarded, Stmt.HalvesAt, Stmt.diverge] using hha

private theorem execD_of_isGuarded {w : ℕ} {p : Program} {rank : ℕ → ℕ}
    {counter : ℕ → Option ℕ}
    (hG : ∀ (f : ℕ) (s : Stmt), p.procs[f]? = some s →
      (∀ g, s.Calls g → rank g < rank f ∨ (g = f ∧ (counter f).isSome)) ∧
      ∀ i, counter f = some i → ∃ rest, s = guarded i rest ∧ ¬ rest.Writes i ∧ rest.HalvesAt f i)
    {ω : ℕ → Bool} {fuel d : ℕ} {s : Stmt} {st : State} {r : Outcome × State × ℕ}
    (hw : WordsOk w st) (hinv : GuardInv w p rank counter s st d)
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
      have hinv₁ : GuardInv w p rank counter s₁ st d := by
        rcases hinv with ⟨B, hB, hc⟩ | ⟨f, i, hcf, hd, hc, hnw, hha⟩
        · exact Or.inl ⟨B, hB, fun g hg => hc g (Or.inl hg)⟩
        · simp only [Stmt.Writes, not_or] at hnw
          exact Or.inr ⟨f, i, hcf, hd, fun g hg => hc g (Or.inl hg), hnw.1, hha.1⟩
      cases hs₁ : exec w p ω fuel s₁ st with
      | none => simp [hs₁] at h
      | some res₁ =>
        rw [ih hw hinv₁ hs₁]
        rcases res₁ with ⟨o₁, st₁, c₁⟩
        cases o₁ with
        | returned v => simpa [hs₁] using h
        | normal =>
          simp only [hs₁] at h ⊢
          have hw₁ : WordsOk w st₁ := (Runs.wordsOk ⟨fuel, hs₁⟩ hw).1
          have hinv₂ : GuardInv w p rank counter s₂ st₁ d := by
            rcases hinv with ⟨B, hB, hc⟩ | ⟨f, i, hcf, hd, hc, hnw, hha⟩
            · exact Or.inl ⟨B, hB, fun g hg => hc g (Or.inr hg)⟩
            · simp only [Stmt.Writes, not_or] at hnw
              have hreg := exec_regs_eq_of_not_writes hs₁ hnw.1
              exact Or.inr ⟨f, i, hcf, hreg ▸ hd, fun g hg => hc g (Or.inr hg), hnw.2, hha.2⟩
          cases hs₂ : exec w p ω fuel s₂ st₁ with
          | none => simp [hs₂] at h
          | some res₂ =>
            rw [ih hw₁ hinv₂ hs₂]
            simpa [hs₂] using h
    | cond e s₁ s₂ =>
      simp only [exec, execD] at h ⊢
      cases he : e.eval w st with
      | none => simp [he] at h
      | some v =>
        simp only [he] at h ⊢
        have hinv_br : GuardInv w p rank counter (if v = 0 then s₂ else s₁) st d := by
          rcases hinv with ⟨B, hB, hc⟩ | ⟨f, i, hcf, hd, hc, hnw, hha⟩
          · refine Or.inl ⟨B, hB, fun g hg => ?_⟩
            split_ifs at hg
            · exact hc g (Or.inr hg)
            · exact hc g (Or.inl hg)
          · simp only [Stmt.Writes, not_or] at hnw
            split_ifs
            · exact Or.inr ⟨f, i, hcf, hd, fun g hg => hc g (Or.inr hg), hnw.2, hha.2⟩
            · exact Or.inr ⟨f, i, hcf, hd, fun g hg => hc g (Or.inl hg), hnw.1, hha.1⟩
        cases hbr : exec w p ω fuel (if v = 0 then s₂ else s₁) st with
        | none => simp [hbr] at h
        | some res =>
          rw [ih hw hinv_br hbr]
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
          have hinv_body : GuardInv w p rank counter body st d := by
            rcases hinv with ⟨B, hB, hc⟩ | ⟨f, i, hcf, hd, hc, hnw, hha⟩
            · exact Or.inl ⟨B, hB, hc⟩
            · exact Or.inr ⟨f, i, hcf, hd, hc, hnw, hha⟩
          cases hbody : exec w p ω fuel body st with
          | none => simp [hbody] at h
          | some res₁ =>
            rw [ih hw hinv_body hbody]
            rcases res₁ with ⟨o₁, st₁, c₁⟩
            cases o₁ with
            | returned u => simpa [hbody] using h
            | normal =>
              simp only [hbody] at h ⊢
              have hw₁ : WordsOk w st₁ := (Runs.wordsOk ⟨fuel, hbody⟩ hw).1
              have hinv_loop : GuardInv w p rank counter (.loop e body) st₁ d := by
                rcases hinv with ⟨B, hB, hc⟩ | ⟨f, i, hcf, hd, hc, hnw, hha⟩
                · exact Or.inl ⟨B, hB, hc⟩
                · have hreg := exec_regs_eq_of_not_writes hbody hnw
                  exact Or.inr ⟨f, i, hcf, hreg ▸ hd, hc, hnw, hha⟩
              cases hloop : exec w p ω fuel (.loop e body) st₁ with
              | none => simp [hloop] at h
              | some res₂ =>
                rw [ih hw₁ hinv_loop hloop]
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
          have hvs := evalArgs_lt hw.1 hw.2 hargs
          have hw_cal : WordsOk w { st with regs := fun k => vs.getD k 0 } := by
            refine ⟨fun k => ?_, hw.2⟩
            dsimp only
            rcases Nat.lt_or_ge k vs.length with hk | hk
            · rw [List.getD_eq_getElem _ _ hk]; exact hvs _ (List.getElem_mem hk)
            · rw [List.getD_eq_default _ _ hk]; exact Nat.two_pow_pos w
          simp only [hargs, hproc] at h
          cases hbody : exec w p ω fuel body { st with regs := fun k => vs.getD k 0 } with
          | none => simp only [hbody] at h; cases h
          | some res =>
            have hstep : ∃ d', d = d' + 1 ∧
                GuardInv w p rank counter body { st with regs := fun k => vs.getD k 0 } d' := by
              rcases hinv with ⟨B, hB, hc⟩ | ⟨f, i, hcf, hd, hc, hnw, hha⟩
              · have hrc : rankCount p rank (rank fn) + 1 ≤ B := hc fn rfl hfn_lt
                have hd' : (rankCount p rank (rank fn) + 1) * (w + 1) ≤ d :=
                  le_trans (Nat.mul_le_mul_right _ hrc) hB
                exact guardInv_of_fresh_call hG hproc hw_cal hd'
              · rcases hc fn rfl with hrank | rfl
                · have hrc : rankCount p rank (rank fn) + 1 ≤ rankCount p rank (rank f) :=
                    rankCount_lt_of_lt hfn_lt hrank
                  have hd' : (rankCount p rank (rank fn) + 1) * (w + 1) ≤ d :=
                    le_trans (Nat.mul_le_mul_right _ hrc) (by omega)
                  exact guardInv_of_fresh_call hG hproc hw_cal hd'
                · obtain ⟨hcalls_body, hguard⟩ := hG fn body hproc
                  obtain ⟨rest, rfl, hnw_rest, hha_rest⟩ := hguard i hcf
                  have hargi : args[i]? = some (.bin .shiftRight (.reg i) (.const 1)) := hha rfl
                  obtain ⟨v, hv_eval, hv_getD⟩ := evalArgs_getD hargs hargi
                  have hv_eq : v = st.regs i / 2 := eval_shiftRight_one hv_eval
                  have hcal_reg : ({ st with regs := fun k => vs.getD k 0 } : State).regs i =
                      st.regs i / 2 := by
                    simpa [hv_eq] using hv_getD
                  have hne : ({ st with regs := fun k => vs.getD k 0 } : State).regs i ≠ 0 :=
                    exec_guarded_ne_zero hbody
                  have hge2 : 2 ≤ st.regs i := by omega
                  have hlog : Nat.log 2 (st.regs i) = Nat.log 2 (st.regs i / 2) + 1 :=
                    Nat.log_of_one_lt_of_le (by decide) hge2
                  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
                  refine ⟨d', rfl, Or.inr ⟨fn, i, hcf, ?_, ?_, ?_, ?_⟩⟩
                  · rw [hcal_reg]; omega
                  · intro g hg
                    rcases hcalls_body g hg with hrank | ⟨heq, _⟩
                    · exact Or.inl hrank
                    · exact Or.inr heq
                  · simpa [guarded, Stmt.Writes, Stmt.diverge] using hnw_rest
                  · simpa [guarded, Stmt.HalvesAt, Stmt.diverge] using hha_rest
            obtain ⟨d', rfl, hinv_cal⟩ := hstep
            rcases res with ⟨o₁, st₁, c₁⟩
            simp only []
            rw [ih hw_cal hinv_cal hbody]
            simp only [hbody] at h ⊢
            exact h
    | ret e =>
      simp only [exec, execD] at h ⊢
      cases he : e.eval w st <;> simp [he] at h ⊢; exact h

/-- **Guarded recursion, logarithmic stack.** A halting run of a program with guarded recursion,
on an input of words, never has more than `p.procs.length * (w + 1)` frames. -/
theorem Program.IsGuarded.runsToD {w : ℕ} {p : Program} (hp : p.IsGuarded) {input : List ℕ}
    (hin : ∀ v ∈ input, v < 2 ^ w) {ω : ℕ → Bool} {out : List ℕ} {cost : ℕ}
    (h : RunsTo w p input ω out cost) :
    RunsToD w p (p.procs.length * (w + 1)) input ω out cost := by
  obtain ⟨rank, counter, hG⟩ := hp
  obtain ⟨fuel, hfuel⟩ := h
  refine ⟨fuel, ?_⟩
  unfold run at hfuel
  unfold runD
  set st₀ : State := { mem := initMem input, regs := fun _ => 0, pos := 0 }
  have hw₀ : WordsOk w st₀ := by
    refine ⟨fun _ => Nat.two_pow_pos w, fun a => ?_⟩
    simp only [st₀, initMem]
    rcases Nat.lt_or_ge a input.length with ha | ha
    · rw [List.getD_eq_getElem _ _ ha]; exact hin _ (List.getElem_mem ha)
    · rw [List.getD_eq_default _ _ ha]; exact Nat.two_pow_pos w
  have hinv₀ : GuardInv w p rank counter (.call 0 0 [.const input.length]) st₀
      (p.procs.length * (w + 1)) :=
    Or.inl ⟨p.procs.length, le_rfl, fun _ _ hlt => rankCount_succ_le hlt⟩
  cases hx : exec w p ω fuel (.call 0 0 [.const input.length]) st₀ with
  | none => simp [hx] at hfuel
  | some res =>
    rw [execD_of_isGuarded hG hw₀ hinv₀ hx]
    simpa [hx] using hfuel

end WordRAM
