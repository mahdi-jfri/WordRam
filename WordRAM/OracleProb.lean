module

public import WordRAM.OracleExec
public import WordRAM.Coins

/-!
# Bit locality and measurability of oracle runs

Properties of `RunsO` with respect to the random bit stream `ω`, mirroring `WordRAM/ProbRuns.lean`:

* `RunsO.exists_pos_eq`, `RunsO.pos_le`, `RunsO.pos_dvd`: a terminating oracle run advances
  `st.pos` monotonically by a multiple of `w`.
* `RunsO.congr_bits`, `RunsO.congr_bits_ge`: an oracle run depends only on the bits `ω i` for
  `st.pos ≤ i < st'.pos`.
* `dependsOn_runsO`, `dependsOn_exists_runsO`, `measurableSet_exists_runsO`,
  `measurableSet_runsO`, `measurableSet_runsToO`: dependence and measurability under `coins`.
-/

public section

namespace WordRAM

open MeasureTheory

private theorem execO_pos_bound {σ : Type} {O : Oracle σ} :
    ∀ (fuel : ℕ) (w : ℕ) (p : Program) (ω : ℕ → Bool) (s : Stmt) (st : State) (ds : σ)
      {o : Outcome} {st' : State} {ds' : σ} {c : ℕ},
      execO O w p ω fuel s st ds = some (o, st', ds', c) →
      (∃ k, st'.pos = st.pos + k * w) ∧ st'.pos ≤ st.pos + w * 2 ^ fuel
  | 0, _, _, _, _, _, _, _, _, _, _, h => by simp [execO] at h
  | fuel + 1, w, p, ω, s, st, ds, o, st', ds', c, h => by
    have hpow : 2 ^ fuel ≤ 2 ^ (fuel + 1) :=
      Nat.pow_le_pow_right (by decide) (Nat.le_succ fuel)
    cases s with
    | nop =>
      simp only [execO, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl, _, _⟩ := h
      exact ⟨⟨0, by simp⟩, Nat.le_add_right _ _⟩
    | assign r e =>
      simp only [execO] at h
      cases he : e.evalOut w O.isPriv st with
      | none => simp [he] at h
      | some v =>
        simp only [he, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨_, rfl, _, _⟩ := h
        exact ⟨⟨0, by simp⟩, Nat.le_add_right _ _⟩
    | store a e =>
      simp only [execO] at h
      cases ha : a.evalOut w O.isPriv st <;> cases he : e.evalOut w O.isPriv st <;>
        simp [ha, he] at h
      obtain ⟨_, _, rfl, _, _⟩ := h
      exact ⟨⟨0, by simp⟩, Nat.le_add_right _ _⟩
    | rand r =>
      simp only [execO, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl, _, _⟩ := h
      refine ⟨⟨1, by simp⟩, ?_⟩
      have h1 : 1 ≤ 2 ^ (fuel + 1) := Nat.one_le_two_pow
      calc st.pos + w = st.pos + w * 1 := by simp
        _ ≤ st.pos + w * 2 ^ (fuel + 1) := by gcongr
    | seq s t =>
      simp only [execO] at h
      cases hs : execO O w p ω fuel s st ds with
      | none => simp [hs] at h
      | some res₁ =>
        rcases res₁ with ⟨o₁, st₁, ds₁, c₁⟩
        have ⟨⟨k₁, hk₁⟩, hle₁⟩ := execO_pos_bound fuel w p ω s st ds hs
        cases o₁ with
        | returned v =>
          simp only [hs, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, rfl, _, _⟩ := h
          exact ⟨⟨k₁, hk₁⟩, le_trans hle₁ (by gcongr)⟩
        | normal =>
          simp only [hs] at h
          cases ht : execO O w p ω fuel t st₁ ds₁ with
          | none => simp [ht] at h
          | some res₂ =>
            rcases res₂ with ⟨o₂, st₂, ds₂, c₂⟩
            simp only [ht, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨_, rfl, _, _⟩ := h
            have ⟨⟨k₂, hk₂⟩, hle₂⟩ := execO_pos_bound fuel w p ω t st₁ ds₁ ht
            refine ⟨⟨k₁ + k₂, by rw [hk₂, hk₁, Nat.add_mul, add_assoc]⟩, ?_⟩
            calc st₂.pos ≤ st₁.pos + w * 2 ^ fuel := hle₂
              _ ≤ (st.pos + w * 2 ^ fuel) + w * 2 ^ fuel := by gcongr
              _ = st.pos + w * 2 ^ (fuel + 1) := by rw [Nat.pow_succ]; ring
    | cond e s t =>
      simp only [execO] at h
      cases he : e.evalOut w O.isPriv st with
      | none => simp [he] at h
      | some v =>
        simp only [he] at h
        cases hc : execO O w p ω fuel (if v = 0 then t else s) st ds with
        | none => simp [hc] at h
        | some res =>
          rcases res with ⟨o₁, st₁, ds₁, c₁⟩
          simp only [hc, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, rfl, _, _⟩ := h
          have ⟨hk, hle⟩ := execO_pos_bound fuel w p ω (if v = 0 then t else s) st ds hc
          exact ⟨hk, le_trans hle (by gcongr)⟩
    | loop e body =>
      simp only [execO] at h
      cases he : e.evalOut w O.isPriv st with
      | none => simp [he] at h
      | some v =>
        simp only [he] at h
        split_ifs at h with hv
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, rfl, _, _⟩ := h
          exact ⟨⟨0, by simp⟩, Nat.le_add_right _ _⟩
        · cases hb : execO O w p ω fuel body st ds with
          | none => simp [hb] at h
          | some res₁ =>
            rcases res₁ with ⟨o₁, st₁, ds₁, c₁⟩
            have ⟨⟨k₁, hk₁⟩, hle₁⟩ := execO_pos_bound fuel w p ω body st ds hb
            cases o₁ with
            | returned u =>
              simp only [hb, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨_, rfl, _, _⟩ := h
              exact ⟨⟨k₁, hk₁⟩, le_trans hle₁ (by gcongr)⟩
            | normal =>
              simp only [hb] at h
              cases hl : execO O w p ω fuel (.loop e body) st₁ ds₁ with
              | none => simp [hl] at h
              | some res₂ =>
                rcases res₂ with ⟨o₂, st₂, ds₂, c₂⟩
                simp only [hl, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨_, rfl, _, _⟩ := h
                have ⟨⟨k₂, hk₂⟩, hle₂⟩ := execO_pos_bound fuel w p ω (.loop e body) st₁ ds₁ hl
                refine ⟨⟨k₁ + k₂, by rw [hk₂, hk₁, Nat.add_mul, add_assoc]⟩, ?_⟩
                calc st₂.pos ≤ st₁.pos + w * 2 ^ fuel := hle₂
                  _ ≤ (st.pos + w * 2 ^ fuel) + w * 2 ^ fuel := by gcongr
                  _ = st.pos + w * 2 ^ (fuel + 1) := by rw [Nat.pow_succ]; ring
    | call r f args =>
      simp only [execO] at h
      cases hargs : evalArgsOut w O.isPriv st args with
      | none => simp [hargs] at h
      | some vs =>
        simp only [hargs] at h
        cases hO : O.call f with
        | some fn =>
          simp only [hO] at h
          cases hfn : fn ds vs with
          | none => simp [hfn] at h
          | some res =>
            rcases res with ⟨u, ds₁⟩
            simp only [hfn] at h
            split_ifs at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨_, rfl, _, _⟩ := h
            exact ⟨⟨0, by simp⟩, Nat.le_add_right _ _⟩
        | none =>
          simp only [hO] at h
          cases hproc : p.procs[f]? with
          | none => simp [hproc] at h
          | some body =>
            simp only [hproc] at h
            cases hb : execO O w p ω fuel body { st with regs := fun i => vs.getD i 0 } ds with
            | none => simp only [hb] at h; cases h
            | some res =>
              rcases res with ⟨o₁, st₁, ds₁, c₁⟩
              simp only [hb, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨_, rfl, _, _⟩ := h
              have ⟨hk, hle⟩ := execO_pos_bound fuel w p ω body
                { st with regs := fun i => vs.getD i 0 } ds hb
              exact ⟨hk, le_trans hle (by gcongr)⟩
    | ret e =>
      simp only [execO] at h
      cases he : e.evalOut w O.isPriv st with
      | none => simp [he] at h
      | some v =>
        simp only [he, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨_, rfl, _, _⟩ := h
        exact ⟨⟨0, by simp⟩, Nat.le_add_right _ _⟩

private theorem execO_congr_bits {σ : Type} {O : Oracle σ} :
    ∀ (fuel : ℕ) (w : ℕ) (p : Program) (ω ω' : ℕ → Bool) (s : Stmt) (st : State) (ds : σ)
      {o : Outcome} {st' : State} {ds' : σ} {c : ℕ},
      execO O w p ω fuel s st ds = some (o, st', ds', c) →
      (∀ i, st.pos ≤ i → i < st'.pos → ω' i = ω i) →
      execO O w p ω' fuel s st ds = some (o, st', ds', c)
  | 0, _, _, _, _, _, _, _, _, _, _, _, h, _ => by simp [execO] at h
  | fuel + 1, w, p, ω, ω', s, st, ds, o, st', ds', c, h, heq => by
    cases s with
    | nop => simpa [execO] using h
    | assign r e => simpa [execO] using h
    | store a e => simpa [execO] using h
    | rand r =>
      simp only [execO, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      have hread : readWord ω' st.pos w = readWord ω st.pos w :=
        readWord_congr fun i hi₁ hi₂ => heq i hi₁ hi₂
      simp [execO, hread]
    | seq s t =>
      simp only [execO] at h ⊢
      cases hs : execO O w p ω fuel s st ds with
      | none => simp [hs] at h
      | some res₁ =>
        rcases res₁ with ⟨o₁, st₁, ds₁, c₁⟩
        have ⟨⟨k₁, hk₁⟩, _⟩ := execO_pos_bound fuel w p ω s st ds hs
        have hle₁ : st.pos ≤ st₁.pos := by omega
        cases o₁ with
        | returned v =>
          simp only [hs, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h
          rw [execO_congr_bits fuel w p ω ω' s st ds hs heq]
        | normal =>
          simp only [hs] at h
          cases ht : execO O w p ω fuel t st₁ ds₁ with
          | none => simp [ht] at h
          | some res₂ =>
            rcases res₂ with ⟨o₂, st₂, ds₂, c₂⟩
            simp only [ht, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl, rfl⟩ := h
            have ⟨⟨k₂, hk₂⟩, _⟩ := execO_pos_bound fuel w p ω t st₁ ds₁ ht
            have hle₂ : st₁.pos ≤ st₂.pos := by omega
            have hs' := execO_congr_bits fuel w p ω ω' s st ds hs
              fun i hi₁ hi₂ => heq i hi₁ (lt_of_lt_of_le hi₂ hle₂)
            have ht' := execO_congr_bits fuel w p ω ω' t st₁ ds₁ ht
              fun i hi₁ hi₂ => heq i (le_trans hle₁ hi₁) hi₂
            simp only [hs', ht']
    | cond e s t =>
      simp only [execO] at h ⊢
      cases he : e.evalOut w O.isPriv st with
      | none => simp [he] at h
      | some v =>
        simp only [he] at h ⊢
        cases hc : execO O w p ω fuel (if v = 0 then t else s) st ds with
        | none => simp [hc] at h
        | some res =>
          rcases res with ⟨o₁, st₁, ds₁, c₁⟩
          simp only [hc, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h
          rw [execO_congr_bits fuel w p ω ω' (if v = 0 then t else s) st ds hc heq]
    | loop e body =>
      simp only [execO] at h ⊢
      cases he : e.evalOut w O.isPriv st with
      | none => simp [he] at h
      | some v =>
        simp only [he] at h ⊢
        split_ifs at h ⊢ with hv
        · exact h
        · cases hb : execO O w p ω fuel body st ds with
          | none => simp [hb] at h
          | some res₁ =>
            rcases res₁ with ⟨o₁, st₁, ds₁, c₁⟩
            have ⟨⟨k₁, hk₁⟩, _⟩ := execO_pos_bound fuel w p ω body st ds hb
            have hle₁ : st.pos ≤ st₁.pos := by omega
            cases o₁ with
            | returned u =>
              simp only [hb, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl, rfl⟩ := h
              rw [execO_congr_bits fuel w p ω ω' body st ds hb heq]
            | normal =>
              simp only [hb] at h
              cases hl : execO O w p ω fuel (.loop e body) st₁ ds₁ with
              | none => simp [hl] at h
              | some res₂ =>
                rcases res₂ with ⟨o₂, st₂, ds₂, c₂⟩
                simp only [hl, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl, rfl, rfl⟩ := h
                have ⟨⟨k₂, hk₂⟩, _⟩ := execO_pos_bound fuel w p ω (.loop e body) st₁ ds₁ hl
                have hle₂ : st₁.pos ≤ st₂.pos := by omega
                have hb' := execO_congr_bits fuel w p ω ω' body st ds hb
                  fun i hi₁ hi₂ => heq i hi₁ (lt_of_lt_of_le hi₂ hle₂)
                have hl' := execO_congr_bits fuel w p ω ω' (.loop e body) st₁ ds₁ hl
                  fun i hi₁ hi₂ => heq i (le_trans hle₁ hi₁) hi₂
                simp only [hb', hl']
    | call r f args =>
      simp only [execO] at h ⊢
      cases hargs : evalArgsOut w O.isPriv st args with
      | none => simp [hargs] at h
      | some vs =>
        simp only [hargs] at h ⊢
        cases hO : O.call f with
        | some fn => simpa [hO] using h
        | none =>
          simp only [hO] at h ⊢
          cases hproc : p.procs[f]? with
          | none => simp [hproc] at h
          | some body =>
            simp only [hproc] at h ⊢
            cases hb : execO O w p ω fuel body { st with regs := fun i => vs.getD i 0 } ds with
            | none => simp only [hb] at h; cases h
            | some res =>
              rcases res with ⟨o₁, st₁, ds₁, c₁⟩
              simp only [hb, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl, rfl⟩ := h
              rw [execO_congr_bits fuel w p ω ω' body { st with regs := fun i => vs.getD i 0 }
                ds hb heq]
    | ret e => simpa [execO] using h

/-- An oracle run advances `st.pos` by a multiple of `w`. -/
theorem RunsO.exists_pos_eq {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program} {ω : ℕ → Bool}
    {s : Stmt} {st : State} {ds : σ} {o : Outcome} {st' : State} {ds' : σ} {c : ℕ}
    (h : RunsO O w p ω s st ds o st' ds' c) : ∃ k, st'.pos = st.pos + k * w := by
  obtain ⟨fuel, hfuel⟩ := h
  exact (execO_pos_bound fuel w p ω s st ds hfuel).1

/-- An oracle run never decreases `st.pos`. -/
theorem RunsO.pos_le {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program} {ω : ℕ → Bool}
    {s : Stmt} {st : State} {ds : σ} {o : Outcome} {st' : State} {ds' : σ} {c : ℕ}
    (h : RunsO O w p ω s st ds o st' ds' c) : st.pos ≤ st'.pos := by
  obtain ⟨k, hk⟩ := h.exists_pos_eq; omega

/-- The number of random bits read by an oracle run is a multiple of `w`. -/
theorem RunsO.pos_dvd {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program} {ω : ℕ → Bool}
    {s : Stmt} {st : State} {ds : σ} {o : Outcome} {st' : State} {ds' : σ} {c : ℕ}
    (h : RunsO O w p ω s st ds o st' ds' c) : w ∣ st'.pos - st.pos := by
  obtain ⟨k, hk⟩ := h.exists_pos_eq
  exact ⟨k, by rw [hk, Nat.add_sub_cancel_left, Nat.mul_comm]⟩

/-- An oracle run depends only on the random bits in `[st.pos, st'.pos)`. -/
theorem RunsO.congr_bits {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program} {ω ω' : ℕ → Bool}
    {s : Stmt} {st : State} {ds : σ} {o : Outcome} {st' : State} {ds' : σ} {c : ℕ}
    (h : RunsO O w p ω s st ds o st' ds' c)
    (heq : ∀ i, st.pos ≤ i → i < st'.pos → ω' i = ω i) :
    RunsO O w p ω' s st ds o st' ds' c := by
  obtain ⟨fuel, hfuel⟩ := h
  exact ⟨fuel, execO_congr_bits fuel w p ω ω' s st ds hfuel heq⟩

/-- An oracle run depends only on the random bits from `st.pos` on. -/
theorem RunsO.congr_bits_ge {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program} {ω ω' : ℕ → Bool}
    {s : Stmt} {st : State} {ds : σ} {o : Outcome} {st' : State} {ds' : σ} {c : ℕ}
    (h : RunsO O w p ω s st ds o st' ds' c)
    (heq : ∀ i, st.pos ≤ i → ω' i = ω i) :
    RunsO O w p ω' s st ds o st' ds' c :=
  h.congr_bits fun i hi _ => heq i hi

/-- A single oracle run depends only on `[st.pos, st'.pos)`. -/
theorem dependsOn_runsO {σ : Type} (O : Oracle σ) (w : ℕ) (p : Program) (s : Stmt)
    (st : State) (ds : σ) (o : Outcome) (st' : State) (ds' : σ) (c : ℕ) :
    DependsOn (· ∈ {ω | RunsO O w p ω s st ds o st' ds' c}) (Set.Ico st.pos st'.pos) := by
  intro ω₁ ω₂ heq
  apply propext
  constructor
  · intro h; exact h.congr_bits fun i hi₁ hi₂ => (heq i ⟨hi₁, hi₂⟩).symm
  · intro h; exact h.congr_bits fun i hi₁ hi₂ => heq i ⟨hi₁, hi₂⟩

/-- Any existentially quantified property of oracle runs from `(st, ds)` depends only on bits
`≥ st.pos`. -/
theorem dependsOn_exists_runsO {σ : Type} (O : Oracle σ) (w : ℕ) (p : Program) (s : Stmt)
    (st : State) (ds : σ) (P : Outcome → State → σ → ℕ → Prop) :
    DependsOn (· ∈ {ω | ∃ o st' ds' c, RunsO O w p ω s st ds o st' ds' c ∧ P o st' ds' c})
      {i | st.pos ≤ i} := by
  intro ω₁ ω₂ heq
  apply propext
  constructor
  · rintro ⟨o, st', ds', c, hrun, hp⟩
    exact ⟨o, st', ds', c, hrun.congr_bits_ge fun i hi => (heq i hi).symm, hp⟩
  · rintro ⟨o, st', ds', c, hrun, hp⟩
    exact ⟨o, st', ds', c, hrun.congr_bits_ge fun i hi => heq i hi, hp⟩

/-- Any existentially quantified property of terminating oracle runs is measurable under `coins`. -/
theorem measurableSet_exists_runsO {σ : Type} (O : Oracle σ) (w : ℕ) (p : Program) (s : Stmt)
    (st : State) (ds : σ) (P : Outcome → State → σ → ℕ → Prop) :
    MeasurableSet {ω | ∃ o st' ds' c, RunsO O w p ω s st ds o st' ds' c ∧ P o st' ds' c} := by
  have hunion :
      {ω | ∃ o st' ds' c, RunsO O w p ω s st ds o st' ds' c ∧ P o st' ds' c} =
        ⋃ fuel : ℕ, {ω | ∃ o st' ds' c,
          execO O w p ω fuel s st ds = some (o, st', ds', c) ∧ P o st' ds' c} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, RunsO]
    exact ⟨fun ⟨o, st', ds', c, ⟨fuel, hf⟩, hp⟩ => ⟨fuel, o, st', ds', c, hf, hp⟩,
      fun ⟨fuel, o, st', ds', c, hf, hp⟩ => ⟨o, st', ds', c, ⟨fuel, hf⟩, hp⟩⟩
  rw [hunion]
  refine MeasurableSet.iUnion fun fuel => ?_
  refine measurableSet_of_dependsOn_finite
    (Finset.finite_toSet (Finset.range (st.pos + w * 2 ^ fuel))) ?_
  intro ω₁ ω₂ heq
  apply propext
  have hhalf : ∀ ωa ωb,
      (∀ i ∈ (↑(Finset.range (st.pos + w * 2 ^ fuel)) : Set ℕ), ωa i = ωb i) →
      (∃ o st' ds' c, execO O w p ωa fuel s st ds = some (o, st', ds', c) ∧ P o st' ds' c) →
      (∃ o st' ds' c, execO O w p ωb fuel s st ds = some (o, st', ds', c) ∧ P o st' ds' c) := by
    rintro ωa ωb hab ⟨o, st', ds', c, hrun, hp⟩
    have ⟨_, hle⟩ := execO_pos_bound fuel w p ωa s st ds hrun
    refine ⟨o, st', ds', c, execO_congr_bits fuel w p ωa ωb s st ds hrun ?_, hp⟩
    intro i _ hi₂
    have hi_lt : i < st.pos + w * 2 ^ fuel := lt_of_lt_of_le hi₂ hle
    exact (hab i (Finset.mem_coe.mpr (Finset.mem_range.mpr hi_lt))).symm
  exact ⟨hhalf ω₁ ω₂ heq, hhalf ω₂ ω₁ fun i hi => (heq i hi).symm⟩

/-- A fixed oracle run predicate is measurable under `coins`. -/
theorem measurableSet_runsO {σ : Type} (O : Oracle σ) (w : ℕ) (p : Program) (s : Stmt)
    (st : State) (ds : σ) (o : Outcome) (st' : State) (ds' : σ) (c : ℕ) :
    MeasurableSet {ω | RunsO O w p ω s st ds o st' ds' c} := by
  have heq : {ω | RunsO O w p ω s st ds o st' ds' c} =
      {ω | ∃ o₁ st₁ ds₁ c₁, RunsO O w p ω s st ds o₁ st₁ ds₁ c₁ ∧
        (o₁ = o ∧ st₁ = st' ∧ ds₁ = ds' ∧ c₁ = c)} := by
    ext ω; simp
  rw [heq]
  exact measurableSet_exists_runsO O w p s st ds _

/-- Any predicate over whole-program oracle runs `RunsToO` is measurable under `coins`. -/
theorem measurableSet_runsToO {σ : Type} (O : Oracle σ) (w : ℕ) (p : Program) (ds₀ : σ)
    (input : List ℕ) (P : List ℕ → σ → ℕ → Prop) :
    MeasurableSet {ω | ∃ out ds' cost, RunsToO O w p ds₀ input ω out ds' cost ∧ P out ds' cost} := by
  have heq : {ω | ∃ out ds' cost, RunsToO O w p ds₀ input ω out ds' cost ∧ P out ds' cost} =
      {ω | ∃ o st ds' cost,
        RunsO O w p ω (.call 0 0 [.const input.length])
          { mem := initMem input, regs := fun _ => 0, pos := 0 } ds₀ o st ds' cost ∧
        (List.range (st.regs 0)).all (fun i => !O.isPriv i) = true ∧
        P ((List.range (st.regs 0)).map st.mem) ds' cost} := by
    ext ω
    simp only [Set.mem_ofPred_eq, runsToO_iff_exists_runsO]
    constructor
    · rintro ⟨out, ds', cost, ⟨o, st, hrun, hall, rfl⟩, hP⟩
      exact ⟨o, st, ds', cost, hrun, hall, hP⟩
    · rintro ⟨o, st, ds', cost, hrun, hall, hP⟩
      exact ⟨(List.range (st.regs 0)).map st.mem, ds', cost, ⟨o, st, hrun, hall, rfl⟩, hP⟩
  rw [heq]
  exact measurableSet_exists_runsO O w p _ _ ds₀ _

end WordRAM
