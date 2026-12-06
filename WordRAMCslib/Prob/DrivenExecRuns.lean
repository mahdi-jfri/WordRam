module

public import WordRAMCslib.Prob.DrivenExec
public import WordRAMCslib.Prob.Driven
public import CslibFrontier.Computability.WordRAM.Compile
import WordRAMCslib.Prob.Rejection
import WordRAMCslib.Prob.Law

/-!
# Relating structured driven executions to flat driven runs

Connects `DrivenExec` to flat `drivenRun` for `Code.assemble` and `Code.program`: determinism,
constructor inversions, soundness, completeness for halting runs, `cslibProb` formulas, and
power-of-two `rand` rules.
-/

public section

namespace WordRAMCslib

open Cslib.WordRAM

variable {B : Basis} {r w : ℕ} {ω : ℕ → Bool} {p : Program B r} {c : Code B r} {out : Fin r}

private theorem DrivenExec.unique_prod {x y₁ y₂ : Data r × ℕ} {n₁ n₂ : ℕ}
    (h₁ : DrivenExec w ω c x y₁ n₁) (h₂ : DrivenExec w ω c x y₂ n₂) : y₁ = y₂ ∧ n₁ = n₂ := by
  induction h₁ generalizing y₂ n₂ <;> cases h₂ <;> grind

/-- Structured driven executions are deterministic. -/
theorem DrivenExec.unique {x y₁ y₂ : Data r} {q q₁ q₂ n₁ n₂ : ℕ}
    (h₁ : DrivenExec w ω c (x, q) (y₁, q₁) n₁) (h₂ : DrivenExec w ω c (x, q) (y₂, q₂) n₂) :
    y₁ = y₂ ∧ q₁ = q₂ ∧ n₁ = n₂ :=
  let ⟨hp, hn⟩ := h₁.unique_prod h₂
  ⟨(Prod.mk.inj hp).1, (Prod.mk.inj hp).2, hn⟩

private theorem contains_br {cond : Cond r} {pos neg : Code B r} {b : ℕ}
    (hp : p.Contains b ((Code.branch cond pos neg).assemble b)) :
    p.Contains (b + neg.size + 1)
      (.jump (b + neg.size + pos.size + 2) :: pos.assemble (b + neg.size + 2)) := by
  simpa [Code.length_assemble, Nat.add_assoc] using hp.append_right

/-- **Soundness of assembly for `DrivenExec`.** -/
theorem DrivenExec.runs {base : ℕ} {x y : Data r} {q q' n : ℕ}
    (h : DrivenExec w ω c (x, q) (y, q') n) (hp : p.Contains base (c.assemble base)) :
    drivenRun w p n (.running ⟨base, x⟩, q) ω = some (.running ⟨base + c.size, y⟩, q') := by
  suffices ∀ {c xq yq n}, DrivenExec w ω c xq yq n → ∀ b, p.Contains b (c.assemble b) →
      drivenRun w p n (.running ⟨b, xq.1⟩, xq.2) ω =
        some (.running ⟨b + c.size, yq.1⟩, yq.2) from this h base hp
  intro _ _ _ _ h
  induction h with
  | op ho =>
    intro b hp
    rw [drivenRun_succ, drivenStep_op (s := ⟨b, _⟩) hp.head ho]
    rfl
  | rand hf hj =>
    intro b hp
    rw [drivenRun_succ, drivenStep_rand_of_fits (s := ⟨b, _⟩) hp.head hf, hj]
    rfl
  | seq _ _ i₁ i₂ =>
    intro b hp
    simp [drivenRun_add, i₁ b hp.append_left,
      i₂ _ (by simpa [Code.assemble] using hp.append_right), Code.size, Nat.add_assoc]
  | @branch_pos _ pos neg _ _ m hc _ i =>
    intro b hp
    rw [drivenRun_succ, drivenStep_branch (s := ⟨b, _⟩) hp.append_left.head]
    simp only [hc, ↓reduceIte]
    have h1 := i _ (by simpa [Nat.add_assoc] using (contains_br hp).cons_tail)
    simpa [Code.size, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h1
  | @branch_neg _ pos neg _ _ m hc _ i =>
    intro b hp
    rw [show m + 2 = (m + 1) + 1 by omega, drivenRun_succ,
      drivenStep_branch (s := ⟨b, _⟩) hp.append_left.head]
    simp only [hc, ↓reduceIte, drivenRun_add, i _ hp.append_left.cons_tail, Option.bind_some]
    rw [show b + 1 + neg.size = b + neg.size + 1 by omega, drivenRun_succ,
      drivenStep_jump (s := ⟨_, _⟩) (contains_br hp).head]
    simp [Code.size, Nat.add_assoc]
  | loop_exit hc =>
    intro b hp
    rw [drivenRun_succ, drivenStep_branch (s := ⟨b, _⟩) hp.append_left.head]
    simp only [hc, ↓reduceIte]
    rw [drivenRun_succ, drivenStep_jump (s := ⟨b + 1, _⟩) hp.append_left.cons_tail.head]
    simp [Code.size, Nat.add_assoc]
  | @loop_iter _ body _ _ _ m k hc _ _ ib il =>
    intro b hp
    rw [show m + k + 2 = (m + (k + 1)) + 1 by omega, drivenRun_succ,
      drivenStep_branch (s := ⟨b, _⟩) hp.append_left.head]
    simp only [hc, ↓reduceIte]
    have hb := ib _ (by simpa [Nat.add_assoc] using hp.append_left.cons_tail.cons_tail)
    have hjb : p[b + body.size + 2]? = some (.jump b) := by
      simpa [Code.length_assemble, Nat.add_assoc] using hp.append_right.head
    rw [drivenRun_add, hb, Option.bind_some, show b + 2 + body.size = b + body.size + 2 by omega,
      drivenRun_succ, drivenStep_jump (s := ⟨_, _⟩) hjb]
    exact il b hp

/-- Inversion lemma for `DrivenExec` of an `.op`. -/
theorem DrivenExec.inv_op {o : Op B r} {x y : Data r} {q q' n : ℕ} :
    DrivenExec w ω (.op o) (x, q) (y, q') n → o.eval w x = some y ∧ q' = q ∧ n = 1
  | .op ho => ⟨ho, rfl, rfl⟩

/-- Inversion lemma for `DrivenExec` of a `.seq`. -/
theorem DrivenExec.inv_seq {c₁ c₂ : Code B r} {x z : Data r} {q q' n : ℕ} :
    DrivenExec w ω (.seq c₁ c₂) (x, q) (z, q') n → ∃ y qm n₁ n₂,
      DrivenExec w ω c₁ (x, q) (y, qm) n₁ ∧ DrivenExec w ω c₂ (y, qm) (z, q') n₂ ∧ n = n₁ + n₂
  | .seq h₁ h₂ => ⟨_, _, _, _, h₁, h₂, rfl⟩

/-- Inversion lemma for `DrivenExec` of a `.branch`. -/
theorem DrivenExec.inv_branch {cond : Cond r} {pos neg : Code B r} {x y : Data r} {q q' n : ℕ} :
    DrivenExec w ω (.branch cond pos neg) (x, q) (y, q') n →
    (cond.Holds x ∧ ∃ m, DrivenExec w ω pos (x, q) (y, q') m ∧ n = m + 1) ∨
    (¬cond.Holds x ∧ ∃ m, DrivenExec w ω neg (x, q) (y, q') m ∧ n = m + 2)
  | .branch_pos hc hp => .inl ⟨hc, _, hp, rfl⟩
  | .branch_neg hc hn => .inr ⟨hc, _, hn, rfl⟩

/-- Inversion lemma for a taken `.branch`. -/
theorem DrivenExec.inv_branch_pos {cond : Cond r} {pos neg : Code B r} {x y : Data r} {q q' n : ℕ}
    (h : DrivenExec w ω (.branch cond pos neg) (x, q) (y, q') n) (hc : cond.Holds x) :
    ∃ m, DrivenExec w ω pos (x, q) (y, q') m ∧ n = m + 1 :=
  h.inv_branch.elim (·.2) fun h' => absurd hc h'.1

/-- Inversion lemma for an untaken `.branch`. -/
theorem DrivenExec.inv_branch_neg {cond : Cond r} {pos neg : Code B r} {x y : Data r} {q q' n : ℕ}
    (h : DrivenExec w ω (.branch cond pos neg) (x, q) (y, q') n) (hc : ¬cond.Holds x) :
    ∃ m, DrivenExec w ω neg (x, q) (y, q') m ∧ n = m + 2 :=
  h.inv_branch.elim (fun h' => absurd h'.1 hc) (·.2)

/-- Inversion lemma for `DrivenExec` of a `.loop`. -/
theorem DrivenExec.inv_loop {cond : Cond r} {body : Code B r} {x z : Data r} {q q' n : ℕ} :
    DrivenExec w ω (.loop cond body) (x, q) (z, q') n →
    (¬cond.Holds x ∧ z = x ∧ q' = q ∧ n = 2) ∨
    (cond.Holds x ∧ ∃ y qm m k,
      DrivenExec w ω body (x, q) (y, qm) m ∧
      DrivenExec w ω (.loop cond body) (y, qm) (z, q') k ∧ n = m + k + 2)
  | .loop_exit hn => .inl ⟨hn, rfl, rfl, rfl⟩
  | .loop_iter hc hb hl => .inr ⟨hc, _, _, _, _, hb, hl, rfl⟩

/-- Inversion lemma for an exiting `.loop`. -/
theorem DrivenExec.inv_loop_exit {cond : Cond r} {body : Code B r} {x z : Data r} {q q' n : ℕ}
    (h : DrivenExec w ω (.loop cond body) (x, q) (z, q') n) (hc : ¬cond.Holds x) :
    z = x ∧ q' = q ∧ n = 2 :=
  h.inv_loop.elim (·.2) fun h' => absurd h'.1 hc

private theorem step_halted {T : ℕ} {s : State r} {d : Data r} {q q'' v : ℕ} {st' : RandCfg r × ℕ}
    (hs : drivenStep w p (.running s, q) ω = some st')
    (h : drivenRun w p T (.running s, q) ω = some (.halted v d, q'')) :
    ∃ k, T = k + 1 ∧ drivenRun w p k st' ω = some (.halted v d, q'') := by
  cases T with
  | zero => simp at h
  | succ k => rw [drivenRun_succ, hs] at h; exact ⟨k, rfl, h⟩

private theorem drivenExec_of_halted {base T : ℕ} {c : Code B r} {x d : Data r} {q q'' v : ℕ}
    (hp : p.Contains base (c.assemble base))
    (hrun : drivenRun w p T (.running ⟨base, x⟩, q) ω = some (.halted v d, q'')) :
    ∃ y q' n, n ≤ T ∧ DrivenExec w ω c (x, q) (y, q') n ∧
      drivenRun w p (T - n) (.running ⟨base + c.size, y⟩, q') ω = some (.halted v d, q'') := by
  induction c generalizing base T x q with
  | op o =>
    cases ho : o.eval w x with
    | none =>
      obtain ⟨_, _, h⟩ := step_halted (drivenStep_op_fault (s := ⟨base, x⟩) hp.head ho) hrun
      simp at h
    | some y =>
      obtain ⟨_, rfl, h⟩ := step_halted (drivenStep_op (s := ⟨base, x⟩) hp.head ho) hrun
      exact ⟨y, q, 1, by omega, .op ho, h⟩
  | rand dst src =>
    by_cases hfit : Fits w (x.regs src)
    · cases T with
      | zero => simp at hrun
      | succ T =>
        rw [drivenRun_succ, drivenStep_rand_of_fits (s := ⟨base, x⟩) hp.head hfit] at hrun
        cases hrej : rejIndex w (x.regs src) ω q with
        | none => simp [hrej] at hrun
        | some j =>
          simp only [hrej] at hrun
          exact ⟨_, _, 1, by omega, .rand hfit hrej, hrun⟩
    · obtain ⟨_, _, h⟩ :=
        step_halted (drivenStep_rand_of_not_fits (s := ⟨base, x⟩) hp.head hfit) hrun
      simp at h
  | seq c₁ c₂ ih₁ ih₂ =>
    obtain ⟨y, qm, n₁, hn₁, he₁, hrun₁⟩ := ih₁ hp.append_left hrun
    have hp₂ := by simpa [Code.assemble, Code.length_assemble] using hp.append_right
    obtain ⟨z, q', n₂, hn₂, he₂, hrun₂⟩ := ih₂ hp₂ hrun₁
    exact ⟨z, q', n₁ + n₂, by omega, .seq he₁ he₂,
      by simpa [Nat.sub_sub, Code.size, Nat.add_assoc] using hrun₂⟩
  | branch cond pos neg ihp ihn =>
    obtain ⟨T, rfl, h1⟩ :=
      step_halted (drivenStep_branch (s := ⟨base, x⟩) hp.append_left.head) hrun
    by_cases hc : cond.Holds x
    · have hp' := by simpa [Nat.add_assoc] using (contains_br hp).cons_tail
      obtain ⟨y, q', m, hm, hep, hrun'⟩ := ihp hp' (by simpa [hc, Nat.add_assoc] using h1)
      exact ⟨y, q', m + 1, by omega, .branch_pos hc hep,
        by simpa [Code.size, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hrun'⟩
    · obtain ⟨y, q', m, hm, hen, hrun'⟩ := ihn hp.append_left.cons_tail (by simpa [hc] using h1)
      obtain ⟨k, hk, hrun'⟩ := step_halted (drivenStep_jump (s := ⟨_, _⟩) (contains_br hp).head)
        (by simpa [Nat.add_assoc, Nat.add_comm 1] using hrun')
      exact ⟨y, q', m + 2, by omega, .branch_neg hc hen,
        by simpa [show T + 1 - (m + 2) = k by omega, Code.size, Nat.add_assoc] using hrun'⟩
  | loop cond body ihb =>
    induction T using Nat.strong_induction_on generalizing x q with
    | _ T ihT =>
      obtain ⟨T, rfl, h1⟩ :=
        step_halted (drivenStep_branch (s := ⟨base, x⟩) hp.append_left.head) hrun
      by_cases hc : cond.Holds x
      · have hpb := by simpa [Nat.add_assoc] using hp.append_left.cons_tail.cons_tail
        obtain ⟨y, qm, m, hm, heb, hrun'⟩ := ihb hpb (by simpa [hc] using h1)
        have hjb : p[base + body.size + 2]? = some (.jump base) := by
          simpa [Code.length_assemble, Nat.add_assoc] using hp.append_right.head
        obtain ⟨k, hk, hrun'⟩ := step_halted (drivenStep_jump (s := ⟨_, _⟩) hjb)
          (by simpa [Nat.add_assoc, Nat.add_comm 2] using hrun')
        obtain ⟨z, q', n, hn, hel, hrun''⟩ := ihT k (by omega) hrun'
        exact ⟨z, q', m + n + 2, by omega, .loop_iter hc heb hel,
          by simpa [show T + 1 - (m + n + 2) = k - n by omega] using hrun''⟩
      · obtain ⟨k, rfl, h2⟩ := step_halted
          (drivenStep_jump (s := ⟨base + 1, x⟩) hp.append_left.cons_tail.head)
          (by simpa [hc] using h1)
        exact ⟨x, q, 2, by omega, .loop_exit hc, by simpa [Code.size, Nat.add_assoc] using h2⟩

/-- A `DrivenExec` of `c` in `n` instructions halts `c.program out` at every budget `T ≥ n + 1`. -/
theorem DrivenExec.drivenRun_program_of_le {x y : Data r} {q q' n T : ℕ}
    (h : DrivenExec w ω c (x, q) (y, q') n) (out : Fin r) (hT : n + 1 ≤ T) :
    drivenRun w (c.program out) T (.running ⟨0, x⟩, q) ω = some (.halted (y.regs out) y, q') := by
  refine drivenRun_halted_mono ?_ hT
  rw [drivenRun_add, h.runs (Program.Contains.self (c.program out)).append_left, Option.bind_some,
    drivenRun_succ, drivenStep_halt (s := ⟨0 + c.size, y⟩) (i := out) (by simp [Code.program])]
  rfl

private theorem haltedWith_iff {T : ℕ} {input l : List ℕ} {q : ℕ} :
    (∃ cfg q', drivenRun w (c.program out) T (.running (.init input), q) ω = some (cfg, q') ∧
      HaltedWith w l cfg) ↔
    ∃ y q' n, n + 1 ≤ T ∧ DrivenExec w ω c (.init input, q) (y, q') n ∧
      outputList y.mem (y.regs out) = l ∧ Fits w (y.regs out + l.length) := by
  refine ⟨fun ⟨cfg, q', hrun, hh⟩ => match cfg, hh with | .halted v d, hh => ?_,
    fun ⟨y, q', n, hn, he, ho, hf⟩ => ⟨_, q', he.drivenRun_program_of_le out hn, ho, hf⟩⟩
  obtain ⟨y, qm, n, hn, he, hrem⟩ :=
    drivenExec_of_halted (Program.Contains.self (c.program out)).append_left hrun
  obtain ⟨k, hk, hrem⟩ := step_halted
    (drivenStep_halt (s := ⟨0 + c.size, y⟩) (i := out) (by simp [Code.program])) hrem
  rcases show (y.regs out = v ∧ y = d) ∧ qm = q' by simpa using hrem with ⟨⟨rfl, rfl⟩, rfl⟩
  exact ⟨_, _, n, by omega, he, hh.1, hh.2⟩

/-- Halting with `HaltedWith w l` within some budget iff `DrivenExec` runs `c` to output `l`. -/
theorem exists_T_drivenRun_program_haltedWith_iff {input l : List ℕ} {q : ℕ} :
    (∃ T cfg q', drivenRun w (c.program out) T (.running (.init input), q) ω = some (cfg, q') ∧
      HaltedWith w l cfg) ↔
    ∃ y q' n, DrivenExec w ω c (.init input, q) (y, q') n ∧
      outputList y.mem (y.regs out) = l ∧ Fits w (y.regs out + l.length) := by
  simp only [haltedWith_iff]
  exact ⟨fun ⟨_, y, q', n, _, h⟩ => ⟨y, q', n, h⟩,
    fun ⟨y, q', n, h⟩ => ⟨n + 1, y, q', n, le_rfl, h⟩⟩

/-- `cslibProb` for `c.program out` equals the `coins` measure of `DrivenExec` within `T - 1`. -/
theorem cslibProb_program_eq_coins (w : ℕ) (c : Code .standard r) (out : Fin r) (input : List ℕ)
    (T pos : ℕ) (S : Set (List ℕ)) :
    cslibProb w (c.program out) input T S = WordRAM.coins {ω | ∃ y q' n, n + 1 ≤ T ∧
      DrivenExec w ω c (.init input, pos) (y, q') n ∧
      ∃ l ∈ S, outputList y.mem (y.regs out) = l ∧ Fits w (y.regs out + l.length)} := by
  rw [cslibProb_eq_coins w (c.program out) input T pos S]
  congr 1
  ext ω
  exact ⟨fun ⟨c', q', hr, l, hS, hh⟩ =>
      let ⟨y, q', n, hn, he, ho, hf⟩ := haltedWith_iff.1 ⟨c', q', hr, hh⟩
      ⟨y, q', n, hn, he, l, hS, ho, hf⟩,
    fun ⟨y, q', n, hn, he, l, hS, ho, hf⟩ =>
      ⟨_, q', he.drivenRun_program_of_le out hn, l, hS, ho, hf⟩⟩

/-- `⨆ T, cslibProb` for `c.program out` equals the `coins` measure of `DrivenExec`. -/
theorem iSup_cslibProb_program_eq_coins (w : ℕ) (c : Code .standard r) (out : Fin r)
    (input : List ℕ) (pos : ℕ) (S : Set (List ℕ)) :
    (⨆ T, cslibProb w (c.program out) input T S) = WordRAM.coins {ω | ∃ y q' n,
      DrivenExec w ω c (.init input, pos) (y, q') n ∧
      ∃ l ∈ S, outputList y.mem (y.regs out) = l ∧ Fits w (y.regs out + l.length)} := by
  rw [iSup_cslibProb_eq_coins w (c.program out) input pos S]
  congr 1
  ext ω
  exact ⟨fun ⟨T, c', q', hr, l, hS, hh⟩ =>
      let ⟨y, q', n, he, ho, hf⟩ := exists_T_drivenRun_program_haltedWith_iff.1 ⟨T, c', q', hr, hh⟩
      ⟨y, q', n, he, l, hS, ho, hf⟩,
    fun ⟨y, q', n, he, l, hS, ho, hf⟩ =>
      ⟨n + 1, _, q', he.drivenRun_program_of_le out le_rfl, l, hS, ho, hf⟩⟩

/-- At position `m * w`, sampling `[0, 2 ^ w' - 1]` with `w' ≤ w` reads word `m` of `subBits`. -/
theorem DrivenExec.rand_subBits {dst src : Fin r} {x : Data r} {w' m : ℕ}
    (hw : w' ≤ w) (hreg : x.regs src = 2 ^ w' - 1) :
    DrivenExec (B := B) w ω (.rand dst src) (x, m * w)
      (x.set dst (WordRAM.readWord (WordRAM.subBits w w' 0 ω) (m * w') w'), (m + 1) * w) 1 := by
  have hadd : x.regs src + 1 = 2 ^ w' := by rw [hreg, Nat.sub_add_cancel Nat.one_le_two_pow]
  have hdvd : x.regs src + 1 ∣ 2 ^ w := hadd ▸ Nat.pow_dvd_pow 2 hw
  have hfit : Fits w (x.regs src) := Nat.lt_of_succ_le (Nat.le_of_dvd (Nat.two_pow_pos w) hdvd)
  simpa [Nat.succ_mul, hadd, WordRAM.readWord_mod ω (m * w) hw,
    WordRAM.readWord_subBits ω w w' 0 m] using
    DrivenExec.rand (B := B) (dst := dst) hfit (rejIndex_eq_zero_of_dvd hdvd ω (m * w))

/-- Inversion lemma for `DrivenExec` of `.rand dst src` at `m * w` with `2 ^ w' - 1`. -/
theorem DrivenExec.inv_rand_subBits {dst src : Fin r} {x y : Data r} {q' n w' m : ℕ}
    (h : DrivenExec (B := B) w ω (.rand dst src) (x, m * w) (y, q') n)
    (hw : w' ≤ w) (hreg : x.regs src = 2 ^ w' - 1) :
    y = x.set dst (WordRAM.readWord (WordRAM.subBits w w' 0 ω) (m * w') w') ∧
      q' = (m + 1) * w ∧ n = 1 :=
  h.unique (DrivenExec.rand_subBits hw hreg)

end WordRAMCslib
