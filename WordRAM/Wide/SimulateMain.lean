module

public import WordRAM.Wide.SimulateCall

/-!
# The simulation of a guest statement: sequences, conditionals and loops

`SimOk k` is the statement of the simulation for guest runs of cost `k`: if the guest statement
`s` runs from `gst` to `gst'` with outcome `o` and cost `k`, on the guest bits
`wideBits w w' h D ω`, then the code `c.stmt s` runs on the host bits `ω` from the invariant of
`gst` to the invariant of `gst'`, with the matching outcome. It costs at most `KS * k` host steps
and uses at most `Sp * k` new cells.

The simulation `stmt_sim` (in `WordRAM/Wide/SimulateCallStmt.lean`) proves `SimOk k` for every
`k`, by strong induction on `k`. Each case is a lemma that takes `SimOk` for the smaller costs.
This file has the cases of a sequence (`sim_seq`), a conditional (`sim_cond`) and a loop
(`sim_loop`).
-/

@[expose] public section

open WordRAM.Sep

namespace WordRAM.Wide

/-- The guest program `Q` is compiled into `p`: each guest procedure `f` is at `c.base + f`, and
fits the frame. -/
def GuestOk (c : Cfg) (Q p : Program) : Prop :=
  ∀ f body, Q.procs[f]? = some body →
    p.procs[c.base + f]? = some (c.proc body) ∧ body.regBound ≤ c.R ∧
      c.R + 2 + stmtDepth body ≤ c.N

/-- The simulation for guest runs of cost `k`. -/
def SimOk (c : Cfg) (w w' : ℕ) (p Q : Program) (ω : ℕ → Bool) (A k : ℕ) : Prop :=
  ∀ (s : Stmt) (gst : State) (o : Outcome) (gst' : State),
    Runs w' Q (wideBits w w' c.h c.D ω) s gst o gst' k → WordsOk w' gst → w' ∣ gst.pos →
    s.regBound ≤ c.R → c.R + 2 + stmtDepth s ≤ c.N →
    ∀ F rt hp m : ℕ, F + c.N * c.L < 2 ^ w → rt ≠ 0 → hp ≠ 0 → hp + m < 2 ^ w →
      Sp c * k ≤ m →
      TriPos w p ω (simPre c w w' gst F rt hp m ((KS c A * k : ℕ) : ℤ)) (c.stmt s)
        (simPost c w w' o gst' F rt hp m (Sp c * k))

/-! ### Facts about guest runs -/

/-- The guest position stays a multiple of `w'`. -/
theorem Runs.pos_dvd {w : ℕ} {p : Program} {ω : ℕ → Bool} :
    ∀ {k : ℕ} {s : Stmt} {st : State} {o : Outcome} {st' : State},
      Runs w p ω s st o st' k → w ∣ st.pos → w ∣ st'.pos := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro s st o st' hrun hd
  cases s with
  | nop => obtain ⟨-, rfl, -⟩ := runs_nop_iff.mp hrun; exact hd
  | assign r e => obtain ⟨v, -, -, rfl, -⟩ := runs_assign_iff.mp hrun; exact hd
  | store a e => obtain ⟨x, v, -, -, -, rfl, -⟩ := runs_store_iff.mp hrun; exact hd
  | ret e => obtain ⟨v, -, -, rfl, -⟩ := runs_ret_iff.mp hrun; exact hd
  | rand r =>
    obtain ⟨-, rfl, -⟩ := runs_rand_iff.mp hrun
    exact Nat.dvd_add hd (dvd_refl w)
  | seq s t =>
    rcases runs_seq_iff.mp hrun with ⟨v, c₁, h₁, -, rfl⟩ | ⟨st₁, c₁, c₂, h₁, h₂, rfl⟩
    · exact ih c₁ (by wr_omega) h₁ hd
    · exact ih c₂ (by wr_omega) h₂ (ih c₁ (by wr_omega) h₁ hd)
  | cond e s t =>
    obtain ⟨v, c₁, -, h₁, rfl⟩ := runs_cond_iff.mp hrun
    exact ih c₁ (by wr_omega) h₁ hd
  | loop e b =>
    rcases runs_loop_iff.mp hrun with ⟨-, -, rfl, -⟩ | ⟨v, u, c₁, -, -, h₁, -, rfl⟩ |
      ⟨v, st₁, c₁, c₂, -, -, h₁, h₂, rfl⟩
    · exact hd
    · exact ih c₁ (by wr_omega) h₁ hd
    · exact ih c₂ (by wr_omega) h₂ (ih c₁ (by wr_omega) h₁ hd)
  | call r f args =>
    obtain ⟨vs, body, o₁, st₁, c₁, -, -, h₁, -, rfl, rfl⟩ := runs_call_iff.mp hrun
    have := ih c₁ (by wr_omega) h₁ hd
    exact this

/-- A loop costs at least its test. -/
theorem Runs.loop_cost {w : ℕ} {p : Program} {ω : ℕ → Bool} {e : Expr} {b : Stmt} {st : State}
    {o : Outcome} {st' : State} {k : ℕ} (h : Runs w p ω (.loop e b) st o st' k) :
    e.size + 1 ≤ k ∧ ∃ v, e.eval w st = some v := by
  rcases runs_loop_iff.mp h with ⟨he, -, -, rfl⟩ | ⟨v, u, c₁, he, -, -, -, rfl⟩ |
    ⟨v, st₁, c₁, c₂, he, -, -, -, rfl⟩
  · exact ⟨le_rfl, 0, he⟩
  · exact ⟨by wr_omega, v, he⟩
  · exact ⟨by wr_omega, v, he⟩

/-! ### Helpers on the pre and the post -/

theorem simPre_credits {c : Cfg} {w w' : ℕ} {gst : State} {F rt hp m : ℕ} (a b : ℕ) (n : ℕ)
    (ρ : Regs) : simPre c w w' gst F rt hp m ((a + b : ℕ) : ℤ) n ρ =
      simPre c w w' gst F rt hp m (a : ℤ) n ρ * $ (b : ℤ) := by
  simp only [simPre, credits_nat_add]; ac_rfl

theorem simPre_one {c : Cfg} {w w' : ℕ} {gst : State} {F rt hp m : ℕ} (a : ℕ) (n : ℕ)
    (ρ : Regs) : simPre c w w' gst F rt hp m ((1 + a : ℕ) : ℤ) n ρ =
      $ 1 * simPre c w w' gst F rt hp m (a : ℤ) n ρ := by
  simp only [simPre, credits_nat_add, Nat.cast_one]; ac_rfl

/-- More credits than needed. -/
theorem simPre_le {c : Cfg} {w w' : ℕ} {gst : State} {F rt hp m : ℕ} {a b : ℕ} (hab : b ≤ a)
    (n : ℕ) (ρ : Regs) : simPre c w w' gst F rt hp m (a : ℤ) n ρ ≤
      simPre c w w' gst F rt hp m (b : ℤ) n ρ * Assn.gc := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [simPre_credits]
  exact Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (by positivity))

/-- The post with a later start of the free cells, inside a larger bound. -/
theorem simPostR_mono {c : Cfg} {w' : ℕ} {o ho : Outcome} {gst' : State} {F rt hp m S hp₁ m₁ S₁ : ℕ}
    {ρ : Regs} (h1 : hp ≤ hp₁) (h2 : hp₁ + S₁ ≤ hp + S) (h3 : hp₁ + m₁ = hp + m) :
    simPostR c w' o gst' F rt hp₁ m₁ S₁ ho ρ ≤ simPostR c w' o gst' F rt hp m S ho ρ := by
  simp only [simPostR]
  sep_entail

theorem simPost_mono {c : Cfg} {w w' : ℕ} {o ho : Outcome} {gst' : State} {F rt hp m S hp₁ m₁ S₁ : ℕ}
    {n : ℕ} {ρ : Regs} (h1 : hp ≤ hp₁) (h2 : hp₁ + S₁ ≤ hp + S) (h3 : hp₁ + m₁ = hp + m) :
    simPost c w w' o gst' F rt hp₁ m₁ S₁ ho n ρ ≤ simPost c w w' o gst' F rt hp m S ho n ρ :=
  Assn.mul_le_mul_of_le le_rfl (simPostR_mono h1 h2 h3)

/-- The post of a return, at a normal end, is empty. -/
theorem simPost_ret_normal {c : Cfg} {w w' : ℕ} {v : ℕ} {gst' : State} {F rt hp m S n : ℕ}
    {ρ : Regs} : simPost c w w' (.returned v) gst' F rt hp m S .normal n ρ ≤ ⌜False⌝ * 1 := by
  simp only [simPost, simPostR, outRel]
  sep_entail

theorem simPost_normal_ret {c : Cfg} {w w' : ℕ} {u : ℕ} {gst' : State} {F rt hp m S n : ℕ}
    {ρ : Regs} : simPost c w w' .normal gst' F rt hp m S (.returned u) n ρ ≤ ⌜False⌝ * 1 := by
  simp only [simPost, simPostR, outRel]
  sep_entail

theorem false_le {X : Assn} : (⌜False⌝ * 1 : Assn) ≤ X :=
  Assn.pure_mul_le.mpr fun h => h.elim

/-- Open the post of a normal end, as the pre of the next statement. -/
theorem simPost_normal_le {c : Cfg} {w w' : ℕ} {gst₁ : State} {F rt hp m S : ℕ} {C : ℤ} {n : ℕ}
    {ρ : Regs} : simPost c w w' .normal gst₁ F rt hp m S .normal n ρ * $ C ≤
      ⨆ hp' : ℕ, ⌜hp ≤ hp' ∧ hp' ≤ hp + S⌝ * simPre c w w' gst₁ F rt hp' (hp + m - hp') C n ρ := by
  simp only [simPost, simPostR, simPre, outRel, retφ]
  sep_entail

/-! ### Sequence -/

theorem sim_seq {c : Cfg} {w w' : ℕ} {p Q : Program} {ω : ℕ → Bool} {A k : ℕ}
    (ih : ∀ k' < k, SimOk c w w' p Q ω A k') : ∀ (s t : Stmt) (gst : State) (o : Outcome)
      (gst' : State), Runs w' Q (wideBits w w' c.h c.D ω) (.seq s t) gst o gst' k →
      WordsOk w' gst → w' ∣ gst.pos → (Stmt.seq s t).regBound ≤ c.R →
      c.R + 2 + stmtDepth (.seq s t) ≤ c.N →
      ∀ F rt hp m : ℕ, F + c.N * c.L < 2 ^ w → rt ≠ 0 → hp ≠ 0 → hp + m < 2 ^ w →
        Sp c * k ≤ m →
        TriPos w p ω (simPre c w w' gst F rt hp m ((KS c A * k : ℕ) : ℤ)) (c.stmt (.seq s t))
          (simPost c w w' o gst' F rt hp m (Sp c * k)) := by
  intro s t gst o gst' hrun hgw hd hR hN F rt hp m hF hrt hhp hm hSm
  simp only [Stmt.regBound] at hR
  simp only [stmtDepth] at hN
  have hK : 1 ≤ KS c A := by simp only [KS]; wr_omega
  rcases runs_seq_iff.mp hrun with ⟨v, c₁, h₁, rfl, rfl⟩ | ⟨st₁, c₁, c₂, h₁, h₂, rfl⟩
  · -- the first part returns
    have hs := ih c₁ (by wr_omega) s gst _ gst' h₁ hgw hd (by wr_omega) (by wr_omega) F rt hp m hF hrt hhp
      hm (le_trans (Nat.mul_le_mul_left _ (by wr_omega)) hSm)
    refine (TriPos.seq hs (TriPos.mono_pre (TriPos.pure_pre (φ := False) (P := fun _ _ => 1)
      fun h => h.elim) fun n ρ => simPost_ret_normal) fun u n ρ => ?_).conseq (fun n ρ => ?_)
      fun o n ρ => Assn.le_mul_gc _
    · exact (simPost_mono le_rfl (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by wr_omega)) _)
        rfl).trans (Assn.le_mul_gc _)
    · refine le_trans (simPre_le (b := 1 + KS c A * c₁) (by rw [Nat.mul_add_one]; wr_omega) n ρ) ?_
      rw [simPre_one]
  · -- both parts run
    have hsp : Sp c * (c₁ + c₂ + 1) = Sp c * c₁ + Sp c * c₂ + Sp c := by ring
    have hk1 : Sp c * c₁ ≤ m := by wr_omega
    have hs := ih c₁ (by wr_omega) s gst .normal st₁ h₁ hgw hd (by wr_omega) (by wr_omega) F rt hp m hF hrt
      hhp hm hk1
    have hgw1 := (Runs.wordsOk h₁ hgw).1
    have hd1 := Runs.pos_dvd h₁ hd
    refine (TriPos.seq (hs.frame ($ ((KS c A * c₂ : ℕ) : ℤ))) ?_ ?_).conseq (fun n ρ => ?_)
      fun o n ρ => Assn.le_mul_gc _
    · refine (TriPos.exists_pre fun hp' => TriPos.pure_pre (φ := hp ≤ hp' ∧ hp' ≤ hp + Sp c * c₁)
        fun ⟨g1, g2⟩ => ?_).mono_pre fun n ρ => simPost_normal_le
      exact (ih c₂ (by wr_omega) t st₁ o gst' h₂ hgw1 hd1 (by wr_omega) (by wr_omega) F rt hp'
        (hp + m - hp') hF hrt (by wr_omega) (by wr_omega) (by wr_omega)).mono_post fun o' n ρ =>
          simPost_mono g1 (by wr_omega) (by wr_omega)
    · intro u n ρ
      simp only [simPost, simPostR, outRel]
      sep_entail
    · refine le_trans (simPre_le (b := 1 + KS c A * c₁ + KS c A * c₂) (by
        rw [Nat.mul_add_one, Nat.mul_add]; wr_omega) n ρ) ?_
      rw [simPre_credits, simPre_one, mul_assoc ($ 1)]

/-! ### Conditional -/

theorem sim_cond {c : Cfg} {w w' : ℕ} {p Q : Program} {ω : ℕ → Bool} {A k : ℕ}
    (hc : c.Ok w w' p A) (hk : c.OkPos w p) (ih : ∀ k' < k, SimOk c w w' p Q ω A k') :
    ∀ (e : Expr) (s t : Stmt) (gst : State) (o : Outcome)
      (gst' : State), Runs w' Q (wideBits w w' c.h c.D ω) (.cond e s t) gst o gst' k →
      WordsOk w' gst → w' ∣ gst.pos → (Stmt.cond e s t).regBound ≤ c.R →
      c.R + 2 + stmtDepth (.cond e s t) ≤ c.N →
      ∀ F rt hp m : ℕ, F + c.N * c.L < 2 ^ w → rt ≠ 0 → hp ≠ 0 → hp + m < 2 ^ w →
        Sp c * k ≤ m →
        TriPos w p ω (simPre c w w' gst F rt hp m ((KS c A * k : ℕ) : ℤ))
          (c.stmt (.cond e s t)) (simPost c w w' o gst' F rt hp m (Sp c * k)) := by
  intro e s t gst o gst' hrun hgw hd hR hN F rt hp m hF hrt hhp hm hSm
  simp only [Stmt.regBound] at hR
  simp only [stmtDepth] at hN
  obtain ⟨v, c₁, he, hbr, rfl⟩ := runs_cond_iff.mp hrun
  have hS1 : Sp c * c₁ ≤ Sp c * (e.size + c₁ + 1) := Nat.mul_le_mul_left _ (by wr_omega)
  have hT := test_pos (ω := ω) hc hk hgw he (by wr_omega) (by wr_omega) hF (rt := rt) (hp := hp) (m := m)
    (n₀ := hostPos c w w' gst.pos) (φ := fun _ => True) (KS c A * c₁ + 2)
  -- the pre of a branch
  have hbranch : ∀ ρ₀ : Regs, ρ₀ 0 = F → ρ₀ 1 = hp → ρ₀ 2 = rt → ∀ n ρ,
      ⌜ρ = ρ₀⌝ * $ (((KS c A * c₁ + 2 : ℕ) : ℤ) - ((Expr.reg 3).size + 1)) *
        (⌜n = hostPos c w w' gst.pos⌝ * simInv c w' gst F rt hp m fun _ => True) ≤
      simPre c w w' gst F rt hp m ((KS c A * c₁ : ℕ) : ℤ) n ρ := by
    intro ρ₀ h0 h1 h2 n ρ
    rw [show ((KS c A * c₁ + 2 : ℕ) : ℤ) - ((Expr.reg 3).size + 1) = ((KS c A * c₁ : ℕ) : ℤ) by
      simp only [Expr.size]; push_cast; ring]
    simp only [simPre]
    sep_entail
  refine (TriPos.seq_normal hT ?_).conseq (fun n ρ => ?_) fun o n ρ => Assn.le_mul_gc _
  · refine TriPos.of_std_family fun ρ₀ n₁ ⟨h0, h1, h2, hn, h3⟩ => ?_
    subst hn
    refine (TriPos.cond (ρ := ρ₀) (c := ((KS c A * c₁ + 2 : ℕ) : ℤ))
      (H := fun n => ⌜n = hostPos c w w' gst.pos⌝ * simInv c w' gst F rt hp m fun _ => True)
      (e := .reg 3) (v := ρ₀ 3) (fun n => EvalsTo.reg 3) (fun hv => ?_) (fun hv => ?_)).mono_pre
      fun n ρ => le_of_eq ?_
    · have hv' : v ≠ 0 := fun h => hv (h3.mpr h)
      rw [ite_eq_right hv'] at hbr
      exact ((ih c₁ (by wr_omega) s gst o gst' hbr hgw hd (by wr_omega) (by wr_omega) F rt hp m hF hrt hhp
        hm (hS1.trans hSm)).mono_post fun o n ρ => simPost_mono le_rfl (by wr_omega) rfl).mono_pre
        (hbranch ρ₀ h0 h1 h2)
    · have hv' : v = 0 := h3.mp hv
      rw [ite_eq_left hv'] at hbr
      exact ((ih c₁ (by wr_omega) t gst o gst' hbr hgw hd (by wr_omega) (by wr_omega) F rt hp m hF hrt hhp
        hm (hS1.trans hSm)).mono_post fun o n ρ => simPost_mono le_rfl (by wr_omega) rfl).mono_pre
        (hbranch ρ₀ h0 h1 h2)
    · simp only [stdPre]; rw [Assn.pure_and]; ac_rfl
  · have h1 := Nat.mul_le_mul_right e.size (KE_le_KS c A)
    have h2 : A + 11 ≤ KS c A := by simp only [KS, KE]; wr_omega
    refine le_trans (simPre_le (b := 1 + (KE c A * e.size + A + 8 + (KS c A * c₁ + 2))) (by
      rw [show KS c A * (e.size + c₁ + 1) = KS c A * e.size + KS c A * c₁ + KS c A by ring]
      wr_omega) n ρ) ?_
    rw [simPre_one]
    exact le_rfl

/-! ### Loop -/

/-- A state of the host loop: the guest state at the test, the cost of the rest of the guest
loop, and the heap pointer. -/
structure LoopSt where
  g : State
  k : ℕ
  hp : ℕ

theorem credits_neg_eq {e : Expr} {X : ℕ} (h : e.size + 1 ≤ X) :
    ($ (-(e.size + 1 : ℤ)) * $ (X : ℤ) : Assn) = $ ((X - (e.size + 1) : ℕ) : ℤ) := by
  rw [Assn.credits_mul_credits]; congr 1; wr_omega

theorem credits_neg_le_gc {e : Expr} {X : ℕ} (h : e.size + 1 ≤ X) (Y : Assn) :
    ($ (-(e.size + 1 : ℤ)) * ($ (X : ℤ) * Y) : Assn) ≤ Y * Assn.gc := by
  rw [← mul_assoc, credits_neg_eq h]
  exact le_trans (Assn.mul_le_mul_of_le (Assn.credits_le_gc (by positivity)) le_rfl)
    (le_of_eq (mul_comm _ _))

theorem sim_loop {c : Cfg} {w w' : ℕ} {p Q : Program} {ω : ℕ → Bool} {A k : ℕ}
    (hc : c.Ok w w' p A) (hk : c.OkPos w p) (ih : ∀ k' < k, SimOk c w w' p Q ω A k') :
    ∀ (e : Expr) (b : Stmt) (gst : State) (o : Outcome)
      (gst' : State), Runs w' Q (wideBits w w' c.h c.D ω) (.loop e b) gst o gst' k →
      WordsOk w' gst → w' ∣ gst.pos → (Stmt.loop e b).regBound ≤ c.R →
      c.R + 2 + stmtDepth (.loop e b) ≤ c.N →
      ∀ F rt hp m : ℕ, F + c.N * c.L < 2 ^ w → rt ≠ 0 → hp ≠ 0 → hp + m < 2 ^ w →
        Sp c * k ≤ m →
        TriPos w p ω (simPre c w w' gst F rt hp m ((KS c A * k : ℕ) : ℤ))
          (c.stmt (.loop e b)) (simPost c w w' o gst' F rt hp m (Sp c * k)) := by
  intro e b gst o gst' hrun hgw hd hR hN F rt hp m hF hrt hhp hm hSm
  simp only [Stmt.regBound] at hR
  simp only [stmtDepth] at hN
  wr_set T : ℕ := KE c A * e.size + A + 8 with hT
  have hKT : ∀ j, e.size + 1 ≤ j → T + 4 ≤ KS c A * j := fun j hj => by
    have h1 := Nat.mul_le_mul_right e.size (KE_le_KS c A)
    have h2 : A + 12 ≤ KS c A := by simp only [KS, KE]; wr_omega
    have : KS c A * (e.size + 1) ≤ KS c A * j := Nat.mul_le_mul_left _ hj
    rw [Nat.mul_add_one] at this; wr_omega
  -- the states of the loop, and the invariant
  let α := {a : LoopSt // Runs w' Q (wideBits w w' c.h c.D ω) (.loop e b) a.g o gst' a.k ∧
    WordsOk w' a.g ∧ w' ∣ a.g.pos ∧ a.k ≤ k ∧ hp ≤ a.hp ∧ a.hp + Sp c * a.k ≤ hp + Sp c * k}
  let I : α → ℕ → Regs → Assn := fun a n ρ =>
    ⌜ρ 0 = F ∧ ρ 1 = a.1.hp ∧ ρ 2 = rt ∧ n = hostPos c w w' a.1.g.pos ∧
      ∃ v, e.eval w' a.1.g = some v ∧ (ρ 3 = 0 ↔ v = 0)⌝ *
    $ ((KS c A * a.1.k - (T + 1) : ℕ) : ℤ) *
    simInv c w' a.1.g F rt a.1.hp (hp + m - a.1.hp) fun _ => True
  have hloop : TriPos w p ω (fun n ρ => ⨆ a, I a n ρ)
      (.loop (.reg 3) (.seq (c.stmt b) (c.testE e)))
      (simPost c w w' o gst' F rt hp m (Sp c * k)) := by
    refine TriPos.loop (fun a : α => a.1.k) I ?_
    rintro ⟨⟨ga, ka, hpa⟩, harun, hagw, had, hak, hhpa, hspa⟩ n ρ
    dsimp only at harun hagw had hak hhpa hspa
    have hka := (Runs.loop_cost harun).1
    have hXa := hKT ka hka
    refine ⟨ρ 3, EvalsTo.reg 3, fun hv => ?_, fun hv => ?_⟩
    · -- the test is zero: the guest loop ends here
      simp only [I, mul_assoc]
      refine le_trans (le_of_eq (mul_left_comm _ _ _)) ?_
      refine Assn.pure_mul_le.mpr fun ⟨h0, h1, h2, hn, v₀, he₀, h3⟩ => ?_
      have hv₀ : v₀ = 0 := h3.mp hv
      subst hv₀
      rcases runs_loop_iff.mp harun with ⟨-, rfl, rfl, -⟩ | ⟨v', u, c₁, he', hv', -⟩ |
        ⟨v', st₁, c₁, c₂, he', hv', -⟩
      · have hb : hpa ≤ hp + Sp c * k := le_trans (Nat.le_add_right _ _) hspa
        simp only [simPost, simPostR]
        refine le_trans (credits_neg_le_gc (by simp only [Expr.size]; wr_omega) _)
          (Assn.mul_le_mul_of_le (Assn.le_pure_mul hn (Assn.le_iSup_of hpa (Assn.le_pure_mul
            ⟨hhpa, hb, h0, h2, h1⟩ le_rfl))) le_rfl)
      · rw [he₀] at he'; cases he'; exact absurd rfl hv'
      · rw [he₀] at he'; cases he'; exact absurd rfl hv'
    · -- the test is not zero: run the body, then the test
      have hsize : (Expr.reg 3).size + 1 = 2 := by simp only [Expr.size]
      have hm' : hpa ≤ hp + m := by wr_omega
      refine (TriPos.pure_pre (φ := ρ 0 = F ∧ ρ 1 = hpa ∧ ρ 2 = rt ∧ n = hostPos c w w' ga.pos ∧
        ∃ v, Expr.eval w' ga e = some v ∧ (ρ 3 = 0 ↔ v = 0))
        (P := simPre c w w' ga F rt hpa (hp + m - hpa) ((KS c A * ka - (T + 1) - 2 : ℕ) : ℤ))
        fun ⟨h0, h1, h2, hn, v₀, he₀, h3⟩ => ?_).mono_pre fun n' ρ' => ?_
      · have hv₀ : v₀ ≠ 0 := fun h => hv (h3.mpr h)
        have hhpa0 : hpa ≠ 0 := by wr_omega
        rcases runs_loop_iff.mp harun with ⟨he', -⟩ | ⟨v', u, c₁, he', hv', h₁, rfl, hk1⟩ |
          ⟨v', st₁, c₁, c₂, he', hv', h₁, h₂, hk1⟩
        · rw [he₀] at he'; cases he'; exact absurd rfl hv₀
        · -- the body returns
          have hS1 : Sp c * c₁ ≤ Sp c * ka := Nat.mul_le_mul_left _ (by wr_omega)
          have hs := ih c₁ (by wr_omega) b ga _ gst' h₁ hagw had (by wr_omega) (by wr_omega) F rt hpa
            (hp + m - hpa) hF hrt hhpa0 (by wr_omega) (by wr_omega)
          refine (TriPos.seq hs (TriPos.mono_pre (TriPos.pure_pre (φ := False)
            (P := fun _ _ => 1) fun h => h.elim) fun n ρ => simPost_ret_normal)
            fun u' n ρ => ?_).conseq (fun n ρ => ?_) fun o n ρ => Assn.le_mul_gc _
          · exact (simPost_mono hhpa (by wr_omega) (by wr_omega)).trans (Assn.le_mul_gc _)
          · have : KS c A * ka = KS c A * (e.size + 1) + KS c A * c₁ := by rw [hk1]; ring
            have := hKT (e.size + 1) le_rfl
            refine le_trans (simPre_le (b := 1 + KS c A * c₁) (by wr_omega) n ρ) ?_
            rw [simPre_one]
        · -- the body ends normally, then the test runs again
          obtain ⟨hk2, v₁, he₁⟩ := Runs.loop_cost h₂
          have hS1 : Sp c * c₁ + Sp c * c₂ ≤ Sp c * ka := by
            rw [hk1, show Sp c * (e.size + c₁ + c₂ + 1) = Sp c * c₁ + Sp c * c₂ + Sp c * (e.size + 1)
              by ring]
            wr_omega
          have hs := ih c₁ (by wr_omega) b ga _ st₁ h₁ hagw had (by wr_omega) (by wr_omega) F rt hpa
            (hp + m - hpa) hF hrt hhpa0 (by wr_omega) (by wr_omega)
          have hgw1 := (Runs.wordsOk h₁ hagw).1
          have hd1 := Runs.pos_dvd h₁ had
          have hY := hKT c₂ hk2
          wr_set Y := KS c A * c₂ - (T + 1) with hYdef
          refine (TriPos.seq (hs.frame ($ ((T + Y : ℕ) : ℤ))) ?_ ?_).conseq (fun n ρ => ?_)
            fun o n ρ => Assn.le_mul_gc _
          · refine (TriPos.exists_pre fun hp' => TriPos.pure_pre
              (φ := hpa ≤ hp' ∧ hp' ≤ hpa + Sp c * c₁) fun ⟨g1, g2⟩ => ?_).mono_pre
              fun n ρ => simPost_normal_le
            rw [show hpa + (hp + m - hpa) - hp' = hp + m - hp' by wr_omega]
            refine ((test_pos (ω := ω) hc hk hgw1 he₁ (by wr_omega) (by wr_omega) hF (rt := rt)
              (hp := hp') (m := hp + m - hp') (n₀ := hostPos c w w' st₁.pos)
              (φ := fun _ => True) Y).mono_pre fun n ρ => le_rfl).mono_post fun o n ρ => ?_
            cases o with
            | normal =>
              simp only [outPos]
              refine Assn.pure_mul_le.mpr fun _ => ?_
              refine Assn.le_iSup_of ⟨⟨st₁, c₂, hp'⟩, h₂, hgw1, hd1, show c₂ ≤ k by wr_omega,
                show hp ≤ hp' by wr_omega, show hp' + Sp c * c₂ ≤ hp + Sp c * k by wr_omega⟩ ?_
              refine Assn.le_pure_mul (show c₂ < ka by wr_omega) ?_
              simp only [I, mul_assoc]
              exact Assn.pure_mul_le.mpr fun hh => Assn.le_pure_mul
                (φ := ρ 0 = F ∧ ρ 1 = hp' ∧ ρ 2 = rt ∧ n = hostPos c w w' st₁.pos ∧
                  ∃ v, Expr.eval w' st₁ e = some v ∧ (ρ 3 = 0 ↔ v = 0))
                ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1, v₁, he₁, hh.2.2.2.2⟩ le_rfl
            | returned u => sep_entail
          · intro u n ρ
            simp only [simPost, simPostR, outRel]
            sep_entail
          · have : KS c A * ka = KS c A * (e.size + 1) + KS c A * c₁ + KS c A * c₂ := by
              rw [hk1]; ring
            have := hKT (e.size + 1) le_rfl
            refine le_trans (simPre_le (b := 1 + KS c A * c₁ + (T + Y)) (by wr_omega) n ρ) ?_
            rw [simPre_credits, simPre_one, mul_assoc ($ 1)]
      · rw [mul_assoc]
        refine Assn.pure_mul_le.mpr fun ⟨hρ, hn'⟩ => ?_
        rw [hρ, hn']
        simp only [I, simPre, mul_assoc]
        refine le_trans (le_of_eq (mul_left_comm _ _ _)) ?_
        refine Assn.pure_mul_le.mpr fun hh => Assn.le_pure_mul hh ?_
        rw [← mul_assoc, credits_neg_eq (by wr_omega), hsize]
        exact Assn.le_pure_mul ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1⟩ le_rfl
  obtain ⟨-, v, he⟩ := Runs.loop_cost hrun
  have hk0 := hKT k (Runs.loop_cost hrun).1
  have hTst := test_pos (ω := ω) hc hk hgw he (by wr_omega) (by wr_omega) hF (rt := rt) (hp := hp)
    (m := m) (n₀ := hostPos c w w' gst.pos) (φ := fun _ => True) (KS c A * k - (T + 1))
  refine (TriPos.seq_normal hTst (hloop.mono_pre fun n ρ => ?_)).conseq (fun n ρ => ?_)
    fun o n ρ => Assn.le_mul_gc _
  · refine Assn.le_iSup_of ⟨⟨gst, k, hp⟩, hrun, hgw, hd, le_rfl, le_rfl, le_rfl⟩ ?_
    simp only [I, Nat.add_sub_cancel_left, mul_assoc]
    exact Assn.pure_mul_le.mpr fun hh => Assn.le_pure_mul
      (φ := ρ 0 = F ∧ ρ 1 = hp ∧ ρ 2 = rt ∧ n = hostPos c w w' gst.pos ∧
        ∃ v, Expr.eval w' gst e = some v ∧ (ρ 3 = 0 ↔ v = 0))
      ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1, v, he, hh.2.2.2.2⟩ le_rfl
  · refine le_trans (simPre_le (b := 1 + (KE c A * e.size + A + 8 + (KS c A * k - (T + 1))))
      (by wr_omega) n ρ) ?_
    rw [simPre_one]
    exact le_rfl

end WordRAM.Wide
