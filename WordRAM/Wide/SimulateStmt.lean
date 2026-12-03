module

public import WordRAM.Wide.SimulateRand

/-!
# The invariant of the simulation, and the simple statements

The host runs the code of a guest statement in a state that holds the guest state (`simInv`):
the frame at `F` holds the guest registers below `R`, the trie at `rt` holds the guest memory,
and the cells from `hp` on are free. Host registers `0`, `1`, `2` hold `F`, `hp` and `rt`, and the
host position is `hostPos` of the guest position.

This file proves the code of `assign`, `store`, `rand`, `ret` and the test of a condition. The
induction over the guest run is `stmt_sim` in `WordRAM/Wide/SimulateCallStmt.lean`: its cases for
the sequence, the conditional and the loop are in `WordRAM/Wide/SimulateMain.lean`, and the case
of a call is in `SimulateCallStmt.lean` itself. This file and the other `Simulate*.lean` files are
steps of the proof of `wide_runsTo`; a user of the main theorem does not need them.

**Costs.** A guest step costs at most `KS = KE + 50 * D + 40 * L + 100` host steps, and uses at
most `Sp = N * L + D * (L + 2 ^ h)` new cells (a frame, or the nodes of one write).
-/

@[expose] public section

open WordRAM.Sep

namespace WordRAM.Wide

/-! ### The host procedures keep the position -/

/-- The host procedures that the compiled code calls. -/
def Cfg.hostSet (c : Cfg) : Set ℕ :=
  {f | f = c.cp ∨ f = c.fl ∨ f = c.rd ∨ f = c.wr ∨ f = c.test ∨ ∃ op, f = c.ops op}

/-- The host procedures read no random bits. -/
structure Cfg.OkPos (c : Cfg) (w : ℕ) (p : Program) : Prop where
  cp : KeepsPos w p c.cp
  fl : KeepsPos w p c.fl
  rd : KeepsPos w p c.rd
  wr : KeepsPos w p c.wr
  test : KeepsPos w p c.test
  ops : ∀ op, KeepsPos w p (c.ops op)

theorem Cfg.OkPos.keeps {c : Cfg} {w : ℕ} {p : Program} (hk : c.OkPos w p) :
    ∀ f ∈ c.hostSet, KeepsPos w p f := by
  rintro f (rfl | rfl | rfl | rfl | rfl | ⟨op, rfl⟩)
  exacts [hk.cp, hk.fl, hk.rd, hk.wr, hk.test, hk.ops op]

theorem expr_noRand (c : Cfg) : ∀ (e : Expr) (dst tmp : ℕ), (c.expr dst tmp e).NoRand := by
  intro e
  induction e with
  | const k => intro dst tmp; exact storesAt_noRand _ _ _ _
  | reg r => intro dst tmp; trivial
  | load a ih => intro dst tmp; exact ⟨ih _ _, trivial⟩
  | bin op a b iha ihb => intro dst tmp; exact ⟨iha _ _, ihb _ _, trivial⟩

theorem callsIn_mono {S T : Set ℕ} (hST : S ⊆ T) : ∀ s : Stmt, s.CallsIn S → s.CallsIn T := by
  intro s
  induction s with
  | call r f args => exact fun h => hST h
  | seq s t ihs iht => exact fun h => ⟨ihs h.1, iht h.2⟩
  | cond e s t ihs iht => exact fun h => ⟨ihs h.1, iht h.2⟩
  | loop e b ih => exact fun h => ih h
  | _ => exact fun _ => trivial

theorem expr_callsIn (c : Cfg) : ∀ (e : Expr) (dst tmp : ℕ), (c.expr dst tmp e).CallsIn c.hostSet := by
  intro e
  induction e with
  | const k => intro dst tmp; exact callsIn_mono (Set.empty_subset _) _ (storesAt_callsIn _ _ _ _)
  | reg r => intro dst tmp; exact Or.inl rfl
  | load a ih => intro dst tmp; exact ⟨ih _ _, Or.inr (Or.inr (Or.inl rfl))⟩
  | bin op a b iha ihb =>
    intro dst tmp
    exact ⟨iha _ _, ihb _ _, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨op, rfl⟩))))⟩

/-! ### The invariant -/

/-- The host position for the guest position `q`: guest word `k` is host words `k * D, …`. -/
def hostPos (c : Cfg) (w w' q : ℕ) : ℕ := q / w' * (c.D * w)

/-- The guest state `gst` in the host: the frame at `F`, the trie at `rt`, `m` free cells at
`hp`. Slot `R` satisfies `φ`. -/
def simInv (c : Cfg) (w' : ℕ) (gst : State) (F rt hp m : ℕ) (φ : ℕ → Prop) : Assn :=
  ⨆ (vals : ℕ → ℕ) (g : ℕ → ℕ), ⌜(∀ i < c.R, vals i = gst.regs i) ∧ (∀ i < c.N, vals i < 2 ^ w') ∧
    (∀ a < 2 ^ w', g a = gst.mem a) ∧ φ (vals c.R)⌝ *
    (wides c.L c.h F c.N vals * trie c.L c.h c.D rt g * Assn.free hp m)

/-- How the host outcome matches the guest outcome: both normal, with `hp'` in register `1`; or
both a return, the host one with `hp'`. -/
def outRel (o ho : Outcome) (ρ : Regs) (hp' : ℕ) : Prop :=
  match o, ho with
  | .normal, .normal => ρ 1 = hp'
  | .returned _, .returned u => u = hp'
  | _, _ => False

/-- What slot `R` holds at the end: anything on a normal end, the value on a return. -/
def retφ : Outcome → ℕ → Prop
  | .normal => fun _ => True
  | .returned v => fun x => x = v

/-- The pre of the simulation, with `C` credits. -/
def simPre (c : Cfg) (w w' : ℕ) (gst : State) (F rt hp m : ℕ) (C : ℤ) : ℕ → Regs → Assn :=
  fun n ρ => ⌜ρ 0 = F ∧ ρ 1 = hp ∧ ρ 2 = rt ∧ n = hostPos c w w' gst.pos⌝ * $ C *
    simInv c w' gst F rt hp m fun _ => True

/-- The post of the simulation without the position: at most `S` new cells. -/
def simPostR (c : Cfg) (w' : ℕ) (o : Outcome) (gst' : State) (F rt hp m S : ℕ) :
    Outcome → Regs → Assn :=
  fun ho ρ => ⨆ hp' : ℕ, ⌜hp ≤ hp' ∧ hp' ≤ hp + S ∧ ρ 0 = F ∧ ρ 2 = rt ∧ outRel o ho ρ hp'⌝ *
    simInv c w' gst' F rt hp' (hp + m - hp') (retφ o)

/-- The post of the simulation. -/
def simPost (c : Cfg) (w w' : ℕ) (o : Outcome) (gst' : State) (F rt hp m S : ℕ) :
    Outcome → ℕ → Regs → Assn :=
  fun ho n ρ => ⌜n = hostPos c w w' gst'.pos⌝ * simPostR c w' o gst' F rt hp m S ho ρ

/-- The cost of one guest step. -/
def KS (c : Cfg) (A : ℕ) : ℕ := KE c A + 50 * c.D + 40 * c.L + 100

/-- The new cells of one guest step. -/
def Sp (c : Cfg) : ℕ := c.N * c.L + c.D * (c.L + 2 ^ c.h)

theorem KE_le_KS (c : Cfg) (A : ℕ) : KE c A ≤ KS c A := by simp only [KS]; wr_omega

theorem mul_add_le {K E n d : ℕ} (hE : E ≤ K) (hd : d ≤ K) : E * n + d ≤ K * (n + 1) := by
  rw [Nat.mul_add_one]; exact Nat.add_le_add (Nat.mul_le_mul_right _ hE) hd

/-! ### Lifting a `Tri` -/

/-- A statement that keeps the position and the guest position: it is enough to prove a `Tri` for
each start. -/
theorem sim_of_tri {c : Cfg} {w w' : ℕ} {p : Program} {ω : ℕ → Bool} {s : Stmt}
    (hk : KeepsPosS w p s) {gst gst' : State} {o : Outcome} {F rt hp m S : ℕ} {C : ℤ}
    (hpos : gst'.pos = gst.pos)
    (ht : ∀ ρ₀ : Regs, ρ₀ 0 = F → ρ₀ 1 = hp → ρ₀ 2 = rt →
      Tri w p (fun ρ => ⌜ρ = ρ₀⌝ * ($ C * simInv c w' gst F rt hp m fun _ => True)) s
        (simPostR c w' o gst' F rt hp m S)) :
    TriPos w p ω (simPre c w w' gst F rt hp m C) s (simPost c w w' o gst' F rt hp m S) := by
  refine TriPos.of_start fun n₀ ρ₀ _ => ?_
  have h : ρ₀ 0 = F ∧ ρ₀ 1 = hp ∧ ρ₀ 2 = rt ∧ n₀ = hostPos c w w' gst.pos →
      TriPos w p ω (fun n ρ => ⌜n = n₀⌝ * (⌜ρ = ρ₀⌝ * ($ C * simInv c w' gst F rt hp m
        fun _ => True))) s (simPost c w w' o gst' F rt hp m S) := fun hφ =>
    (TriPos.of_tri (ω := ω) (ht ρ₀ hφ.1 hφ.2.1 hφ.2.2.1) hk n₀).mono_post fun o' n ρ =>
      le_of_eq (by simp only [simPost]; rw [hpos, ← hφ.2.2.2])
  refine (TriPos.pure_pre h).mono_pre fun n ρ => ?_
  simp only [simPre]
  sep_entail

/-- Open the invariant in the pre of a `Tri`. -/
theorem tri_simInv {w w' : ℕ} {p : Program} {s : Stmt} {c : Cfg} {gst : State}
    {F rt hp m : ℕ} {φ : ℕ → Prop} {ρ₀ : Regs} {C : ℤ} {Q : Outcome → Regs → Assn}
    (ht : ∀ vals g, (∀ i < c.R, vals i = gst.regs i) → (∀ i < c.N, vals i < 2 ^ w') →
      (∀ a < 2 ^ w', g a = gst.mem a) → φ (vals c.R) →
      Tri w p (fun ρ => ⌜∀ r, r ≠ 3 → ρ r = ρ₀ r⌝ * ($ C *
        (wides c.L c.h F c.N vals * trie c.L c.h c.D rt g * Assn.free hp m))) s Q) :
    Tri w p (fun ρ => ⌜ρ = ρ₀⌝ * ($ C * simInv c w' gst F rt hp m φ)) s Q := by
  refine (Tri.exists_pre fun vals => Tri.exists_pre fun g =>
    Tri.pure_pre (φ := (∀ i < c.R, vals i = gst.regs i) ∧ (∀ i < c.N, vals i < 2 ^ w') ∧
      (∀ a < 2 ^ w', g a = gst.mem a) ∧ φ (vals c.R)) fun hh => ht vals g hh.1 hh.2.1 hh.2.2.1 hh.2.2.2).mono_pre fun ρ => ?_
  simp only [simInv]
  sep_entail

/-- Close the invariant in a post. -/
theorem le_simPostR {c : Cfg} {w' : ℕ} {o ho : Outcome} {gst' : State} {F rt hp m S hp' : ℕ}
    {ρ : Regs} {X : Assn} (vals g : ℕ → ℕ) (h1 : hp ≤ hp') (h2 : hp' ≤ hp + S) (h3 : ρ 0 = F)
    (h4 : ρ 2 = rt) (h5 : outRel o ho ρ hp') (h6 : ∀ i < c.R, vals i = gst'.regs i)
    (h7 : ∀ i < c.N, vals i < 2 ^ w') (h8 : ∀ a < 2 ^ w', g a = gst'.mem a)
    (h9 : retφ o (vals c.R))
    (hX : X ≤ wides c.L c.h F c.N vals * trie c.L c.h c.D rt g * Assn.free hp' (hp + m - hp') *
      Assn.gc) :
    X ≤ simPostR c w' o gst' F rt hp m S ho ρ * Assn.gc := by
  refine le_trans hX (Assn.mul_le_mul_of_le ?_ le_rfl)
  exact Assn.le_iSup_of hp' (Assn.le_pure_mul ⟨h1, h2, h3, h4, h5⟩
    (Assn.le_iSup_of vals (Assn.le_iSup_of g (Assn.le_pure_mul ⟨h6, h7, h8, h9⟩ le_rfl))))

/-! ### Copying a slot -/

/-- `copyS fr s fr' s'` copies the `L` cells of slot `s` of the frame in register `fr` over slot
`s'` of the frame in register `fr'`. -/
theorem copyS_triR {c : Cfg} {w w' : ℕ} {p : Program} {A : ℕ} (hc : c.Ok w w' p A) {ρ₀ : Regs}
    {fr s fr' s' : ℕ} (hfr : fr ≠ 3) (hfr' : fr' ≠ 3) {xs ys : List ℕ} (hx : xs.length = c.L)
    (hy : ys.length = c.L) (h1 : s * c.L < 2 ^ w) (h2 : ρ₀ fr + s * c.L < 2 ^ w)
    (h3 : s' * c.L < 2 ^ w) (h4 : ρ₀ fr' + s' * c.L < 2 ^ w) (hL : c.L < 2 ^ w) (Fr : Assn) :
    TriR w p ρ₀ ($ ((17 * c.L + 18 : ℕ) : ℤ) *
        (Assn.list (ρ₀ fr + s * c.L) xs * Assn.list (ρ₀ fr' + s' * c.L) ys * Fr))
      (c.copyS fr s fr' s')
      (Assn.list (ρ₀ fr + s * c.L) xs * Assn.list (ρ₀ fr' + s' * c.L) xs * Fr) := by
  have hw1 : 1 < 2 ^ w := by
    have := hc.h_lt; exact Nat.one_lt_two_pow (by wr_omega)
  have hcall := TriR.call (ρ₀ := ρ₀) (args := [c.slot fr s, c.slot fr' s', .const c.L])
    (x := (xs, ys)) (vs := [ρ₀ fr + s * c.L, ρ₀ fr' + s' * c.L, c.L])
    (H := $ ((17 * xs.length + 10 : ℕ) : ℤ) *
      (Assn.list (ρ₀ fr + s * c.L) xs * Assn.list (ρ₀ fr' + s' * c.L) ys * Fr))
    (Fr := Fr) (Q := Assn.list (ρ₀ fr + s * c.L) xs * Assn.list (ρ₀ fr' + s' * c.L) xs * Fr)
    hc.hcp
    (fun ρ hρ => EvalsArgs.cons (evalsTo_slot c (hρ fr hfr) h1 h2)
      (EvalsArgs.cons (evalsTo_slot c (hρ fr' hfr') h3 h4)
        (EvalsArgs.cons (EvalsTo.const hL) EvalsArgs.nil))) ?_ ?_
  · refine hcall.conseq ?_ (Assn.le_mul_gc _)
    rw [hx]
    exact credits_le_gc_mul2 (by simp only [argsSize, Cfg.slot, Expr.size]; wr_omega) (le_of_eq' rfl)
  · simp only [Spec.withCost, WordRAM.Std.copySpec]
    rw [hx]
    sep_entail
  · intro v'
    simp only [WordRAM.Std.copySpec]
    sep_entail

/-! ### Assignment -/

theorem slot_bounds {c : Cfg} {w F : ℕ} (hF : F + c.N * c.L < 2 ^ w) {s : ℕ} (hs : s < c.N) :
    s * c.L < 2 ^ w ∧ F + s * c.L < 2 ^ w ∧ F + s * c.L + c.L ≤ F + c.N * c.L := by
  have : s * c.L + c.L ≤ c.N * c.L := by rw [← Nat.add_one_mul]; exact Nat.mul_le_mul_right _ hs
  wr_omega

theorem L_lt {c : Cfg} {w F : ℕ} (hF : F + c.N * c.L < 2 ^ w) (hN : 0 < c.N) : c.L < 2 ^ w := by
  have : c.L ≤ c.N * c.L := Nat.le_mul_of_pos_left _ hN
  wr_omega

theorem update_facts {c : Cfg} {w' : ℕ} {vals : ℕ → ℕ} {regs : ℕ → ℕ} {r v : ℕ}
    (hregs : ∀ i < c.R, vals i = regs i) (hb : ∀ i < c.N, vals i < 2 ^ w') (hv : v < 2 ^ w') :
    (∀ i < c.R, Function.update vals r v i = Function.update regs r v i) ∧
      ∀ i < c.N, Function.update vals r v i < 2 ^ w' := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · by_cases hir : i = r
    · subst hir; simp
    · rw [Function.update_of_ne hir, Function.update_of_ne hir]; exact hregs i hi
  · by_cases hir : i = r
    · subst hir; simpa
    · rw [Function.update_of_ne hir]; exact hb i hi

/-- **Assignment.** -/
theorem sim_assign {c : Cfg} {w w' : ℕ} {p : Program} {ω : ℕ → Bool} {A : ℕ}
    (hc : c.Ok w w' p A) (hk : c.OkPos w p) {gst : State} (hgw : WordsOk w' gst) {r : ℕ}
    {e : Expr} {v : ℕ} (he : e.eval w' gst = some v) (hR : (Stmt.assign r e).regBound ≤ c.R)
    (hN : c.R + 2 + stmtDepth (.assign r e) ≤ c.N) {F rt hp m S : ℕ}
    (hF : F + c.N * c.L < 2 ^ w) :
    TriPos w p ω (simPre c w w' gst F rt hp m ((KS c A * (e.size + 1) : ℕ) : ℤ))
      (c.stmt (.assign r e))
      (simPost c w w' .normal { gst with regs := Function.update gst.regs r v } F rt hp m S) := by
  simp only [Stmt.regBound] at hR
  simp only [stmtDepth] at hN
  have hr : r < c.R := by wr_omega
  have hRN : c.R < c.N := by wr_omega
  have hL := L_lt hF (by wr_omega)
  have hv : v < 2 ^ w' := Expr.eval_lt hgw.1 hgw.2 he
  refine sim_of_tri (keepsPosS_of (s := c.stmt (.assign r e))
    ⟨expr_noRand _ _ _ _, trivial⟩ ⟨expr_callsIn _ _ _ _, Or.inl rfl⟩ hk.keeps) rfl
    fun ρ₀ h0 h1 h2 => ?_
  refine tri_simInv fun vals g hregs hb hg _ => ?_
  have hE := expr_sim hc hgw hg (ρ₀ := ρ₀) (by rw [h0]; exact hF) e v c.R (c.R + 1) vals he
    (by wr_omega) le_rfl (by wr_omega) (by wr_omega) hregs hb
  rw [h0, h2] at hE
  obtain ⟨hR1, hR2, -⟩ := slot_bounds hF hRN
  obtain ⟨hr1, hr2, -⟩ := slot_bounds hF (show r < c.N by wr_omega)
  have hseq := TriR.seq_ex (k := ((17 * c.L + 18 : ℕ) : ℤ))
    (Q := ⨆ u : ℕ → ℕ, ⌜(∀ i < c.R, u i = Function.update gst.regs r v i) ∧
      ∀ i < c.N, u i < 2 ^ w'⌝ * (wides c.L c.h F c.N u * trie c.L c.h c.D rt g))
    hE fun vals1 ⟨h1d, h1lt, h1b⟩ => by
    have hcp := copyS_triR hc (ρ₀ := ρ₀) (fr := 0) (s := c.R) (fr' := 0) (s' := r) (by decide)
      (by decide) (length_limbsOf c.L c.h (vals1 c.R)) (length_limbsOf c.L c.h (vals1 r)) hR1
      (by rw [h0]; exact hR2) hr1 (by rw [h0]; exact hr2) hL
      (widesEx c.L c.h F c.N vals1 {c.R, r} * trie c.L c.h c.D rt g)
    rw [h0] at hcp
    refine hcp.conseq ?_ ?_
    · rw [wides_two hRN (show r < c.N by wr_omega) (by wr_omega)]
      sep_entail
    · have hu := update_facts (r := r) (fun i hi => (h1lt i hi).trans (hregs i hi)) h1b
        (h1d ▸ hv)
      rw [h1d] at hu
      refine le_trans ?_ (Assn.mul_le_mul_of_le
        (Assn.le_iSup_of (Function.update vals1 r v) (Assn.le_pure_mul hu le_rfl)) le_rfl)
      rw [← wides_put_two hRN (show r < c.N by wr_omega) (by wr_omega), h1d]
      sep_entail
  refine Tri.conseq (TriR.conseq (P' := $ ((KS c A * (e.size + 1) : ℕ) : ℤ) *
      (wides c.L c.h F c.N vals * trie c.L c.h c.D rt g * Assn.free hp m))
      (hseq.frame (Assn.free hp m)) ?_ (Assn.le_mul_gc _)) (fun ρ => ?_) fun o ρ => ?_
  · rw [credits_three, mul_assoc ($ ((1 + KE c A * e.size + (17 * c.L + 18) : ℕ) : ℤ))]
    refine credits_le_gc_mul ?_ (Assn.le_mul_gc _)
    have := mul_add_le (n := e.size) (KE_le_KS c A) (show 1 + (17 * c.L + 18) ≤ KS c A by
      simp only [KS, KE]; wr_omega)
    wr_omega
  · rw [mul_assoc]; exact Assn.le_mul_gc _
  · simp only [simPostR, simInv]
    sep_entail

/-! ### A `TriR` followed by any statement -/

/-- A sequence whose first part is a `TriR` that ends with some `a` and `φ a`; the second part is
any `Tri` from each start that agrees with `ρ₀` away from register `3`. -/
theorem TriR.seq_tri {w : ℕ} {p : Program} {ρ₀ : Regs} {s t : Stmt} {α : Sort*} {P : Assn}
    {φ : α → Prop} {X : α → Assn} {k : ℤ} {Q : Outcome → Regs → Assn}
    (h₁ : TriR w p ρ₀ P s (⨆ a, ⌜φ a⌝ * X a))
    (h₂ : ∀ a, φ a → ∀ ρ₁ : Regs, (∀ r, r ≠ 3 → ρ₁ r = ρ₀ r) →
      Tri w p (fun ρ => ⌜ρ = ρ₁⌝ * $ k * X a) t Q) :
    Tri w p (fun ρ => ⌜∀ r, r ≠ 3 → ρ r = ρ₀ r⌝ * ($ 1 * (P * $ k))) (.seq s t) Q := by
  refine (Tri.seq_normal (R := fun ρ => ⌜∀ r, r ≠ 3 → ρ r = ρ₀ r⌝ * ((⨆ a, ⌜φ a⌝ * X a) * $ k))
    ((h₁.frame ($ k)).mono_post fun o ρ => le_of_eq ?_) ?_).mono_pre fun ρ => le_of_eq ?_
  · rw [Assn.pure_and, mul_assoc]
  · refine Tri.of_regs fun ρ₁ _ => ?_
    refine (Tri.pure_pre (φ := ∀ r, r ≠ 3 → ρ₁ r = ρ₀ r) fun hρ₁ =>
      Tri.exists_pre (P := fun a ρ => ⌜φ a⌝ * (⌜ρ = ρ₁⌝ * $ k * X a)) fun a =>
        Tri.pure_pre fun ha => h₂ a ha ρ₁ hρ₁).mono_pre fun ρ => ?_
    sep_entail
  · rw [mul_left_comm]

/-! ### Return -/

/-- **Return.** -/
theorem sim_ret {c : Cfg} {w w' : ℕ} {p : Program} {ω : ℕ → Bool} {A : ℕ}
    (hc : c.Ok w w' p A) (hk : c.OkPos w p) {gst : State} (hgw : WordsOk w' gst)
    {e : Expr} {v : ℕ} (he : e.eval w' gst = some v) (hR : (Stmt.ret e).regBound ≤ c.R)
    (hN : c.R + 2 + stmtDepth (.ret e) ≤ c.N) {F rt hp m S : ℕ}
    (hF : F + c.N * c.L < 2 ^ w) :
    TriPos w p ω (simPre c w w' gst F rt hp m ((KS c A * (e.size + 1) : ℕ) : ℤ))
      (c.stmt (.ret e)) (simPost c w w' (.returned v) gst F rt hp m S) := by
  simp only [Stmt.regBound] at hR
  simp only [stmtDepth] at hN
  refine sim_of_tri (keepsPosS_of (s := c.stmt (.ret e))
    ⟨expr_noRand _ _ _ _, trivial⟩ ⟨expr_callsIn _ _ _ _, trivial⟩ hk.keeps) rfl
    fun ρ₀ h0 h1 h2 => ?_
  refine tri_simInv fun vals g hregs hb hg _ => ?_
  have hE := expr_sim hc hgw hg (ρ₀ := ρ₀) (by rw [h0]; exact hF) e v c.R (c.R + 1) vals he
    (by wr_omega) le_rfl (by wr_omega) (by wr_omega) hregs hb
  rw [h0, h2] at hE
  have hE' : TriR w p ρ₀ ($ ((KE c A * e.size : ℕ) : ℤ) *
      (wides c.L c.h F c.N vals * trie c.L c.h c.D rt g) * Assn.free hp m) (c.expr c.R (c.R + 1) e)
      (⨆ a : ℕ → ℕ, ⌜a c.R = v ∧ (∀ i < c.R, a i = vals i) ∧ ∀ i < c.N, a i < 2 ^ w'⌝ *
        (wides c.L c.h F c.N a * trie c.L c.h c.D rt g * Assn.free hp m)) :=
    (hE.frame _).conseq (Assn.le_mul_gc _)
      (le_of_eq' (by rw [exprPost, Assn.iSup_mul]; simp only [mul_assoc]))
  have hseq := TriR.seq_tri (k := ((2 : ℕ) : ℤ)) (t := .ret (.reg 1))
    (Q := simPostR c w' (.returned v) gst F rt hp m S) hE' fun vals1 ⟨h1d, h1lt, h1b⟩ ρ₁ hρ₁ => by
    refine (Tri.ret (EvalsTo.reg 1)).conseq (fun ρ => Assn.le_mul_gc _) fun o ρ => ?_
    simp only [simPostR, simInv, Expr.size]
    sep_entail
  refine hseq.conseq (fun ρ => ?_) fun o ρ => Assn.le_mul_gc _
  have := mul_add_le (n := e.size) (KE_le_KS c A) (show 1 + 2 ≤ KS c A by simp only [KS, KE]; wr_omega)
  sep_entail

/-! ### `nop` -/

theorem sim_nop {c : Cfg} {w w' : ℕ} {p : Program} {ω : ℕ → Bool} {A : ℕ} {gst : State}
    {F rt hp m S : ℕ} :
    TriPos w p ω (simPre c w w' gst F rt hp m ((KS c A * 1 : ℕ) : ℤ)) (c.stmt .nop)
      (simPost c w w' .normal gst F rt hp m S) := by
  refine sim_of_tri (keepsPosS_simple (s := .nop) trivial trivial) rfl fun ρ₀ h0 h1 h2 => ?_
  refine (Tri.nop (ρ := ρ₀)).conseq (fun ρ => le_of_eq' (by rw [mul_assoc])) fun o ρ => ?_
  simp only [simPostR, simInv, KS, KE]
  sep_entail

/-! ### Store -/

/-- **Store.** -/
theorem sim_store {c : Cfg} {w w' : ℕ} {p : Program} {ω : ℕ → Bool} {A : ℕ}
    (hc : c.Ok w w' p A) (hk : c.OkPos w p) (hLB : c.L + 2 ^ c.h < 2 ^ w) {gst : State}
    (hgw : WordsOk w' gst) {a e : Expr} {x v : ℕ} (ha : a.eval w' gst = some x)
    (he : e.eval w' gst = some v) (hR : (Stmt.store a e).regBound ≤ c.R)
    (hN : c.R + 2 + stmtDepth (.store a e) ≤ c.N) {F rt hp m S : ℕ}
    (hF : F + c.N * c.L < 2 ^ w) (hrt : rt ≠ 0) (hhp : hp ≠ 0) (hm : hp + m < 2 ^ w)
    (hS : c.D * (c.L + 2 ^ c.h) ≤ S) (hSm : S ≤ m) :
    TriPos w p ω (simPre c w w' gst F rt hp m ((KS c A * (a.size + e.size + 1) : ℕ) : ℤ))
      (c.stmt (.store a e))
      (simPost c w w' .normal { gst with mem := Function.update gst.mem x v } F rt hp m S) := by
  simp only [Stmt.regBound] at hR
  simp only [stmtDepth] at hN
  have hRN : c.R + 1 < c.N := by wr_omega
  have hL := L_lt hF (by wr_omega)
  have hxw : x < 2 ^ w' := Expr.eval_lt hgw.1 hgw.2 ha
  have hvw : v < 2 ^ w' := Expr.eval_lt hgw.1 hgw.2 he
  have hw1 : 1 < 2 ^ w := by have := hc.h_lt; exact Nat.one_lt_two_pow (by wr_omega)
  have hwD : 2 ^ w' ≤ 2 ^ (c.h * c.D) := Nat.pow_le_pow_right (by norm_num) hc.w'_le
  have hDL := hc.D_le
  refine sim_of_tri (keepsPosS_of (s := c.stmt (.store a e))
    ⟨expr_noRand _ _ _ _, expr_noRand _ _ _ _, trivial⟩
    ⟨expr_callsIn _ _ _ _, expr_callsIn _ _ _ _, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩ hk.keeps) rfl
    fun ρ₀ h0 h1 h2 => ?_
  refine tri_simInv fun vals g hregs hb hg _ => ?_
  obtain ⟨hR1, hR2, -⟩ := slot_bounds hF (show c.R < c.N by wr_omega)
  obtain ⟨hS1, hS2, -⟩ := slot_bounds hF hRN
  have hA := expr_sim hc hgw hg (ρ₀ := ρ₀) (by rw [h0]; exact hF) a x c.R (c.R + 2) vals ha
    (by wr_omega) le_rfl (by wr_omega) (by wr_omega) hregs hb
  rw [h0, h2] at hA
  have hA' : TriR w p ρ₀ ($ ((KE c A * a.size : ℕ) : ℤ) *
      (wides c.L c.h F c.N vals * trie c.L c.h c.D rt g) * Assn.free hp m) (c.expr c.R (c.R + 2) a)
      (⨆ u : ℕ → ℕ, ⌜u c.R = x ∧ (∀ i < c.R, u i = vals i) ∧ ∀ i < c.N, u i < 2 ^ w'⌝ *
        (wides c.L c.h F c.N u * trie c.L c.h c.D rt g * Assn.free hp m)) :=
    (hA.frame _).conseq (Assn.le_mul_gc _)
      (le_of_eq' (by rw [exprPost, Assn.iSup_mul]; simp only [mul_assoc]))
  wr_set K3 : ℕ := 50 * c.D + 17 * c.L + 50 with hK3
  have hseq := TriR.seq_tri (k := ((1 + KE c A * e.size + K3 : ℕ) : ℤ))
    (t := .seq (c.expr (c.R + 1) (c.R + 2) e)
      (.call 1 c.wr [.reg 2, .const c.D, c.slot 0 c.R, c.slot 0 (c.R + 1), .reg 1]))
    (Q := fun o ρ => ⌜o = .normal⌝ *
      simPostR c w' .normal { gst with mem := Function.update gst.mem x v } F rt hp m S .normal ρ)
    hA' fun vals1 ⟨h1d, h1lt, h1b⟩ ρ₁ hρ₁ => by
    have hB := expr_sim hc hgw hg (ρ₀ := ρ₁) (by rw [hρ₁ 0 (by decide), h0]; exact hF) e v
      (c.R + 1) (c.R + 2) vals1 he (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega)
      (fun i hi => (h1lt i hi).trans (hregs i hi)) h1b
    rw [hρ₁ 0 (by decide), hρ₁ 2 (by decide), h0, h2] at hB
    have hB' : TriR w p ρ₁ ($ ((KE c A * e.size : ℕ) : ℤ) *
        (wides c.L c.h F c.N vals1 * trie c.L c.h c.D rt g) * Assn.free hp m)
        (c.expr (c.R + 1) (c.R + 2) e)
        (⨆ u : ℕ → ℕ, ⌜u (c.R + 1) = v ∧ (∀ i < c.R + 1, u i = vals1 i) ∧
          ∀ i < c.N, u i < 2 ^ w'⌝ *
          (wides c.L c.h F c.N u * trie c.L c.h c.D rt g * Assn.free hp m)) :=
      (hB.frame _).conseq (Assn.le_mul_gc _)
        (le_of_eq' (by rw [exprPost, Assn.iSup_mul]; simp only [mul_assoc]))
    refine (TriR.seq_tri (k := ((K3 : ℕ) : ℤ))
      (t := .call 1 c.wr [.reg 2, .const c.D, c.slot 0 c.R, c.slot 0 (c.R + 1), .reg 1]) hB' fun vals2 ⟨h2d, h2lt, h2b⟩ ρ₂ hρ₂ => ?_).conseq
      (fun ρ => ?_) fun o ρ => Assn.le_mul_gc _
    · -- the write into the trie
      have e0 : ρ₂ 0 = F := by rw [hρ₂ 0 (by decide), hρ₁ 0 (by decide), h0]
      have e1 : ρ₂ 1 = hp := by rw [hρ₂ 1 (by decide), hρ₁ 1 (by decide), h1]
      have e2 : ρ₂ 2 = rt := by rw [hρ₂ 2 (by decide), hρ₁ 2 (by decide), h2]
      have h2R : vals2 c.R = x := by rw [h2lt c.R (by wr_omega), h1d]
      have hks : ((limbsOf c.L c.h (vals2 c.R)).take c.D).length = c.D := by simp; wr_omega
      have hkey : keyOf c.h ((limbsOf c.L c.h (vals2 c.R)).take c.D) = x := by
        rw [keyOf_take_limbsOf hDL (by rw [h2R]; wr_omega), h2R]
      refine (tri_call_of (r := 1) (c := ((10 : ℕ) : ℤ)) hc.hwr
        (H := $ ((50 * c.D + 17 * c.L + 40 : ℕ) : ℤ) *
          (wides c.L c.h F c.N vals2 * trie c.L c.h c.D rt g * Assn.free hp m))
        (x := ((limbsOf c.L c.h (vals2 c.R)).take c.D, g, v, m))
        (vs := [rt, c.D, F + c.R * c.L, F + (c.R + 1) * c.L, hp])
        (Fr := Assn.list (F + c.R * c.L + c.D) ((limbsOf c.L c.h (vals2 c.R)).drop c.D) *
          widesEx c.L c.h F c.N vals2 {c.R, c.R + 1})
        (EvalsArgs.cons ((EvalsTo.reg 2).congr_val e2)
          (EvalsArgs.cons (EvalsTo.const (by wr_omega))
            (EvalsArgs.cons (evalsTo_slot (ρ₀ := ρ₂) c rfl hR1 (by rw [e0]; exact hR2) |>.congr_val
              (by rw [e0]))
              (EvalsArgs.cons (evalsTo_slot (ρ₀ := ρ₂) c rfl hS1 (by rw [e0]; exact hS2) |>.congr_val
                (by rw [e0]))
                (EvalsArgs.cons ((EvalsTo.reg 1).congr_val e1) EvalsArgs.nil))))) ?_ ?_).mono_pre
          fun ρ => le_of_eq ?_
      · simp only [Spec.withCost, trieWriteSpec]
        rw [wides_two (show c.R < c.N by wr_omega) hRN (by wr_omega), h2d,
          slot_split hDL (F + c.R * c.L) (vals2 c.R), hks]
        have hdig : ∀ k ∈ (limbsOf c.L c.h (vals2 c.R)).take c.D, k < 2 ^ c.h :=
          fun k hk => lt_of_mem_limbsOf (List.mem_of_mem_take hk)
        have hsp : c.D * (c.L + 2 ^ c.h) ≤ m := by wr_omega
        have hkp : F + c.R * c.L + c.D < 2 ^ w := by
          obtain ⟨-, -, h3⟩ := slot_bounds hF (show c.R < c.N by wr_omega); wr_omega
        sep_entail
      · intro hp'
        simp only [trieWriteSpec]
        sep_entail
        rw [hks] at h_2
        rw [hks, hkey]
        refine le_simPostR vals2 (Function.update g x v) h_1 (by wr_omega) (by simp [e0])
          (by simp [e2]) (by simp [outRel]) (fun i hi => (h2lt i (by wr_omega)).trans
            ((h1lt i hi).trans (hregs i hi))) h2b (fun a ha => ?_) trivial ?_
        · by_cases hax : a = x
          · subst hax; simp
          · simp [Function.update_of_ne hax, hg a ha]
        · rw [wides_two (show c.R < c.N by wr_omega) hRN (by wr_omega), h2d,
            slot_split hDL (F + c.R * c.L) (vals2 c.R)]
          simp only [argsSize, Cfg.slot, Expr.size]
          sep_entail
      · rw [hK3, show 50 * c.D + 17 * c.L + 50 = 10 + (50 * c.D + 17 * c.L + 40) by ring,
          credits_nat_add]
        ac_rfl
    · sep_entail
  refine hseq.conseq (fun ρ => ?_) fun o ρ => ?_
  · have h1 := Nat.mul_le_mul_right a.size (KE_le_KS c A)
    have h2 := Nat.mul_le_mul_right e.size (KE_le_KS c A)
    have h3 : K3 + 2 ≤ KS c A := by simp only [KS, KE, hK3]; wr_omega
    rw [show KS c A * (a.size + e.size + 1) = KS c A * a.size + KS c A * e.size + KS c A by ring]
    sep_entail
  · sep_entail

/-! ### `rand` -/

/-- Open the invariant in a pre of the standard form. -/
theorem triPos_simInv {w w' : ℕ} {p : Program} {ω : ℕ → Bool} {s : Stmt} {c : Cfg} {gst : State}
    {F rt hp m : ℕ} {φ : ℕ → Prop} {ρ₀ : Regs} {n₀ : ℕ} {C : ℤ}
    {Q : Outcome → ℕ → Regs → Assn}
    (ht : ∀ vals g, (∀ i < c.R, vals i = gst.regs i) → (∀ i < c.N, vals i < 2 ^ w') →
      (∀ a < 2 ^ w', g a = gst.mem a) → φ (vals c.R) →
      TriPos w p ω (stdPre ρ₀ n₀ C
        (wides c.L c.h F c.N vals * trie c.L c.h c.D rt g * Assn.free hp m)) s Q) :
    TriPos w p ω (stdPre ρ₀ n₀ C (simInv c w' gst F rt hp m φ)) s Q := by
  refine (TriPos.exists_pre fun vals => TriPos.exists_pre fun g =>
    TriPos.pure_pre (φ := (∀ i < c.R, vals i = gst.regs i) ∧ (∀ i < c.N, vals i < 2 ^ w') ∧
      (∀ a < 2 ^ w', g a = gst.mem a) ∧ φ (vals c.R))
      fun hh => ht vals g hh.1 hh.2.1 hh.2.2.1 hh.2.2.2).mono_pre fun n ρ => ?_
  simp only [stdPre, simInv]
  sep_entail

/-- **`rand`.** -/
theorem sim_rand {c : Cfg} {w w' : ℕ} {p : Program} {ω : ℕ → Bool} {A : ℕ}
    (hc : c.Ok w w' p A) (hW : c.OkW w') {gst : State} {r : ℕ}
    (hR : (Stmt.rand r).regBound ≤ c.R) (hRN : c.R < c.N) (hpos : w' ∣ gst.pos)
    {F rt hp m S : ℕ} (hF : F + c.N * c.L < 2 ^ w) :
    TriPos w p ω (simPre c w w' gst F rt hp m ((KS c A * 1 : ℕ) : ℤ)) (c.stmt (.rand r))
      (simPost c w w' .normal { gst with
        regs := Function.update gst.regs r (readWord (wideBits w w' c.h c.D ω) gst.pos w'),
        pos := gst.pos + w' } F rt hp m S) := by
  simp only [Stmt.regBound] at hR
  have hrN : r < c.N := by wr_omega
  have hw' : 0 < w' := by have := hW.one_le_top; rw [hW.w'_eq]; wr_omega
  obtain ⟨m', hm'⟩ := hpos
  refine TriPos.of_std_family fun ρ₀ n₀ ⟨h0, h1, h2, hn⟩ => ?_
  refine triPos_simInv fun vals g hregs hb hg _ => ?_
  obtain ⟨hr1, hr2, hr3⟩ := slot_bounds hF hrN
  have hrand := randCode_tri (p := p) (ω := ω) hW.top_le hc.h_lt hc.D_le (r := r)
    (zs := limbsOf c.L c.h (vals r)) (P := n₀) (ρ := ρ₀) (k := ((KS c A * 1 : ℕ) : ℤ))
    (length_limbsOf _ _ _) (by wr_omega) (by rw [h0]; wr_omega)
  rw [h0] at hrand
  have hn₀ : n₀ = m' * (c.D * w) := by
    rw [hn, hostPos, hm', mul_comm w' m', Nat.mul_div_cancel _ hw']
  have hlimbs := limbsOf_readWord_wideBits hW hc.one_le_h hc.one_le_D hc.D_le hc.h_lt ω m'
  rw [show m' * (c.D * w) = n₀ by rw [hn₀]] at hlimbs
  wr_set u := readWord (wideBits w w' c.h c.D ω) gst.pos w' with hu
  have huw : u < 2 ^ w' := readWord_lt _ _ _
  refine ((hrand.frame (widesEx c.L c.h F c.N vals {r} * trie c.L c.h c.D rt g *
    Assn.free hp m)).conseq (fun n ρ => ?_) fun o n ρ => ?_)
  · simp only [stdPre]
    rw [wides_one hrN]
    sep_entail
  · simp only [randPost, simPost]
    rw [mul_assoc, mul_assoc, mul_assoc]
    refine Assn.pure_mul_le.mpr fun ⟨ho, hn', hρ⟩ => ?_
    subst ho
    refine le_trans ?_ (le_of_eq (mul_assoc _ _ _).symm)
    refine Assn.le_pure_mul (by
      rw [hn', hostPos, hm', show w' * m' + w' = (m' + 1) * w' by ring, Nat.mul_div_cancel _ hw',
        hn₀]; ring) ?_
    have hfacts := update_facts (r := r) hregs hb huw
    refine le_simPostR (Function.update vals r u) g le_rfl (by wr_omega)
      ((hρ 0 (by decide)).trans h0) ((hρ 2 (by decide)).trans h2) ((hρ 1 (by decide)).trans h1)
      hfacts.1 hfacts.2 hg trivial ?_
    rw [Nat.add_sub_cancel_left, ← wides_put_one hrN, hu, hm', mul_comm w' m', hlimbs]
    simp only [KS, KE]
    sep_entail

/-! ### The test of a condition -/

/-- **The test.** `testE e` puts into register `3` a value that is `0` exactly when the value of
`e` is `0`. It keeps the invariant (slot `R` is a temporary), registers `0`, `1`, `2` and the
position, and leaves `X` credits. -/
theorem test_pos {c : Cfg} {w w' : ℕ} {p : Program} {ω : ℕ → Bool} {A : ℕ}
    (hc : c.Ok w w' p A) (hk : c.OkPos w p) {gst : State} (hgw : WordsOk w' gst) {e : Expr}
    {v : ℕ} (he : e.eval w' gst = some v) (hR : e.regBound ≤ c.R)
    (hN : c.R + 2 + exprDepth e ≤ c.N) {F rt hp m n₀ : ℕ} (hF : F + c.N * c.L < 2 ^ w)
    {φ : ℕ → Prop} (X : ℕ) :
    TriPos w p ω (fun n ρ => ⌜ρ 0 = F ∧ ρ 1 = hp ∧ ρ 2 = rt ∧ n = n₀⌝ *
        $ ((KE c A * e.size + A + 8 + X : ℕ) : ℤ) * simInv c w' gst F rt hp m φ) (c.testE e)
      (fun o n ρ => ⌜o = .normal⌝ * (⌜ρ 0 = F ∧ ρ 1 = hp ∧ ρ 2 = rt ∧ n = n₀ ∧
        (ρ 3 = 0 ↔ v = 0)⌝ * $ (X : ℤ) * simInv c w' gst F rt hp m fun _ => True)) := by
  have hL := L_lt hF (by wr_omega)
  have hRN : c.R < c.N := by wr_omega
  obtain ⟨hR1, hR2, -⟩ := slot_bounds hF hRN
  have hhw : c.h < 2 ^ w := lt_trans Nat.lt_two_pow_self (Nat.pow_lt_pow_right (by norm_num) hc.h_lt)
  have hkeep : KeepsPosS w p (c.testE e) :=
    keepsPosS_of (s := c.testE e) ⟨expr_noRand _ _ _ _, trivial⟩
      ⟨expr_callsIn _ _ _ _, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩ hk.keeps
  refine TriPos.of_std_family fun ρ₀ n₁ ⟨h0, h1, h2, hn⟩ => ?_
  subst hn
  refine triPos_simInv fun vals g hregs hb hg _ => ?_
  have hE := expr_sim hc hgw hg (ρ₀ := ρ₀) (by rw [h0]; exact hF) e v c.R (c.R + 1) vals he
    hR le_rfl (by wr_omega) (by wr_omega) hregs hb
  rw [h0, h2] at hE
  have hE' : TriR w p ρ₀ ($ ((KE c A * e.size : ℕ) : ℤ) *
      (wides c.L c.h F c.N vals * trie c.L c.h c.D rt g) * Assn.free hp m) (c.expr c.R (c.R + 1) e)
      (⨆ a : ℕ → ℕ, ⌜a c.R = v ∧ (∀ i < c.R, a i = vals i) ∧ ∀ i < c.N, a i < 2 ^ w'⌝ *
        (wides c.L c.h F c.N a * trie c.L c.h c.D rt g * Assn.free hp m)) :=
    (hE.frame _).conseq (Assn.le_mul_gc _)
      (le_of_eq' (by rw [exprPost, Assn.iSup_mul]; simp only [mul_assoc]))
  have hseq := TriR.seq_tri (k := ((A + 6 + X : ℕ) : ℤ))
    (t := .call 3 c.test [c.slot 0 c.R, .const c.L, .const c.h])
    (Q := fun o ρ => ⌜o = .normal⌝ * (⌜ρ 0 = F ∧ ρ 1 = hp ∧ ρ 2 = rt ∧ (ρ 3 = 0 ↔ v = 0)⌝ *
      $ (X : ℤ) * simInv c w' gst F rt hp m fun _ => True))
    hE' fun vals1 ⟨h1d, h1lt, h1b⟩ ρ₁ hρ₁ => by
    have e0 : ρ₁ 0 = F := by rw [hρ₁ 0 (by decide), h0]
    refine (tri_call_of (r := 3) (c := ((6 : ℕ) : ℤ)) hc.htest (x := vals1 c.R)
      (vs := [F + c.R * c.L, c.L, c.h])
      (H := $ ((A + X : ℕ) : ℤ) * (wides c.L c.h F c.N vals1 * trie c.L c.h c.D rt g *
        Assn.free hp m))
      (Fr := $ (X : ℤ) * (widesEx c.L c.h F c.N vals1 {c.R} * trie c.L c.h c.D rt g *
        Assn.free hp m))
      (EvalsArgs.cons (evalsTo_slot (ρ₀ := ρ₁) c rfl hR1 (by rw [e0]; exact hR2) |>.congr_val
        (by rw [e0]))
        (EvalsArgs.cons (EvalsTo.const hL) (EvalsArgs.cons (EvalsTo.const hhw) EvalsArgs.nil)))
      ?_ ?_).mono_pre fun ρ => le_of_eq ?_
    · simp only [Spec.withCost, wideTestSpec]
      rw [wides_one hRN, credits_nat_add]
      have hx : vals1 c.R < 2 ^ (c.h * c.L) := lt_of_lt_of_le (h1b _ hRN)
        (Nat.pow_le_pow_right (by norm_num) (hc.w'_le.trans (Nat.mul_le_mul_left _ hc.D_le)))
      sep_entail
    · intro u
      simp only [wideTestSpec]
      sep_entail
      rw [add_sub_cancel_right, show ((6 : ℕ) : ℤ) - ((argsSize [c.slot 0 c.R, Expr.const c.L,
        Expr.const c.h] : ℕ) + 1) = 0 by simp only [argsSize, Cfg.slot, Expr.size]; norm_num,
        Assn.credits_zero, one_mul]
      refine le_trans ?_ (Assn.le_mul_gc _)
      refine Assn.le_iSup_of vals1 (Assn.le_iSup_of g (Assn.le_pure_mul
        ⟨fun i hi => (h1lt i hi).trans (hregs i hi), h1b, hg, trivial⟩ ?_))
      · rw [wides_one hRN]
        sep_entail
    · rw [show A + 6 + X = 6 + (A + X) by ring, credits_nat_add]; ac_rfl
  refine ((TriPos.of_tri (ω := ω) hseq hkeep n₁).conseq (fun n ρ => ?_) fun o n ρ => ?_)
  · simp only [stdPre]
    sep_entail
  · sep_entail

end WordRAM.Wide
