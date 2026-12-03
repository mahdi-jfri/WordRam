module

public import WordRAM.Wide.SimulateMain

/-!
# The simulation of a guest call, and of every statement

The code of `call r f args` sets register `4` to the heap pointer (the callee frame), moves the
heap pointer past the callee frame, writes the arguments into the callee frame, calls the code of
`f`, and copies slot `R` of the callee frame (the value that `f` returns) into slot `r`. This is
`sim_call`.

`stmt_sim` is the simulation of every guest statement (`SimOk k` of
`WordRAM/Wide/SimulateMain.lean` for every cost `k`). It is the result of the `Simulate*.lean`
files that `WordRAM/Wide/Theorem.lean` uses.
-/

@[expose] public section

open WordRAM.Sep

namespace WordRAM.Wide

theorem EvalsTo.reg_eq {w : ℕ} {ρ : Regs} {H : Assn} {r v : ℕ} (h : ρ r = v) :
    EvalsTo w ρ H (.reg r) v := h ▸ EvalsTo.reg r

theorem putArgs_zero (vs : List ℕ) : putArgs (fun _ => 0) 0 vs = fun j => vs.getD j 0 := by
  ext j; simp [putArgs]

theorem pure_of {φ : Prop} (h : φ) : (⌜φ⌝ : Assn) = 1 := by simp [h]

theorem noDebt_widesEx (L h F N : ℕ) (vals : ℕ → ℕ) (S : Finset ℕ) :
    Assn.NoDebt (widesEx L h F N vals S) :=
  Assn.noDebt_prod _ fun _ _ => Assn.noDebt_list _ _

theorem pull_pure {φ : Prop} {K X Y : Assn} : K * (⌜φ⌝ * X * Y) = ⌜φ⌝ * (K * (X * Y)) := by
  ac_rfl

/-- Close the invariant. -/
theorem le_simInv {c : Cfg} {w' : ℕ} {gst : State} {F rt hp m : ℕ} {φ : ℕ → Prop}
    (vals g : ℕ → ℕ) (h1 : ∀ i < c.R, vals i = gst.regs i) (h2 : ∀ i < c.N, vals i < 2 ^ w')
    (h3 : ∀ a < 2 ^ w', g a = gst.mem a) (h4 : φ (vals c.R)) :
    wides c.L c.h F c.N vals * trie c.L c.h c.D rt g * Assn.free hp m ≤
      simInv c w' gst F rt hp m φ :=
  Assn.le_iSup_of vals (Assn.le_iSup_of g (Assn.le_pure_mul ⟨h1, h2, h3, h4⟩ le_rfl))

/-! ### The call and the copy of its value -/

/-- The cells after the copy: the callee frame goes to `gc`. -/
theorem copy_post_le {c : Cfg} {F hp rt v m' : ℕ} {u vals' g' : ℕ → ℕ} {r : ℕ} (hrN : r < c.N) :
    Assn.list (hp + c.R * c.L) (limbsOf c.L c.h (vals' c.R)) *
        Assn.list (F + r * c.L) (limbsOf c.L c.h (vals' c.R)) *
      (widesEx c.L c.h hp c.N vals' {c.R} * widesEx c.L c.h F c.N u {r} *
        trie c.L c.h c.D rt g' * Assn.free v m') ≤
    wides c.L c.h F c.N (Function.update u r (vals' c.R)) * trie c.L c.h c.D rt g' *
      Assn.free v m' * Assn.gc := by
  rw [← wides_put_one hrN u (vals' c.R)]
  refine le_trans (le_of_eq ?_) (Assn.mul_le_mul_gc ((Assn.noDebt_list
    (hp + c.R * c.L) (limbsOf c.L c.h (vals' c.R))).mul (noDebt_widesEx c.L c.h hp c.N vals' {c.R})))
  ac_rfl

theorem call_copy {c : Cfg} {w w' : ℕ} {p : Program} {ω : ℕ → Bool} {A : ℕ}
    (hc : c.Ok w w' p A) (hk : c.OkPos w p) {gst st₁ : State} {o₁ : Outcome} {vs : List ℕ}
    {f r : ℕ} {body : Stmt} (hproc : p.procs[c.base + f]? = some (c.proc body))
    {F rt hp m C S₁ : ℕ} (hF : F + c.N * c.L < 2 ^ w) (hF' : hp + c.N * c.L < 2 ^ w)
    (hr : r < c.R) (hNL : c.N * c.L ≤ m)
    (hbody : TriPos w p ω (simPre c w w' (startState vs gst.mem gst.pos) hp rt (hp + c.N * c.L)
      (m - c.N * c.L) (C : ℤ)) (c.stmt body)
      (simPost c w w' o₁ st₁ hp rt (hp + c.N * c.L) (m - c.N * c.L) S₁))
    {ρ₃ : Regs} (h0 : ρ₃ 0 = F) (h1 : ρ₃ 1 = hp + c.N * c.L) (h2 : ρ₃ 2 = rt) (h4 : ρ₃ 4 = hp)
    {u g : ℕ → ℕ} (hu : ∀ j < c.R, u j = gst.regs j) (hub : ∀ j < c.N, u j < 2 ^ w')
    (hvb : ∀ j < c.N, vs.getD j 0 < 2 ^ w') (hg : ∀ a < 2 ^ w', g a = gst.mem a) :
    TriPos w p ω (fun n ρ => ⌜ρ = ρ₃ ∧ n = hostPos c w w' gst.pos⌝ *
        $ ((1 + (4 + (17 * c.L + 18)) + (C + (14 * c.L + 30)) : ℕ) : ℤ) *
        (wides c.L c.h F c.N u * wides c.L c.h hp c.N (fun j => vs.getD j 0) *
          trie c.L c.h c.D rt g * Assn.free (hp + c.N * c.L) (m - c.N * c.L)))
      (.seq (.call 1 (c.base + f) [.reg 4, .reg 1, .reg 2]) (c.copyS 4 c.R 0 r))
      (simPost c w w' .normal { st₁ with regs := Function.update gst.regs r o₁.value } F rt hp m
        (c.N * c.L + S₁)) := by
  have hRN : c.R < c.N := by have := hc.R_N; wr_omega
  have hrN : r < c.N := by wr_omega
  have hL := L_lt hF (by wr_omega)
  obtain ⟨hR1, hR2, -⟩ := slot_bounds hF' hRN
  obtain ⟨hr1, hr2, -⟩ := slot_bounds hF hrN
  have hproc' := proc_sim (ω := ω) hc hk hF' hbody
  have hcall := TriPos.call_body (ρ := ρ₃) (r := 1) (c := ((4 + (17 * c.L + 18) : ℕ) : ℤ))
    (Fr := wides c.L c.h F c.N u)
    (P := procPre c w w' (startState vs gst.mem gst.pos) hp rt (hp + c.N * c.L)
      (m - c.N * c.L) C)
    (Qv := fun v n => procPost c w w' st₁ o₁.value hp rt (hp + c.N * c.L) (m - c.N * c.L) S₁ v n)
    (args := [.reg 4, .reg 1, .reg 2]) (vs := [hp, hp + c.N * c.L, rt]) hproc hproc'
    (fun n => EvalsArgs.cons (EvalsTo.reg_eq h4) (EvalsArgs.cons (EvalsTo.reg_eq h1)
      (EvalsArgs.cons (EvalsTo.reg_eq h2) EvalsArgs.nil)))
  have hkeep : KeepsPosS w p (c.copyS 4 c.R 0 r) :=
    keepsPosS_of (K := c.hostSet) (s := c.copyS 4 c.R 0 r) trivial
      (show c.cp ∈ c.hostSet from Or.inl rfl) hk.keeps
  refine (TriPos.seq hcall ?_ ?_).conseq (fun n ρ => ?_) fun o n ρ => Assn.le_mul_gc _
  · -- the copy of the value
    refine TriPos.exists_pre fun v => ?_
    refine (TriPos.pure_pre (φ := hp + c.N * c.L ≤ v ∧ v ≤ hp + c.N * c.L + S₁)
      (P := fun n ρ => ⌜n = hostPos c w w' st₁.pos⌝ * (⌜ρ = Function.update ρ₃ 1 v⌝ *
        ($ ((17 * c.L + 18 : ℕ) : ℤ) * (simInv c w' st₁ hp rt v (hp + m - v) (· = o₁.value) *
          wides c.L c.h F c.N u))))
      fun ⟨hv1, hv2⟩ => ?_).mono_pre fun n ρ => ?_
    · refine (TriPos.of_tri (ω := ω)
        (Q := fun o ρ => simPostR c w' .normal 
          { st₁ with regs := Function.update gst.regs r o₁.value } F rt hp m
          (c.N * c.L + S₁) o ρ) ?_ hkeep (hostPos c w w' st₁.pos)).mono_post
        fun o n ρ => le_rfl
      have e0 : Function.update ρ₃ 1 v 0 = F := by rw [Function.update_of_ne (by decide), h0]
      have e2 : Function.update ρ₃ 1 v 2 = rt := by rw [Function.update_of_ne (by decide), h2]
      have e4 : Function.update ρ₃ 1 v 4 = hp := by rw [Function.update_of_ne (by decide), h4]
      have e1 : Function.update ρ₃ 1 v 1 = v := Function.update_self _ _ _
      refine (Tri.exists_pre fun (vals' : ℕ → ℕ) => Tri.exists_pre fun (g' : ℕ → ℕ) =>
        Tri.pure_pre (φ := (∀ i < c.R, vals' i = st₁.regs i) ∧ (∀ i < c.N, vals' i < 2 ^ w') ∧
          (∀ a < 2 ^ w', g' a = st₁.mem a) ∧ vals' c.R = o₁.value)
          (P := fun ρ => ⌜ρ = Function.update ρ₃ 1 v⌝ * ($ ((17 * c.L + 18 : ℕ) : ℤ) *
            (wides c.L c.h hp c.N vals' * trie c.L c.h c.D rt g' * Assn.free v (hp + m - v) *
              wides c.L c.h F c.N u))) fun hh => ?_).mono_pre fun ρ => ?_
      · obtain ⟨-, hb', hg', hR'⟩ := hh
        have hcp := copyS_triR hc (ρ₀ := Function.update ρ₃ 1 v) (fr := 4) (s := c.R) (fr' := 0)
          (s' := r) (by decide) (by decide) (xs := limbsOf c.L c.h (vals' c.R))
          (ys := limbsOf c.L c.h (u r)) (length_limbsOf _ _ _) (length_limbsOf _ _ _) hR1
          (by rw [e4]; exact hR2) hr1 (by rw [e0]; exact hr2) hL
          (widesEx c.L c.h hp c.N vals' {c.R} * widesEx c.L c.h F c.N u {r} *
            trie c.L c.h c.D rt g' * Assn.free v (hp + m - v))
        refine Tri.conseq hcp (fun ρ => ?_) fun o ρ => ?_
        · rw [e4, e0, wides_one hRN vals', wides_one hrN u]
          sep_entail
        · refine Assn.pure_mul_le.mpr fun ⟨ho, hρ⟩ => ?_
          subst ho
          have hupd := update_facts (r := r) (v := vals' c.R) hu hub (hb' c.R hRN)
          refine le_simPostR (Function.update u r (vals' c.R)) g' (show hp ≤ v by wr_omega)
            (show v ≤ hp + (c.N * c.L + S₁) by wr_omega)
            (by rw [hρ 0 (by decide), e0]) (by rw [hρ 2 (by decide), e2])
            (by show ρ 1 = v; rw [hρ 1 (by decide), e1]) (by rw [← hR']; exact hupd.1) hupd.2
            hg' trivial ?_
          rw [e4, e0]
          exact copy_post_le hrN
      · simp only [simInv]
        sep_entail
    · -- the post of the call, in the form above
      simp only [procPost]
      rw [show hp + c.N * c.L + (m - c.N * c.L) - v = hp + m - v by wr_omega]
      simp only [argsSize, Expr.size]
      sep_entail
  · -- the call does not return
    intro u' n ρ
    sep_entail
  · -- the pre
    rw [mul_assoc]
    refine Assn.pure_mul_le.mpr fun ⟨hρ, hn⟩ => ?_
    simp only [procPre]
    rw [pure_of hρ, pure_of (show n = hostPos c w w' (startState vs gst.mem gst.pos).pos from hn),
      one_mul, one_mul]
    refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl
      (Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl
        (le_simInv (gst := startState vs gst.mem gst.pos) (φ := fun _ => True)
          (fun j => vs.getD j 0) g (fun i _ => rfl) hvb hg trivial)) le_rfl))) le_rfl)
    refine le_of_eq' ?_
    simp only [credits_nat_add, Nat.cast_one]
    ac_rfl

/-! ### The whole call -/

theorem argsCode_noRand (c : Cfg) : ∀ (i : ℕ) (args : List Expr), (c.argsCode i args).NoRand
  | _, [] => trivial
  | i, _ :: as => ⟨⟨expr_noRand _ _ _ _, trivial⟩, argsCode_noRand c (i + 1) as⟩

theorem argsCode_callsIn (c : Cfg) :
    ∀ (i : ℕ) (args : List Expr), (c.argsCode i args).CallsIn c.hostSet
  | _, [] => trivial
  | i, _ :: as => ⟨⟨expr_callsIn _ _ _ _, show c.cp ∈ c.hostSet from Or.inl rfl⟩,
      argsCode_callsIn c (i + 1) as⟩

theorem Expr.one_le_size : ∀ e : Expr, 1 ≤ e.size := by
  intro e; cases e <;> simp only [Expr.size] <;> wr_omega

theorem argsCost_le (c : Cfg) (A : ℕ) :
    ∀ args : List Expr, argsCost c A args ≤ 1 + KS c A * argsSize args
  | [] => by simp [argsCost, argsSize]
  | a :: as => by
    have ih := argsCost_le c A as
    have h1 := Expr.one_le_size a
    have h3 : 50 * c.D + 40 * c.L + 100 ≤ (50 * c.D + 40 * c.L + 100) * a.size :=
      Nat.le_mul_of_pos_right _ h1
    have h2 : KS c A * a.size = KE c A * a.size + (50 * c.D + 40 * c.L + 100) * a.size := by
      simp only [KS]; ring
    simp only [argsCost, argsSize, Nat.mul_add]
    wr_omega

theorem credits_int_le_gc_mul {a : ℤ} {b : ℕ} (hab : (b : ℤ) ≤ a) {X Y : Assn}
    (hXY : X ≤ Y * Assn.gc) : $ a * X ≤ $ (b : ℤ) * Y * Assn.gc := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, a = b + d := ⟨(a - b).toNat, by wr_omega⟩
  subst hd
  rw [← Nat.cast_add]
  exact credits_le_gc_mul (by wr_omega) hXY

theorem sim_call {c : Cfg} {w w' : ℕ} {p Q : Program} {ω : ℕ → Bool} {A k : ℕ}
    (hc : c.Ok w w' p A) (hk : c.OkPos w p) (hQ : GuestOk c Q p)
    (ih : ∀ k' < k, SimOk c w w' p Q ω A k') :
    ∀ (r f : ℕ) (args : List Expr) (gst : State) (o : Outcome)
      (gst' : State), Runs w' Q (wideBits w w' c.h c.D ω) (.call r f args) gst o gst' k →
      WordsOk w' gst → w' ∣ gst.pos → (Stmt.call r f args).regBound ≤ c.R →
      c.R + 2 + stmtDepth (.call r f args) ≤ c.N →
      ∀ F rt hp m : ℕ, F + c.N * c.L < 2 ^ w → rt ≠ 0 → hp ≠ 0 → hp + m < 2 ^ w →
        Sp c * k ≤ m →
        TriPos w p ω (simPre c w w' gst F rt hp m ((KS c A * k : ℕ) : ℤ))
          (c.stmt (.call r f args)) (simPost c w w' o gst' F rt hp m (Sp c * k)) := by
  intro r f args gst o gst' hrun hgw hd hR hN F rt hp m hF hrt hhp hm hSm
  simp only [Stmt.regBound] at hR
  simp only [stmtDepth] at hN
  obtain ⟨vs, body, o₁, st₁, c₁, hvs, hbody, h₁, rfl, rfl, rfl⟩ := runs_call_iff.mp hrun
  obtain ⟨hproc, hbR, hbN⟩ := hQ f body hbody
  have hRN : c.R < c.N := by have := hc.R_N; wr_omega
  have hL := L_lt hF (by wr_omega)
  -- the space
  have hSp : Sp c * (argsSize args + c₁ + 1) = Sp c * (argsSize args) + Sp c * c₁ +
      (c.N * c.L + c.D * (c.L + 2 ^ c.h)) := by simp only [Sp]; ring
  have hNL : c.N * c.L ≤ m := by wr_omega
  have hF' : hp + c.N * c.L < 2 ^ w := by wr_omega
  -- the callee
  have hvs' := evalArgs_lt hgw.1 hgw.2 hvs
  have hvb : ∀ j, vs.getD j 0 < 2 ^ w' := fun j => by
    rw [List.getD_eq_getElem?_getD]
    cases hj : vs[j]? with
    | none => simp
    | some x => simpa using hvs' x (List.mem_of_getElem? hj)
  have hgw0 := wordsOk_startState (pos := gst.pos) hvs' hgw.2
  have hb := ih c₁ (by wr_omega) body (startState vs gst.mem gst.pos) o₁ st₁ h₁ hgw0 hd hbR hbN hp rt
    (hp + c.N * c.L) (m - c.N * c.L) hF' hrt (by wr_omega) (by wr_omega) (by wr_omega)
  -- the host code
  refine TriPos.of_std_family fun ρ₀ n₀ ⟨h0, h1, h2, hn⟩ => ?_
  subst hn
  refine triPos_simInv fun vals g hregs hbv hg _ => ?_
  simp only [Cfg.stmt]
  refine TriPos.seq_std (TriPos.std_of_tri (Tri.assign (r := 4) (EvalsTo.reg 1))
    (keepsPosS_simple trivial trivial) _) ?_
  have hfit : BinOp.add.eval (Function.update ρ₀ 4 (ρ₀ 1) 1) (c.N * c.L) < 2 ^ w := by
    simp only [BinOp.eval, Function.update_of_ne (show (1 : ℕ) ≠ 4 by decide), h1]; wr_omega
  refine TriPos.seq_std (TriPos.std_of_tri (Tri.assign (r := 1)
    (EvalsTo.bin (EvalsTo.reg 1) (EvalsTo.const (by wr_omega)) hfit))
    (keepsPosS_simple trivial trivial) _) ?_
  wr_set ρ₂ := Function.update (Function.update ρ₀ 4 (ρ₀ 1)) 1
    (BinOp.add.eval (Function.update ρ₀ 4 (ρ₀ 1) 1) (c.N * c.L)) with hρ₂
  have e0 : ρ₂ 0 = F := by simp [hρ₂, h0]
  have e1 : ρ₂ 1 = hp + c.N * c.L := by simp [hρ₂, BinOp.eval, h1]
  have e2 : ρ₂ 2 = rt := by simp [hρ₂, h2]
  have e4 : ρ₂ 4 = hp := by simp [hρ₂, h1]
  wr_set Rc := 1 + (4 + (17 * c.L + 18)) + (KS c A * c₁ + (14 * c.L + 30)) with hRc
  have hargs := argsCode_triR hc hgw hg (ρ₀ := ρ₂) e0 e2 e4 hF hF'
    (Assn.free (hp + c.N * c.L) (m - c.N * c.L) * $ (Rc : ℤ)) args 0 vs vals (fun _ => 0) hvs
    (by wr_omega) (by wr_omega) (by wr_omega) hregs hbv (fun _ _ => Nat.two_pow_pos _)
  have hkeep : KeepsPosS w p (c.argsCode 0 args) :=
    keepsPosS_of (argsCode_noRand c 0 args) (argsCode_callsIn c 0 args) hk.keeps
  refine (TriPos.seq (TriPos.of_tri (ω := ω) hargs hkeep (hostPos c w w' gst.pos)) ?_ ?_).conseq
    (fun n ρ => ?_) fun o n ρ => Assn.le_mul_gc _
  · -- the call and the copy
    refine TriPos.of_start fun n₃ ρ₃ _ => ?_
    refine (TriPos.pure_pre (φ := n₃ = hostPos c w w' gst.pos ∧ ∀ r, r ≠ 3 → ρ₃ r = ρ₂ r)
      fun ⟨hn3, hρ3⟩ => TriPos.exists_pre (P := fun u n ρ =>
        ⌜(∀ j < c.R, u j = vals j) ∧ (∀ j < c.N, u j < 2 ^ w') ∧
          ∀ j < c.N, putArgs (fun _ => 0) 0 vs j < 2 ^ w'⌝ *
        (⌜ρ = ρ₃ ∧ n = hostPos c w w' gst.pos⌝ * $ (Rc : ℤ) *
          (wides c.L c.h F c.N u * wides c.L c.h hp c.N (fun j => vs.getD j 0) *
            trie c.L c.h c.D rt g * Assn.free (hp + c.N * c.L) (m - c.N * c.L))))
        fun u => TriPos.pure_pre fun ⟨hu1, hu2, _⟩ => ?_).mono_pre fun n ρ => ?_
    · refine (call_copy hc hk hproc hF hF' (by wr_omega) hNL hb
        (by rw [hρ3 0 (by decide), e0]) (by rw [hρ3 1 (by decide), e1])
        (by rw [hρ3 2 (by decide), e2]) (by rw [hρ3 4 (by decide), e4])
        (fun j hj => by rw [hu1 j hj, hregs j hj]) hu2 (fun j _ => hvb j) hg).mono_post
        fun o n ρ => simPost_mono le_rfl (by wr_omega) rfl
    · simp only [putArgs_zero]
      sep_entail
  · -- the arguments do not return
    intro v n ρ
    sep_entail
  · -- the pre and the credits
    simp only [stdPre]
    rw [mul_assoc]
    refine Assn.pure_mul_le.mpr fun ⟨hρ, hn⟩ => ?_
    have hfree : Assn.free hp m = wides c.L c.h hp c.N (fun _ => 0) *
        Assn.free (hp + c.N * c.L) (m - c.N * c.L) := by
      rw [← free_eq_wides, ← Assn.free_add']
      congr 1; wr_omega
    rw [pure_of hn, pure_of (show ∀ r, r ≠ 3 → ρ r = ρ₂ r from fun r _ => by rw [hρ]), one_mul,
      one_mul, hfree]
    have hAC := argsCost_le c A args
    have hKS : 31 * c.L + 70 ≤ KS c A := by simp only [KS, KE]; wr_omega
    have hKk : KS c A * (argsSize args + c₁ + 1) = KS c A * argsSize args + KS c A * c₁ +
        KS c A := by ring
    rw [show ($ 1 * ($ ((argsCost c A args : ℕ) : ℤ) * (wides c.L c.h F c.N vals *
        wides c.L c.h hp c.N (fun _ => 0) * trie c.L c.h c.D rt g *
        (Assn.free (hp + c.N * c.L) (m - c.N * c.L) * $ (Rc : ℤ)))) : Assn) =
        $ ((1 + argsCost c A args + Rc : ℕ) : ℤ) * (wides c.L c.h F c.N vals *
        trie c.L c.h c.D rt g * (wides c.L c.h hp c.N (fun _ => 0) *
        Assn.free (hp + c.N * c.L) (m - c.N * c.L))) by
      simp only [credits_nat_add, Nat.cast_one]; ac_rfl]
    refine credits_int_le_gc_mul ?_ (Assn.le_mul_gc _)
    have hle : 1 + argsCost c A args + Rc + 8 ≤ KS c A * (argsSize args + c₁ + 1) := by wr_omega
    simp only [Expr.size]
    generalize KS c A * (argsSize args + c₁ + 1) = K at hle ⊢
    generalize 1 + argsCost c A args + Rc = X at hle ⊢
    wr_omega

/-! ### Every statement -/

/-- **The simulation of a guest statement**, for every cost. -/
theorem stmt_sim {c : Cfg} {w w' : ℕ} {p Q : Program} {ω : ℕ → Bool} {A : ℕ}
    (hc : c.Ok w w' p A) (hk : c.OkPos w p) (hW : c.OkW w') (hLB : c.L + 2 ^ c.h < 2 ^ w)
    (hQ : GuestOk c Q p) : ∀ k, SimOk c w w' p Q ω A k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro s gst o gst' hrun hgw hd hR hN F rt hp m hF hrt hhp hm hSm
  have hSp1 : c.D * (c.L + 2 ^ c.h) ≤ Sp c := by simp only [Sp]; wr_omega
  cases s with
  | nop =>
    obtain ⟨rfl, rfl, rfl⟩ := runs_nop_iff.mp hrun
    exact sim_nop
  | assign r e =>
    obtain ⟨v, he, rfl, rfl, rfl⟩ := runs_assign_iff.mp hrun
    exact sim_assign hc hk hgw he hR hN hF
  | store a e =>
    obtain ⟨x, v, ha, he, rfl, rfl, rfl⟩ := runs_store_iff.mp hrun
    exact sim_store hc hk hLB hgw ha he hR hN hF hrt hhp hm
      (le_trans hSp1 (Nat.le_mul_of_pos_right _ (by wr_omega))) hSm
  | ret e =>
    obtain ⟨v, he, rfl, rfl, rfl⟩ := runs_ret_iff.mp hrun
    exact sim_ret hc hk hgw he hR hN hF
  | rand r =>
    obtain ⟨rfl, rfl, rfl⟩ := runs_rand_iff.mp hrun
    exact sim_rand hc hW hR (by have := hc.R_N; wr_omega) hd hF
  | seq s t => exact sim_seq ih s t gst o gst' hrun hgw hd hR hN F rt hp m hF hrt hhp hm hSm
  | cond e s t =>
    exact sim_cond hc hk ih e s t gst o gst' hrun hgw hd hR hN F rt hp m hF hrt hhp hm hSm
  | loop e b =>
    exact sim_loop hc hk ih e b gst o gst' hrun hgw hd hR hN F rt hp m hF hrt hhp hm hSm
  | call r f args =>
    exact sim_call hc hk hQ ih r f args gst o gst' hrun hgw hd hR hN F rt hp m hF hrt hhp hm hSm

end WordRAM.Wide
