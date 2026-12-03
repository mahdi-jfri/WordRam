module

public import WordRAM.Wide.SimulateStmt

/-!
# The pieces of a call

* `argsCode_triR`: the code of the arguments puts their values into the slots of the frame of
  the callee.
* `TriPos.call_body`: a call of a procedure whose body is proved with `TriPos`.
* `proc_sim`: the code of a guest procedure ends with its value in slot `R` of its frame, and
  returns the heap pointer, given the simulation of its body.

This file is a step of the proof of `wide_runsTo` (`WordRAM/Wide/Theorem.lean`). A user of the
main theorem does not need it.
-/

@[expose] public section

open WordRAM.Sep

namespace WordRAM.Wide

/-- The cost of the code of the arguments. -/
def argsCost (c : Cfg) (A : ℕ) : List Expr → ℕ
  | [] => 1
  | a :: as => 2 + KE c A * a.size + (17 * c.L + 18) + argsCost c A as

/-- The callee frame after the arguments from slot `i` on: `vs` there, `cv` elsewhere. -/
def putArgs (cv : ℕ → ℕ) (i : ℕ) (vs : List ℕ) (j : ℕ) : ℕ :=
  if j < i then cv j else vs.getD (j - i) (cv j)

theorem putArgs_nil (cv : ℕ → ℕ) (i : ℕ) : putArgs cv i [] = cv := by
  ext j; simp [putArgs]

theorem putArgs_cons (cv : ℕ → ℕ) (i v : ℕ) (vs : List ℕ) :
    putArgs (Function.update cv i v) (i + 1) vs = putArgs cv i (v :: vs) := by
  ext j
  simp only [putArgs]
  rcases lt_trichotomy j i with hj | rfl | hj
  · rw [ite_eq_left (by wr_omega), ite_eq_left hj, Function.update_of_ne (by wr_omega)]
  · simp
  · rw [ite_eq_right (by wr_omega), ite_eq_right (by wr_omega), Function.update_of_ne (by wr_omega),
      show j - i = (j - (i + 1)) + 1 by wr_omega, List.getD_cons_succ]

/-- **The code of the arguments.** With the caller frame at `F` (register `0`) and the callee
frame at `F'` (register `4`), `argsCode i args` writes the values `vs` of `args` into slots
`i, i + 1, …` of the callee frame. It changes the caller frame only from slot `R` on. -/
theorem argsCode_triR {c : Cfg} {w w' : ℕ} {p : Program} {A : ℕ} (hc : c.Ok w w' p A)
    {gst : State} (hgw : WordsOk w' gst) {g : ℕ → ℕ} (hg : ∀ a < 2 ^ w', g a = gst.mem a)
    {ρ₀ : Regs} {F F' rt : ℕ} (h0 : ρ₀ 0 = F) (h2 : ρ₀ 2 = rt) (h4 : ρ₀ 4 = F')
    (hF : F + c.N * c.L < 2 ^ w) (hF' : F' + c.N * c.L < 2 ^ w) (X : Assn) :
    ∀ (args : List Expr) (i : ℕ) (vs : List ℕ) (vals cv : ℕ → ℕ),
      evalArgs w' gst args = some vs → argsRegBound args ≤ c.R →
      c.R + 2 + argsDepth args ≤ c.N → i + args.length ≤ c.N →
      (∀ j < c.R, vals j = gst.regs j) → (∀ j < c.N, vals j < 2 ^ w') →
      (∀ j < c.N, cv j < 2 ^ w') →
      TriR w p ρ₀ ($ ((argsCost c A args : ℕ) : ℤ) *
          (wides c.L c.h F c.N vals * wides c.L c.h F' c.N cv * trie c.L c.h c.D rt g * X))
        (c.argsCode i args)
        (⨆ u : ℕ → ℕ, ⌜(∀ j < c.R, u j = vals j) ∧ (∀ j < c.N, u j < 2 ^ w') ∧
          ∀ j < c.N, putArgs cv i vs j < 2 ^ w'⌝ *
          (wides c.L c.h F c.N u * wides c.L c.h F' c.N (putArgs cv i vs) *
            trie c.L c.h c.D rt g * X)) := by
  have hL := L_lt hF (by have := hc.R_N; wr_omega)
  have hRN : c.R < c.N := by have := hc.R_N; wr_omega
  obtain ⟨hR1, hR2, -⟩ := slot_bounds hF hRN
  intro args
  induction args with
  | nil =>
    intro i vs vals cv hvs _ _ _ hregs hb hcv
    obtain rfl : vs = [] := by simpa [evalArgs] using hvs.symm
    rw [putArgs_nil]
    refine TriR.of_std (c := 1) (k := 1)
      (H := wides c.L c.h F c.N vals * wides c.L c.h F' c.N cv * trie c.L c.h c.D rt g * X)
      (fun ρ₁ _ => Tri.nop) le_rfl |>.conseq (le_of_eq' (by simp [argsCost])) ?_
    sep_entail
  | cons a as ih =>
    intro i vs vals cv hvs hR hN hi hregs hb hcv
    obtain ⟨v, vs', ha, has, rfl⟩ : ∃ v vs', a.eval w' gst = some v ∧
        evalArgs w' gst as = some vs' ∧ vs = v :: vs' := by
      simp only [evalArgs] at hvs
      cases h1 : a.eval w' gst with
      | none => rw [h1] at hvs; simp at hvs
      | some v =>
        cases h2 : evalArgs w' gst as with
        | none => rw [h1, h2] at hvs; simp at hvs
        | some vs' => rw [h1, h2] at hvs; exact ⟨v, vs', rfl, rfl, (Option.some.inj hvs).symm⟩
    simp only [argsRegBound] at hR
    simp only [argsDepth] at hN
    simp only [List.length_cons] at hi
    have hvw : v < 2 ^ w' := Expr.eval_lt hgw.1 hgw.2 ha
    have hiN : i < c.N := by wr_omega
    obtain ⟨hi1, hi2, -⟩ := slot_bounds hF' hiN
    have hE := expr_sim hc hgw hg (ρ₀ := ρ₀) (by rw [h0]; exact hF) a v c.R (c.R + 1) vals ha
      (by wr_omega) le_rfl (by wr_omega) (by wr_omega) hregs hb
    rw [h0, h2] at hE
    have hE' : TriR w p ρ₀ ($ ((KE c A * a.size : ℕ) : ℤ) *
        (wides c.L c.h F c.N vals * trie c.L c.h c.D rt g) * (wides c.L c.h F' c.N cv * X))
        (c.expr c.R (c.R + 1) a)
        (⨆ u : ℕ → ℕ, ⌜u c.R = v ∧ (∀ j < c.R, u j = vals j) ∧ ∀ j < c.N, u j < 2 ^ w'⌝ *
          (wides c.L c.h F c.N u * trie c.L c.h c.D rt g * (wides c.L c.h F' c.N cv * X))) :=
      (hE.frame _).conseq (Assn.le_mul_gc _)
        (le_of_eq' (by rw [exprPost, Assn.iSup_mul]; simp only [mul_assoc]))
    have hfirst := TriR.seq_ex (k := ((17 * c.L + 18 : ℕ) : ℤ))
      (Q := ⨆ u : ℕ → ℕ, ⌜(∀ j < c.R, u j = vals j) ∧ ∀ j < c.N, u j < 2 ^ w'⌝ *
        (wides c.L c.h F c.N u * wides c.L c.h F' c.N (Function.update cv i v) *
          trie c.L c.h c.D rt g * X))
      hE' fun vals1 ⟨h1d, h1lt, h1b⟩ => by
      have hcp := copyS_triR hc (ρ₀ := ρ₀) (fr := 0) (s := c.R) (fr' := 4) (s' := i) (by decide)
        (by decide) (length_limbsOf c.L c.h (vals1 c.R)) (length_limbsOf c.L c.h (cv i)) hR1
        (by rw [h0]; exact hR2) hi1 (by rw [h4]; exact hi2) hL
        (widesEx c.L c.h F c.N vals1 {c.R} * widesEx c.L c.h F' c.N cv {i} *
          trie c.L c.h c.D rt g * X)
      rw [h0, h4] at hcp
      refine hcp.conseq ?_ ?_
      · rw [wides_one hRN, wides_one (F := F') hiN]
        sep_entail
      · rw [← wides_put_one (F := F') hiN, h1d]
        simp only [wides_one (F := F) hRN]
        sep_entail
    have hrest : ∀ u, ((∀ j < c.R, u j = vals j) ∧ ∀ j < c.N, u j < 2 ^ w') →
        TriR w p ρ₀ ((wides c.L c.h F c.N u * wides c.L c.h F' c.N (Function.update cv i v) *
          trie c.L c.h c.D rt g * X) * $ ((argsCost c A as : ℕ) : ℤ)) (c.argsCode (i + 1) as)
        (⨆ u' : ℕ → ℕ, ⌜(∀ j < c.R, u' j = vals j) ∧ (∀ j < c.N, u' j < 2 ^ w') ∧
          ∀ j < c.N, putArgs cv i (v :: vs') j < 2 ^ w'⌝ *
          (wides c.L c.h F c.N u' * wides c.L c.h F' c.N (putArgs cv i (v :: vs')) *
            trie c.L c.h c.D rt g * X)) := fun u ⟨hu1, hu2⟩ => by
      have hcv1 : ∀ j < c.N, Function.update cv i v j < 2 ^ w' := fun j hj => by
        by_cases hji : j = i
        · subst hji; simpa
        · rw [Function.update_of_ne hji]; exact hcv j hj
      refine (ih (i + 1) vs' u (Function.update cv i v) has (le_of_max_le_right hR) (by wr_omega) (by wr_omega)
        (fun j hj => (hu1 j hj).trans (hregs j hj)) hu2 hcv1).conseq
        (le_of_eq' (mul_comm _ _)) ?_
      rw [putArgs_cons]
      sep_entail
    refine (TriR.seq_ex (k := ((argsCost c A as : ℕ) : ℤ)) hfirst hrest).conseq ?_
      (Assn.le_mul_gc _)
    rw [show argsCost c A (a :: as) = 1 + (1 + KE c A * a.size + (17 * c.L + 18)) +
      argsCost c A as by simp only [argsCost]; ring]
    sep_entail

/-! ### A call of a procedure proved with `TriPos` -/

/-- **A call** of procedure `f` whose body is proved with `TriPos` from the arguments `vs`. -/
theorem TriPos.call_body {w : ℕ} {p : Program} {ω : ℕ → Bool} {f r : ℕ} {args : List Expr}
    {body : Stmt} {vs : List ℕ} {ρ : Regs} {c : ℤ} {Fr : Assn} {P : ℕ → Assn}
    {Qv : ℕ → ℕ → Assn} (hproc : p.procs[f]? = some body)
    (hbody : TriPos w p ω (fun n ρ => ⌜ρ = argRegs vs⌝ * P n) body (fun o n _ => Qv o.value n))
    (hargs : ∀ n, EvalsArgs w ρ (P n * Fr) args vs) :
    TriPos w p ω (fun n ρ' => ⌜ρ' = ρ⌝ * $ c * (P n * Fr)) (.call r f args)
      (fun o n ρ' => ⨆ v, ⌜o = .normal ∧ ρ' = Function.update ρ r v⌝ *
        $ (c - (argsSize args + 1)) * (Qv v n * Fr)) := by
  let S : SpecPos Unit := ⟨fun _ args' n => ⌜args' = vs⌝ * P n, fun _ _ v n => Qv v n⟩
  have hf : MeetsPos w p ω f S := ⟨body, hproc, fun _ args' => hbody.mono_pre fun n ρ' => by
    show ⌜ρ' = argRegs args'⌝ * (⌜args' = vs⌝ * P n) ≤ _
    rw [mul_left_comm]
    exact Assn.pure_mul_le.mpr fun h => by subst h; exact le_rfl⟩
  have hp1 : ∀ n, (⌜vs = vs⌝ * P n : Assn) = P n := fun n => by simp
  have hc := TriPos.call (S := S) (x := ()) (vs := vs) (r := r) (c := c) (F := Fr) (ρ := ρ) hf
    fun n => by
      show EvalsArgs w ρ ((⌜vs = vs⌝ * P n) * Fr) args vs
      rw [hp1]; exact hargs n
  refine (hc.mono_pre fun n ρ' => le_of_eq ?_).mono_post fun o n ρ' => le_of_eq rfl
  show _ = ⌜ρ' = ρ⌝ * $ c * ((⌜vs = vs⌝ * P n) * Fr)
  rw [hp1]

/-! ### The code of a guest procedure -/

/-- The post of the code of a guest procedure: it returns the new heap pointer `u`, and slot `R`
of its frame holds the value `val` that the guest procedure returns. -/
def procPost (c : Cfg) (w w' : ℕ) (st₁ : State) (val : ℕ) (F rt hp m S : ℕ) (u n : ℕ) : Assn :=
  ⌜n = hostPos c w w' st₁.pos ∧ hp ≤ u ∧ u ≤ hp + S⌝ *
    simInv c w' st₁ F rt u (hp + m - u) fun x => x = val

/-- The pre of the code of a guest procedure. -/
def procPre (c : Cfg) (w w' : ℕ) (gst : State) (F rt hp m C : ℕ) (n : ℕ) : Assn :=
  ⌜n = hostPos c w w' gst.pos⌝ * $ ((C + (14 * c.L + 30) : ℕ) : ℤ) *
    simInv c w' gst F rt hp m fun _ => True

theorem le_iSup_pure_gc {α : Sort*} {φ : α → Prop} {X : α → Assn} {Y : Assn} (a : α) (ha : φ a)
    (h : Y ≤ X a * Assn.gc) : Y ≤ (⨆ a, ⌜φ a⌝ * X a) * Assn.gc :=
  le_trans h (Assn.mul_le_mul_of_le (Assn.le_iSup_of a (Assn.le_pure_mul ha le_rfl)) le_rfl)

theorem credits_four (a b d : ℕ) (Y : Assn) :
    ($ 1 * ($ (a : ℤ) * ($ (b : ℤ) * Y) * $ (d : ℤ)) : Assn) = $ ((1 + a + b + d : ℕ) : ℤ) * Y := by
  simp only [credits_nat_add, Nat.cast_one]; ac_rfl

theorem argRegs_three (a b d : ℕ) :
    argRegs [a, b, d] 0 = a ∧ argRegs [a, b, d] 1 = b ∧ argRegs [a, b, d] 2 = d := by
  simp [argRegs]

/-- **The code of a guest procedure**, from the simulation of its body. -/
theorem proc_sim {c : Cfg} {w w' : ℕ} {p : Program} {ω : ℕ → Bool} {A : ℕ}
    (hc : c.Ok w w' p A) (hk : c.OkPos w p) {body : Stmt} {gst st₁ : State} {o₁ : Outcome}
    {F rt hp m S C : ℕ} (hF : F + c.N * c.L < 2 ^ w)
    (hbody : TriPos w p ω (simPre c w w' gst F rt hp m (C : ℤ)) (c.stmt body)
      (simPost c w w' o₁ st₁ F rt hp m S)) :
    TriPos w p ω (fun n ρ => ⌜ρ = argRegs [F, hp, rt]⌝ * procPre c w w' gst F rt hp m C n)
      (c.proc body) (fun o n _ => procPost c w w' st₁ o₁.value F rt hp m S o.value n) := by
  have hL := L_lt hF (by have := hc.R_N; wr_omega)
  have hRN : c.R < c.N := by have := hc.R_N; wr_omega
  obtain ⟨hR1, hR2, -⟩ := slot_bounds hF hRN
  have hw1 : 1 < 2 ^ w := by have := hc.h_lt; exact Nat.one_lt_two_pow (by wr_omega)
  obtain ⟨a0, a1, a2⟩ := argRegs_three F hp rt
  refine (TriPos.seq (R := fun o n ρ => simPost c w w' o₁ st₁ F rt hp m S o n ρ *
      $ ((14 * c.L + 29 : ℕ) : ℤ)) (hbody.frame _) ?_ ?_).mono_pre fun n ρ => ?_
  · -- a normal end of the body: slot `R` gets `0`, then `ret hp'`
    cases o₁ with
    | returned v =>
      refine (TriPos.pure_pre (φ := False) (P := fun _ _ => 1) fun h => h.elim).mono_pre
        fun n ρ => ?_
      simp only [simPost, simPostR, outRel]
      sep_entail
    | normal =>
      refine (TriPos.exists_pre fun hp' => TriPos.pure_pre (φ := hp ≤ hp' ∧ hp' ≤ hp + S)
        (P := fun n ρ => ⌜(ρ 0 = F ∧ ρ 1 = hp' ∧ ρ 2 = rt) ∧ n = hostPos c w w' st₁.pos⌝ *
          $ ((14 * c.L + 29 : ℕ) : ℤ) * simInv c w' st₁ F rt hp' (hp + m - hp') fun _ => True)
        fun ⟨h1, h2⟩ => TriPos.of_std_family fun ρ₀ n₀ ⟨⟨e0, e1, e2⟩, hn⟩ => ?_).mono_pre
          fun n ρ => ?_
      · have hkeep : KeepsPosS w p
            (.seq (.call 3 c.fl [c.slot 0 c.R, .const c.L, .const 0]) (.ret (.reg 1))) :=
          keepsPosS_of (K := c.hostSet) ⟨trivial, trivial⟩
            ⟨show c.fl ∈ c.hostSet from Or.inr (Or.inl rfl), trivial⟩ hk.keeps
        refine ((TriPos.of_tri (ω := ω) (P := fun ρ => ⌜ρ = ρ₀⌝ * ($ ((14 * c.L + 29 : ℕ) : ℤ) *
            simInv c w' st₁ F rt hp' (hp + m - hp') fun _ => True))
          (Q := fun o _ => ⌜o = .returned hp'⌝ *
            simInv c w' st₁ F rt hp' (hp + m - hp') fun x => x = 0) ?_ hkeep n₀).mono_pre
            fun n ρ => le_of_eq ?_).mono_post fun o n ρ => ?_
        · refine tri_simInv fun vals g hregs hb hg _ => ?_
          have hX : TriR w p ρ₀ ($ ((6 : ℕ) : ℤ) * ($ ((14 * c.L + 10 : ℕ) : ℤ) *
              (wides c.L c.h F c.N vals * trie c.L c.h c.D rt g *
                Assn.free hp' (hp + m - hp'))))
              (.call 3 c.fl [c.slot 0 c.R, .const c.L, .const 0])
              (⨆ u : ℕ → ℕ, ⌜u c.R = 0 ∧ (∀ i < c.R, u i = vals i) ∧ ∀ i < c.N, u i < 2 ^ w'⌝ *
                (wides c.L c.h F c.N u * trie c.L c.h c.D rt g *
                  Assn.free hp' (hp + m - hp'))) := by
            refine TriR.call hc.hfl (x := (limbsOf c.L c.h (vals c.R), 0))
              (vs := [F + c.R * c.L, c.L, 0])
              (Fr := widesEx c.L c.h F c.N vals {c.R} * trie c.L c.h c.D rt g *
                Assn.free hp' (hp + m - hp'))
              (fun ρ hρ => EvalsArgs.cons (evalsTo_slot (ρ₀ := ρ₀) c (hρ 0 (by decide)) hR1
                (by rw [e0]; exact hR2) |>.congr_val (by rw [e0]))
                (EvalsArgs.cons (EvalsTo.const hL)
                  (EvalsArgs.cons (EvalsTo.const (by positivity)) EvalsArgs.nil))) ?_ ?_
            · simp only [Spec.withCost, WordRAM.Std.fillSpec]
              rw [wides_one hRN]
              sep_entail
            · intro r'
              simp only [Spec.withCost, WordRAM.Std.fillSpec]
              rw [Assn.iSup_mul]
              refine Assn.iSup_le_iff'.2 fun a => ?_
              rw [mul_assoc]
              refine Assn.pure_mul_le.mpr fun hh => ?_
              obtain rfl : a = F + c.R * c.L := (List.cons.inj hh.1).1.symm
              refine le_iSup_pure_gc (Function.update vals c.R 0) ⟨by simp, fun i hi =>
                  Function.update_of_ne (by wr_omega) _ _, fun i hi => by
                    by_cases hi' : i = c.R
                    · subst hi'; simp
                    · rw [Function.update_of_ne hi']; exact hb i hi⟩ ?_
              rw [← wides_put_one hRN, length_limbsOf, ← limbsOf_zero]
              sep_entail
          refine (TriR.seq_tri (k := ((2 : ℕ) : ℤ)) hX fun u ⟨hu0, hu1, hu2⟩ ρ₁ hρ₁ => ?_).conseq
            (fun ρ => ?_) fun o ρ => Assn.le_mul_gc _
          · refine (Tri.ret (EvalsTo.reg 1)).conseq (fun ρ => Assn.le_mul_gc _) fun o ρ => ?_
            have e1' : ρ₁ 1 = hp' := by rw [hρ₁ 1 (by decide), e1]
            simp only [simInv, Expr.size, e1']
            sep_entail
          · sep_entail
        · simp only [stdPre]; rw [Assn.pure_and]; ac_rfl
        · simp only [procPost]
          sep_entail
      · simp only [simPost, simPostR, retφ, outRel]
        sep_entail
  · -- a return in the body
    intro u n ρ
    simp only [simPost, simPostR]
    rw [mul_assoc, Assn.iSup_mul, Assn.mul_iSup]
    refine iSup_le fun hp' => ?_
    rw [mul_left_comm, mul_assoc]
    refine Assn.pure_mul_le.mpr fun hh => ?_
    rw [mul_left_comm]
    refine Assn.pure_mul_le.mpr fun hn => ?_
    obtain ⟨h1, h2, _, _, h5⟩ := hh
    cases o₁ with
    | normal => exact absurd h5 (by simp [outRel])
    | returned v =>
      simp only [outRel] at h5
      subst h5
      simp only [procPost, Outcome.value, retφ]
      refine le_trans (Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (by positivity))) ?_
      refine le_trans ?_ (le_of_eq (mul_assoc _ _ _).symm)
      exact Assn.le_pure_mul ⟨hn, h1, h2⟩ le_rfl
  · simp only [procPre, simPre]
    sep_entail

end WordRAM.Wide
