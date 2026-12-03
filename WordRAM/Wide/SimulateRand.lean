module

public import WordRAM.Wide.SimulateExpr
public import WordRAM.Wide.Pos
public import WordRAM.Coins

/-!
# The code of `rand`

A guest `rand r` reads `w'` bits of the guest sequence. The host reads `D` words of its own
sequence, and keeps the low `bits j` bits of word `j` as limb `j` of slot `r`. The guest sequence
is `wideBits w w' h D ω`, so these are the same bits: `limbsOf_readWord_wideBits`.

The host code is proved with `TriPos`, in a standard form that names the registers and the
position before and after: `⌜ρ' = ρ ∧ n = P⌝ * $ k * H`.

This file is a step of the proof of `wide_runsTo` (`WordRAM/Wide/Theorem.lean`). A user of the
main theorem does not need it.
-/

@[expose] public section

open WordRAM.Sep

namespace WordRAM.Wide

/-! ### `TriPos` in the standard form -/

section Std

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-- The pre of the standard form: registers `ρ`, position `P`, credits `k`, cells `H`. -/
def stdPre (ρ : Regs) (P : ℕ) (k : ℤ) (H : Assn) : ℕ → Regs → Assn :=
  fun n ρ' => ⌜ρ' = ρ ∧ n = P⌝ * $ k * H

/-- The post of the standard form: a normal end with registers `ρ`, position `P`. -/
def stdPost (ρ : Regs) (P : ℕ) (k : ℤ) (H : Assn) : Outcome → ℕ → Regs → Assn :=
  fun o n ρ' => ⌜o = .normal ∧ ρ' = ρ ∧ n = P⌝ * $ k * H

/-- A `Tri` in the standard form, of a statement that keeps the position. -/
theorem TriPos.std_of_tri {s : Stmt} {ρ ρ₁ : Regs} {k k₁ : ℤ} {H H₁ : Assn}
    (ht : Tri w p (fun ρ' => ⌜ρ' = ρ⌝ * $ k * H) s
      (fun o ρ' => ⌜o = .normal ∧ ρ' = ρ₁⌝ * $ k₁ * H₁)) (hk : KeepsPosS w p s) (P : ℕ) :
    TriPos w p ω (stdPre ρ P k H) s (stdPost ρ₁ P k₁ H₁) := by
  refine (TriPos.of_tri (ω := ω) ht hk P).mono_pre (fun n ρ' => le_of_eq ?_) |>.mono_post
    fun o n ρ' => le_of_eq ?_
  · simp only [stdPre, Assn.pure_and, mul_assoc]; ac_rfl
  · simp only [stdPost, Assn.pure_and, mul_assoc]; ac_rfl

/-- A sequence in the standard form. -/
theorem TriPos.seq_std {s t : Stmt} {ρ ρ₁ : Regs} {P P₁ : ℕ} {k k₁ : ℤ} {H H₁ : Assn}
    {Q : Outcome → ℕ → Regs → Assn}
    (h₁ : TriPos w p ω (stdPre ρ P (k - 1) H) s (stdPost ρ₁ P₁ k₁ H₁))
    (h₂ : TriPos w p ω (stdPre ρ₁ P₁ k₁ H₁) t Q) :
    TriPos w p ω (stdPre ρ P k H) (.seq s t) Q := by
  refine (TriPos.seq_normal (R := stdPre ρ₁ P₁ k₁ H₁) (h₁.mono_post fun o n ρ' => le_of_eq ?_)
    h₂).mono_pre fun n ρ' => le_of_eq ?_
  · simp only [stdPost, stdPre, Assn.pure_and, mul_assoc]
  · simp only [stdPre]; rw [credits_split k]; ac_rfl

/-- The frame rule in the standard form. -/
theorem TriPos.frame_std {s : Stmt} {ρ ρ₁ : Regs} {P P₁ : ℕ} {k k₁ : ℤ} {H H₁ : Assn}
    (ht : TriPos w p ω (stdPre ρ P k H) s (stdPost ρ₁ P₁ k₁ H₁)) (R : Assn) :
    TriPos w p ω (stdPre ρ P k (R * H)) s (stdPost ρ₁ P₁ k₁ (R * H₁)) := by
  refine ((ht.frame R).mono_pre fun n ρ' => le_of_eq ?_).mono_post fun o n ρ' => le_of_eq ?_
  · simp only [stdPre]; ac_rfl
  · simp only [stdPost]; ac_rfl

/-- `rand` in the standard form. -/
theorem TriPos.rand_std {ρ : Regs} {P : ℕ} {k : ℤ} {H : Assn} (r : ℕ) :
    TriPos w p ω (stdPre ρ P k H) (.rand r)
      (stdPost (Function.update ρ r (readWord ω P w)) (P + w) (k - 1) H) :=
  (TriPos.rand (ρ := ρ) (c := k) (H := H) (r := r) (n₀ := P)).mono_post fun o n ρ' =>
    le_of_eq (by simp only [stdPost]; congr 3; ext; tauto)

/-- Statements without `rand` and calls keep the position. -/
theorem keepsPosS_simple {s : Stmt} (hs : s.NoRand) (hc : s.CallsIn ∅) : KeepsPosS w p s :=
  keepsPosS_of hs hc fun _ hf => absurd hf (Set.notMem_empty _)

/-- A pre whose registers and position satisfy `φ`: it is enough to prove the standard form for
each of them. -/
theorem TriPos.of_std_family {s : Stmt} {φ : ℕ → Regs → Prop} {k : ℤ} {H : Assn}
    {Q : Outcome → ℕ → Regs → Assn} (ht : ∀ ρ₀ n₀, φ n₀ ρ₀ → TriPos w p ω (stdPre ρ₀ n₀ k H) s Q) :
    TriPos w p ω (fun n ρ => ⌜φ n ρ⌝ * $ k * H) s Q := by
  refine TriPos.of_start fun n₀ ρ₀ _ => ?_
  have h := TriPos.pure_pre (φ := φ n₀ ρ₀) (P := stdPre ρ₀ n₀ k H) (s := s) (Q := Q) (ω := ω)
    (ht ρ₀ n₀)
  refine h.mono_pre fun n ρ => ?_
  simp only [stdPre]
  sep_entail

end Std

/-! ### The bits of a guest word -/

theorem readWord_congr' {ω ω' : ℕ → Bool} {P P' : ℕ} :
    ∀ {n : ℕ}, (∀ t < n, ω (P + t) = ω' (P' + t)) → readWord ω P n = readWord ω' P' n := by
  intro n
  induction n generalizing P P' with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    rw [readWord_succ, readWord_succ, show ω P = ω' P' by simpa using h 0 (by wr_omega),
      ih (P := P + 1) (P' := P' + 1) fun t ht => by
        rw [show P + 1 + t = P + (t + 1) by wr_omega, show P' + 1 + t = P' + (t + 1) by wr_omega]
        exact h (t + 1) (by wr_omega)]

/-- The low `a` bits of a word read from `ω` are the first `a` bits. -/
theorem readWord_div_mod {ω : ℕ → Bool} {P a b n : ℕ} (hab : a + b ≤ n) :
    readWord ω P n / 2 ^ a % 2 ^ b = readWord ω (P + a) b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [show a + b + d = a + (b + d) by ring, readWord_add, readWord_add ω (P + a) b d,
    Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt (readWord_lt _ _ _), zero_add, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (readWord_lt _ _ _)]

theorem bits_le {c : Cfg} (htop : c.top ≤ c.h) (j : ℕ) : c.bits j ≤ c.h := by
  unfold Cfg.bits; split_ifs <;> wr_omega

/-- The sizes of a guest word: `D` limbs, the last of `top` bits. -/
structure Cfg.OkW (c : Cfg) (w' : ℕ) : Prop where
  w'_eq : w' = (c.D - 1) * c.h + c.top
  one_le_top : 1 ≤ c.top
  top_le : c.top ≤ c.h

/-- Limb `j` of guest word number `m` of `wideBits` is the low `bits j` bits of host word
`m * D + j`. -/
theorem limb_readWord_wideBits {c : Cfg} {w w' : ℕ} (hW : c.OkW w') (hh : 1 ≤ c.h)
    (hD : 1 ≤ c.D) (hhw : c.h < w) (ω : ℕ → Bool) (m : ℕ) {j : ℕ} (hj : j < c.D) :
    readWord (wideBits w w' c.h c.D ω) (m * w') w' / 2 ^ (c.h * j) % 2 ^ c.h =
      readWord ω (m * (c.D * w) + j * w) w % 2 ^ c.bits j := by
  have hb := bits_le hW.top_le j
  have hjw : c.h * j + c.bits j ≤ w' := by
    rw [hW.w'_eq]; unfold Cfg.bits
    split_ifs with h1
    · rw [show j = c.D - 1 by wr_omega]; ring_nf; wr_omega
    · have : j + 1 < c.D := by wr_omega
      have h2 : c.h * (j + 1) ≤ (c.D - 1) * c.h := by
        rw [mul_comm]; exact Nat.mul_le_mul_right _ (by wr_omega)
      have := hW.one_le_top
      rw [Nat.mul_add_one] at h2; wr_omega
  rw [readWord_mod _ _ (hb.trans hhw.le)]
  -- the limb is the next `bits j` bits, then zeros up to `h`
  have e1 : readWord (wideBits w w' c.h c.D ω) (m * w') w' / 2 ^ (c.h * j) % 2 ^ c.h =
      readWord (wideBits w w' c.h c.D ω) (m * w' + c.h * j) (c.bits j) := by
    by_cases hbh : c.bits j = c.h
    · rw [readWord_div_mod (b := c.h) (by wr_omega), hbh]
    · have hlast : c.h * j + c.bits j = w' := by
        rw [hW.w'_eq]; unfold Cfg.bits at hbh ⊢
        split_ifs at hbh ⊢ with h1
        · rw [show j = c.D - 1 by wr_omega]; ring
        · exact absurd rfl hbh
      rw [← readWord_div_mod (a := c.h * j) (b := c.bits j) hjw]
      have hX : readWord (wideBits w w' c.h c.D ω) (m * w') w' / 2 ^ (c.h * j) < 2 ^ c.bits j := by
        rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, add_comm, hlast]
        exact readWord_lt _ _ _
      rw [Nat.mod_eq_of_lt hX, Nat.mod_eq_of_lt (hX.trans_le (Nat.pow_le_pow_right (by norm_num) hb))]
  rw [e1]
  have hw'pos : 0 < w' := by have := hW.one_le_top; rw [hW.w'_eq]; wr_omega
  refine readWord_congr' fun t ht => ?_
  · simp only [wideBits, wideBit]
    have hlt : c.h * j + t < w' := by wr_omega
    rw [show m * w' + c.h * j + t = (c.h * j + t) + w' * m by ring, Nat.add_mul_div_left _ _ hw'pos,
      Nat.div_eq_of_lt hlt, zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    have h1 : (c.h * j + t) / c.h = j := by
      rw [add_comm, Nat.add_mul_div_left _ _ (by wr_omega), Nat.div_eq_of_lt (by wr_omega), zero_add]
    have h2 : (c.h * j + t) % c.h = t := by
      rw [add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by wr_omega)]
    rw [h1, h2]

/-! ### The host code -/

/-- The limbs that `randFrom r j n` writes, from position `P`. -/
def randLimbs (c : Cfg) (w : ℕ) (ω : ℕ → Bool) (P j n : ℕ) : List ℕ :=
  (List.range n).map fun i => readWord ω (P + i * w) w % 2 ^ c.bits (j + i)

theorem randLimbs_succ (c : Cfg) (w : ℕ) (ω : ℕ → Bool) (P j n : ℕ) :
    randLimbs c w ω P j (n + 1) =
      readWord ω P w % 2 ^ c.bits j :: randLimbs c w ω (P + w) (j + 1) n := by
  simp only [randLimbs, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · simp
  · refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp, Nat.succ_eq_add_one]
    congr 2
    · ring
    · congr 1; ring

/-- The post of `randFrom`: a normal end at position `P'`, only register `5` changed. -/
def randPost (ρ : Regs) (P' : ℕ) (k : ℤ) (H : Assn) : Outcome → ℕ → Regs → Assn :=
  fun o n ρ' => ⌜o = .normal ∧ n = P' ∧ ∀ x, x ≠ 5 → ρ' x = ρ x⌝ * $ k * H

theorem randFrom_tri {c : Cfg} {w : ℕ} {p : Program} {ω : ℕ → Bool} (htop : c.top ≤ c.h)
    (hhw : c.h < w) {r : ℕ} :
    ∀ (n j : ℕ) (zs : List ℕ) (P : ℕ) (ρ : Regs) (k : ℤ), zs.length = n →
      r * c.L + j + n < 2 ^ w → ρ 0 + (r * c.L + j) + n < 2 ^ w →
      TriPos w p ω (stdPre ρ P k (Assn.list (ρ 0 + (r * c.L + j)) zs)) (c.randFrom r j n)
        (randPost ρ (P + n * w) (k - (10 * n + 1))
          (Assn.list (ρ 0 + (r * c.L + j)) (randLimbs c w ω P j n))) := by
  intro n
  induction n with
  | zero =>
    intro j zs P ρ k hz _ _
    obtain rfl : zs = [] := List.length_eq_zero_iff.mp hz
    refine (TriPos.std_of_tri (Tri.nop (w := w) (p := p) (ρ := ρ) (c := k)
      (H := Assn.list (ρ 0 + (r * c.L + j)) []))
      (keepsPosS_simple trivial trivial) P).mono_post fun o n ρ' => ?_
    simp only [stdPost, randPost, randLimbs, List.range_zero, List.map_nil]
    sep_entail
  | succ n ih =>
    intro j zs P ρ k hz h1 h2
    obtain ⟨z, zs, rfl⟩ : ∃ z zs', zs = z :: zs' := by
      cases zs with
      | nil => simp at hz
      | cons z zs => exact ⟨z, zs, rfl⟩
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hz
    have hbw : 2 ^ c.bits j < 2 ^ w :=
      Nat.pow_lt_pow_right (by norm_num) ((bits_le htop j).trans_lt hhw)
    wr_set ρ₁ := Function.update ρ 5 (readWord ω P w) with hρ₁
    have h0 : ρ₁ 0 = ρ 0 := by simp [ρ₁]
    have h5 : ρ₁ 5 = readWord ω P w := by simp [ρ₁]
    wr_set a := ρ 0 + (r * c.L + j) with ha
    have hst := Tri.store (w := w) (p := p) (ρ := ρ₁) (c := k - 1 - 1 - 1)
      (H := Assn.list (a + 1) zs) (x := a) (v₀ := z) (v := readWord ω P w % 2 ^ c.bits j)
      (a := .bin .add (.reg 0) (.const (r * c.L + j)))
      (e := .bin .mod (.reg 5) (.const (2 ^ c.bits j)))
      ((EvalsTo.add (EvalsTo.reg 0) (EvalsTo.const (by wr_omega)) (by rw [h0]; wr_omega)).congr_val
        (by rw [h0]))
      ((EvalsTo.bin (op := .mod) (EvalsTo.reg 5) (EvalsTo.const hbw) (by
        show ρ₁ 5 % 2 ^ c.bits j < 2 ^ w
        exact (Nat.mod_lt _ (by positivity)).trans hbw)).congr_val (by rw [h5]; rfl))
    have hrest := ih (j + 1) zs (P + w) ρ₁ (k - 1 - 1 - 1 - 7) hz (by wr_omega) (by rw [h0]; wr_omega)
    rw [h0, show ρ 0 + (r * c.L + (j + 1)) = a + 1 by wr_omega] at hrest
    have hrest' := hrest.frame (a ↦ readWord ω P w % 2 ^ c.bits j)
    simp only [Cfg.randFrom, Assn.list_cons]
    refine TriPos.seq_std (TriPos.seq_std (TriPos.rand_std 5)
      (TriPos.std_of_tri hst (keepsPosS_simple trivial trivial) _)) ?_
    refine hrest'.conseq (fun n' ρ' => le_of_eq' ?_) fun o n' ρ' => ?_
    · simp only [stdPre]; ac_rfl
    · refine le_trans ?_ (Assn.le_mul_gc _)
      simp only [randPost]
      rw [randLimbs_succ, Assn.list_cons]
      rw [show ((⌜o = .normal ∧ n' = P + w + n * w ∧ ∀ x, x ≠ 5 → ρ' x = ρ₁ x⌝ *
          $ (k - 1 - 1 - 1 - 7 - (10 * n + 1)) *
          Assn.list (a + 1) (randLimbs c w ω (P + w) (j + 1) n)) *
          (a ↦ readWord ω P w % 2 ^ c.bits j) : Assn) =
          ⌜o = .normal ∧ n' = P + w + n * w ∧ ∀ x, x ≠ 5 → ρ' x = ρ₁ x⌝ *
          ($ (k - 1 - 1 - 1 - 7 - (10 * n + 1)) * ((a ↦ readWord ω P w % 2 ^ c.bits j) *
          Assn.list (a + 1) (randLimbs c w ω (P + w) (j + 1) n))) by ac_rfl]
      refine Assn.pure_mul_le.mpr fun ⟨ho, hn, hρ'⟩ => ?_
      rw [mul_assoc]
      refine Assn.le_pure_mul ⟨ho, by rw [hn]; ring, fun x hx => ?_⟩ (le_of_eq ?_)
      · rw [hρ' x hx]; simp [ρ₁, hx]
      · congr 2; push_cast; ring

theorem OkW.w'_le {c : Cfg} {w' : ℕ} (hW : c.OkW w') (hD : 1 ≤ c.D) : w' ≤ c.h * c.D := by
  rw [hW.w'_eq]
  have := hW.top_le
  have : c.h * c.D = (c.D - 1) * c.h + c.h := by
    rw [mul_comm, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hD]
  wr_omega

/-- **The limbs of a guest random word** are the limbs that the host code writes. -/
theorem limbsOf_readWord_wideBits {c : Cfg} {w w' : ℕ} (hW : c.OkW w') (hh : 1 ≤ c.h)
    (hD : 1 ≤ c.D) (hDL : c.D ≤ c.L) (hhw : c.h < w) (ω : ℕ → Bool) (m : ℕ) :
    limbsOf c.L c.h (readWord (wideBits w w' c.h c.D ω) (m * w') w') =
      randLimbs c w ω (m * (c.D * w)) 0 c.D ++ List.replicate (c.L - c.D) 0 := by
  refine List.ext_getElem (by simp [randLimbs]; wr_omega) fun i h1 h2 => ?_
  simp only [length_limbsOf] at h1
  simp only [limbsOf, List.getElem_map, List.getElem_range]
  by_cases hi : i < c.D
  · rw [List.getElem_append_left (by simpa [randLimbs] using hi)]
    simp only [randLimbs, List.getElem_map, List.getElem_range, zero_add]
    exact limb_readWord_wideBits hW hh hD hhw ω m hi
  · rw [List.getElem_append_right (by simpa [randLimbs] using hi), List.getElem_replicate]
    rw [Nat.div_eq_of_lt, Nat.zero_mod]
    calc _ < 2 ^ w' := readWord_lt _ _ _
      _ ≤ 2 ^ (c.h * i) := Nat.pow_le_pow_right (by norm_num)
          ((OkW.w'_le hW hD).trans (Nat.mul_le_mul_left _ (by wr_omega)))

theorem storesAt_noRand (L s j : ℕ) (ls : List ℕ) : (storesAt L s j ls).NoRand := by
  induction ls generalizing j with
  | nil => trivial
  | cons l ls ih => exact ⟨trivial, ih _⟩

theorem storesAt_callsIn (L s j : ℕ) (ls : List ℕ) : (storesAt L s j ls).CallsIn ∅ := by
  induction ls generalizing j with
  | nil => trivial
  | cons l ls ih => exact ⟨trivial, ih _⟩

/-- **The code of `rand r`** writes the limbs of the guest word into slot `r`. -/
theorem randCode_tri {c : Cfg} {w : ℕ} {p : Program} {ω : ℕ → Bool} (htop : c.top ≤ c.h)
    (hhw : c.h < w) (hDL : c.D ≤ c.L) {r : ℕ} {zs : List ℕ} {P : ℕ} {ρ : Regs} {k : ℤ}
    (hz : zs.length = c.L) (h1 : r * c.L + c.L < 2 ^ w) (h2 : ρ 0 + r * c.L + c.L < 2 ^ w) :
    TriPos w p ω (stdPre ρ P k (Assn.list (ρ 0 + r * c.L) zs)) (c.randCode r)
      (randPost ρ (P + c.D * w) (k - ((10 * c.D + 6 * (c.L - c.D) + 3 : ℕ) : ℤ))
        (Assn.list (ρ 0 + r * c.L) (randLimbs c w ω P 0 c.D ++ List.replicate (c.L - c.D) 0))) := by
  have hsplit := Assn.list_append (ρ 0 + r * c.L) (zs.take c.D) (zs.drop c.D)
  rw [List.take_append_drop, List.length_take, hz, Nat.min_eq_left hDL] at hsplit
  have hA := randFrom_tri (p := p) (ω := ω) htop hhw (r := r) c.D 0 (zs.take c.D) P ρ (k - 1)
    (by simp; wr_omega) (by wr_omega) (by wr_omega)
  rw [add_zero] at hA
  have hA' := hA.frame (Assn.list (ρ 0 + r * c.L + c.D) (zs.drop c.D))
  rw [Cfg.randCode, hsplit, Assn.list_append]
  rw [show (randLimbs c w ω P 0 c.D).length = c.D by simp [randLimbs]]
  refine (TriPos.seq (R := fun o n ρ' => randPost ρ (P + c.D * w) (k - 1 - (10 * c.D + 1))
      (Assn.list (ρ 0 + r * c.L) (randLimbs c w ω P 0 c.D)) o n ρ' *
      Assn.list (ρ 0 + r * c.L + c.D) (zs.drop c.D))
    hA' ?_ ?_).mono_pre fun n ρ' => le_of_eq ?_
  · refine (TriPos.of_std_family (φ := fun n ρ' => .normal = Outcome.normal ∧ n = P + c.D * w ∧
        ∀ x, x ≠ 5 → ρ' x = ρ x) (k := k - 1 - (10 * c.D + 1))
      (H := Assn.list (ρ 0 + r * c.L) (randLimbs c w ω P 0 c.D) *
        Assn.list (ρ 0 + r * c.L + c.D) (zs.drop c.D)) fun ρ₀ n₀ ⟨_, hn, hρ⟩ => ?_).mono_pre
      fun n ρ' => le_of_eq (by simp only [randPost]; ac_rfl)
    have h0 : ρ₀ 0 = ρ 0 := hρ 0 (by decide)
    have hst := storesAt_tri (L := c.L) (w := w) (p := p) (s := r) (ρ := ρ₀) (j := c.D)
      (ls := List.replicate (c.L - c.D) 0) (zs := zs.drop c.D) (c := k - 1 - (10 * c.D + 1))
      (by simp [hz]) (by simp) (by simp; wr_omega) (by simp; rw [h0]; wr_omega)
    rw [h0, show ρ 0 + (r * c.L + c.D) = ρ 0 + r * c.L + c.D by ring] at hst
    refine (TriPos.std_of_tri (Tri.frame_std hst
      (Assn.list (ρ 0 + r * c.L) (randLimbs c w ω P 0 c.D))) (keepsPosS_simple ?_ ?_) n₀).mono_post
      fun o n ρ' => ?_
    · exact storesAt_noRand _ _ _ _
    · exact storesAt_callsIn _ _ _ _
    · simp only [stdPost, randPost]
      rw [mul_assoc, mul_assoc]
      refine Assn.pure_mul_le.mpr fun ⟨ho, hρ', hn'⟩ => Assn.le_pure_mul
        ⟨ho, hn'.trans hn, fun x hx => (congrFun hρ' x).trans (hρ x hx)⟩ (le_of_eq ?_)
      simp only [List.length_replicate]
      congr 1; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; ring
  · intro v n ρ'
    simp only [randPost]
    sep_entail
  · simp only [stdPre]; rw [credits_split k]; ac_rfl

end WordRAM.Wide
