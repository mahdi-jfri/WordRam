module

public import WordRAM.Sep.Exec

/-!
# Rules of the entailment tactic

The tactic `sep_entail` (`WordRAM/Sep/Entail.lean`) proves `P ≤ Q * gc`, `P ≤ Q * F`, and
entailments `P ≤ R` with `gc` inside `R` or with no `gc` (`Ent.to_le_absorb`, `Ent.to_le_exact`),
by working on a judgment that keeps the two sides flat:

  `Ent c Hs Qs U F := $ c * Hs.prod ≤ Qs.prod * U.prod * F`

* on the left, a pool `c` and atoms `Hs`;
* on the right, the parts `Qs` still to match, the atoms `U` that matched nothing, and the rest
  `F`: `gc` (what may be thrown away) or a frame to be found.

The rules take the first element of `Qs` (`Ent.r_mul`, …) or an element of `Hs` that is not an
atom (`Ent.l_mul`, …). An atom of `Qs` is cancelled against an equal atom of `Hs`
(`Ent.r_atom`). At the end, the left atoms go to `gc` (`Ent.done_gc`), or they are the frame
(`Ent.done_frame`), or, for an exact entailment, none may be left (`Ent.done_exact`).
-/

@[expose] public section

open WordRAM.Sep

namespace WordRAM

/-- The state of the entailment tactic: the pool `c` and the atoms `Hs` on the left; on the
right, the parts `Qs` still to match, the atoms `U` that matched nothing, and the rest `F`. -/
def Ent (c : ℤ) (Hs Qs U : List Assn) (F : Assn) : Prop := $ c * Hs.prod ≤ Qs.prod * U.prod * F

namespace Ent

variable {c : ℤ} {Hs Qs U : List Assn} {F : Assn}

/-! ### Entry -/

theorem to_le {Q : Assn} (h : Ent c Hs [Q] [] F) : $ c * Hs.prod ≤ Q * F := by
  simpa [Ent] using h

theorem to_le' {P Q : Assn} (h : Ent 0 [P] [Q] [] F) : P ≤ Q * F := by
  simpa [Ent] using h

/-! ### The right side -/

theorem r_mul {A B : Assn} (h : Ent c Hs (A :: B :: Qs) U F) : Ent c Hs ((A * B) :: Qs) U F := by
  simpa [Ent, mul_assoc] using h

theorem r_one (h : Ent c Hs Qs U F) : Ent c Hs (1 :: Qs) U F := by
  simpa [Ent] using h

theorem r_pure {φ : Prop} (hφ : φ) (h : Ent c Hs Qs U F) : Ent c Hs (⌜φ⌝ :: Qs) U F := by
  unfold Ent at h ⊢
  rw [List.prod_cons, mul_assoc, mul_assoc]
  exact Assn.le_pure_mul hφ (by rwa [← mul_assoc])

theorem r_pure_and {φ ψ : Prop} (h : Ent c Hs (⌜φ⌝ :: ⌜ψ⌝ :: Qs) U F) :
    Ent c Hs (⌜φ ∧ ψ⌝ :: Qs) U F := by
  rw [Assn.pure_and]; exact r_mul h

theorem r_credits {z : ℤ} (h : Ent (c - z) Hs Qs U F) : Ent c Hs ($ z :: Qs) U F := by
  unfold Ent at h ⊢
  rw [Assn.credits_sub c z, mul_assoc, List.prod_cons, mul_assoc, mul_assoc]
  exact Assn.mul_le_mul_of_le le_rfl (by rwa [← mul_assoc])

theorem r_iSup {α : Sort*} {R : α → Assn} (x : α) (h : Ent c Hs (R x :: Qs) U F) :
    Ent c Hs ((⨆ x, R x) :: Qs) U F := by
  unfold Ent at h ⊢
  refine le_trans h ?_
  simp only [List.prod_cons]
  exact Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
    (Assn.mul_le_mul_of_le (le_iSup R x) le_rfl) le_rfl) le_rfl

theorem r_prod {L : List Assn} (h : Ent c Hs (L ++ Qs) U F) : Ent c Hs (L.prod :: Qs) U F := by
  simpa [Ent, List.prod_append] using h

theorem r_gc (h : Ent c Hs Qs U Assn.gc) : Ent c Hs (Assn.gc :: Qs) U Assn.gc := by
  unfold Ent at h ⊢
  calc $ c * Hs.prod ≤ Qs.prod * U.prod * Assn.gc := h
    _ = Qs.prod * U.prod * (Assn.gc * Assn.gc) := by rw [Assn.gc_mul_gc]
    _ = (Assn.gc :: Qs).prod * U.prod * Assn.gc := by rw [List.prod_cons]; ac_rfl

/-- Cancel an atom of the right side against an equal atom of the left side. -/
theorem r_atom {pre post : List Assn} {A' A : Assn} (hA : A' = A)
    (h : Ent c (pre ++ post) Qs U F) : Ent c (pre ++ A' :: post) (A :: Qs) U F := by
  subst hA
  unfold Ent at h ⊢
  rw [Assn.prod_mid, List.prod_cons, mul_left_comm, mul_assoc, mul_assoc]
  exact Assn.mul_le_mul_of_le le_rfl (by rwa [← mul_assoc])

/-- An atom of the right side that matches nothing for now. -/
theorem r_skip {A : Assn} (h : Ent c Hs Qs (U ++ [A]) F) : Ent c Hs (A :: Qs) U F := by
  unfold Ent at h ⊢
  refine le_of_le_of_eq h ?_
  simp only [List.prod_cons, List.prod_append, List.prod_nil, mul_one]; ac_rfl

/-- Look at an atom of the right side later. -/
theorem r_later {A : Assn} (h : Ent c Hs (Qs ++ [A]) U F) : Ent c Hs (A :: Qs) U F := by
  unfold Ent at h ⊢
  refine le_of_le_of_eq h ?_
  simp only [List.prod_cons, List.prod_append, List.prod_nil, mul_one]; ac_rfl

/-! ### The left side -/

section Left

variable {pre post : List Assn}

theorem l_mul {A B : Assn} (h : Ent c (pre ++ A :: B :: post) Qs U F) :
    Ent c (pre ++ (A * B) :: post) Qs U F := by
  unfold Ent at h ⊢; rwa [← Assn.prod_mid_two]

theorem l_one (h : Ent c (pre ++ post) Qs U F) : Ent c (pre ++ 1 :: post) Qs U F := by
  unfold Ent at h ⊢; rwa [Assn.prod_mid, one_mul]

theorem l_pure {φ : Prop} (h : φ → Ent c (pre ++ post) Qs U F) :
    Ent c (pre ++ ⌜φ⌝ :: post) Qs U F := by
  unfold Ent at h ⊢
  rw [Assn.prod_mid, mul_left_comm, Assn.pure_mul_le]
  exact h

theorem l_pure_and {φ ψ : Prop} (h : Ent c (pre ++ ⌜φ⌝ :: ⌜ψ⌝ :: post) Qs U F) :
    Ent c (pre ++ ⌜φ ∧ ψ⌝ :: post) Qs U F := by
  rw [Assn.pure_and]; exact l_mul h

theorem l_credits {z : ℤ} (h : Ent (c + z) (pre ++ post) Qs U F) :
    Ent c (pre ++ $ z :: post) Qs U F := by
  unfold Ent at h ⊢
  rwa [Assn.prod_mid, ← mul_assoc, Assn.credits_mul_credits]

theorem l_iSup {α : Sort*} {R : α → Assn} (h : ∀ x, Ent c (pre ++ R x :: post) Qs U F) :
    Ent c (pre ++ (⨆ x, R x) :: post) Qs U F := by
  unfold Ent at h ⊢
  rw [Assn.prod_mid, Assn.iSup_mul, Assn.mul_iSup]
  exact iSup_le fun x => by rw [← Assn.prod_mid]; exact h x

theorem l_prod {L : List Assn} (h : Ent c (pre ++ L ++ post) Qs U F) :
    Ent c (pre ++ L.prod :: post) Qs U F := by
  unfold Ent at h ⊢; rwa [← Assn.prod_mid_list]

theorem l_bot : Ent c (pre ++ ⊥ :: post) Qs U F := by
  unfold Ent; rw [Assn.prod_mid, Assn.bot_mul, Assn.mul_bot]; exact bot_le

end Left

/-! ### The end -/

/-- Everything matched: the pool is not a debt, and the left atoms are garbage. -/
theorem done_gc [hH : Affine Hs.prod] (hc : 0 ≤ c) : Ent c Hs [] [] Assn.gc := by
  unfold Ent
  simp only [List.prod_nil, mul_one, one_mul]
  rw [← Assn.gc_mul_gc]
  exact Assn.mul_le_mul_of_le (Assn.credits_le_gc hc) hH.noDebt

/-- Everything matched: the pool and the left atoms are the frame. -/
theorem done_frame : Ent c Hs [] [] ($ c * Hs.prod) := by
  unfold Ent; simp

/-- What did not match is left to the user. -/
theorem done_rest (h : $ c * Hs.prod ≤ U.prod * Assn.gc) : Ent c Hs [] U Assn.gc := by
  simpa [Ent] using h

/-! ### Exact entailments and `gc` inside the right side -/

/-- An exact entailment: everything matched and the pool is `0`. -/
theorem done_exact (hc : c = 0) : Ent c [] [] [] 1 := by
  subst hc; unfold Ent; simp

/-- An exact entailment: what did not match is left to the user. -/
theorem done_rest_exact (h : $ c * Hs.prod ≤ U.prod) : Ent c Hs [] U 1 := by
  simpa [Ent] using h

/-- An entailment with no garbage, `P ≤ R`. -/
theorem to_le_exact {P R : Assn} (h : Ent 0 [P] [R] [] 1) : P ≤ R := by
  simpa [Ent] using h

/-- `to_le_exact` with the pool and the atoms of the left side. -/
theorem to_le_exact_pool {R : Assn} (h : Ent c Hs [R] [] 1) : $ c * Hs.prod ≤ R := by
  simpa [Ent] using h

/-- An entailment `P ≤ R` where `R` has `gc` as a factor, so that `R * gc ≤ R`. -/
theorem to_le_absorb {P R : Assn} (hR : R * Assn.gc ≤ R) (h : Ent 0 [P] [R] [] Assn.gc) :
    P ≤ R :=
  le_trans (by simpa [Ent] using h) hR

/-- `to_le_absorb` with the pool and the atoms of the left side. -/
theorem to_le_absorb_pool {R : Assn} (hR : R * Assn.gc ≤ R) (h : Ent c Hs [R] [] Assn.gc) :
    $ c * Hs.prod ≤ R :=
  le_trans (by simpa [Ent] using h) hR

end Ent

namespace Assn

/-- `gc` absorbs `gc`. -/
theorem gc_mul_gc_le : gc * gc ≤ gc := le_of_eq gc_mul_gc

/-- A product absorbs `gc` when its left factor does. -/
theorem mul_gc_le_left {A B : Assn} (h : A * gc ≤ A) : A * B * gc ≤ A * B :=
  calc A * B * gc = A * gc * B := by ac_rfl
    _ ≤ A * B := mul_le_mul_of_le h le_rfl

/-- A product absorbs `gc` when its right factor does. -/
theorem mul_gc_le_right {A B : Assn} (h : B * gc ≤ B) : A * B * gc ≤ A * B :=
  calc A * B * gc = A * (B * gc) := by ac_rfl
    _ ≤ A * B := mul_le_mul_of_le le_rfl h

/-- A `⨆` absorbs `gc` when each of its parts does. -/
theorem iSup_mul_gc_le {α : Sort*} {R : α → Assn} (h : ∀ x, R x * gc ≤ R x) :
    (⨆ x, R x) * gc ≤ ⨆ x, R x := by
  rw [iSup_mul]
  exact iSup_le fun x => le_trans (h x) (le_iSup R x)

end Assn

/-! ### Lists and registers in pure facts -/

theorem argRegs_congr {l l' : List ℕ} (h : l = l') : argRegs l = argRegs l' := h ▸ rfl

theorem list_cons_congr {α : Type*} {a b : α} {l l' : List α} (h₁ : a = b) (h₂ : l = l') :
    a :: l = b :: l' := h₁ ▸ h₂ ▸ rfl

end WordRAM
