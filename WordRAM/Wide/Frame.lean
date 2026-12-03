module

public import WordRAM.Wide.Trie
public import WordRAM.Wide.Pos
public import WordRAM.Sep.CostSpec

/-!
# Frames of wide registers

A compiled procedure keeps the wide registers of its guest procedure, and the wide values it is
computing, in a frame: `N` slots of `L` cells each. Slot `i` of the frame at `F` is the list
`limbsOf L h (vals i)` at `F + i * L`. `wides L h F N vals` is the frame, and
`widesEx L h F N vals S` is the frame without the slots of `S`. A call of a procedure on some
slots takes them out of the frame (`wides_split`), and the rest is the frame of the call.

The file also has two pieces of host code that are not calls: `storesAt`, which writes a list of
constants into the cells of a slot, and the call rule in the form that the simulation uses
(`tri_call_of`).

This file is a step of the proof of `wide_runsTo` (`WordRAM/Wide/Theorem.lean`). A user of the
main theorem does not need it.
-/

@[expose] public section

open WordRAM.Sep

namespace WordRAM.Wide

/-! ### Frames -/

/-- The frame of `N` slots at `F`; slot `i` holds the wide value `vals i`. -/
def wides (L h F N : ℕ) (vals : ℕ → ℕ) : Assn :=
  ∏ i ∈ Finset.range N, Assn.list (F + i * L) (limbsOf L h (vals i))

/-- The frame without the slots of `S`. -/
def widesEx (L h F N : ℕ) (vals : ℕ → ℕ) (S : Finset ℕ) : Assn :=
  ∏ i ∈ Finset.range N \ S, Assn.list (F + i * L) (limbsOf L h (vals i))

variable {L h F N : ℕ}

/-- Take the slots of `S` out of the frame. -/
theorem wides_split {S : Finset ℕ} (hS : S ⊆ Finset.range N) (vals : ℕ → ℕ) :
    wides L h F N vals =
      (∏ i ∈ S, Assn.list (F + i * L) (limbsOf L h (vals i))) * widesEx L h F N vals S := by
  rw [wides, widesEx, mul_comm, Finset.prod_sdiff hS]

/-- The frame without `S` does not see the values in `S`. -/
theorem widesEx_congr {S : Finset ℕ} {u vals : ℕ → ℕ} (hu : ∀ i ∉ S, u i = vals i) :
    widesEx L h F N u S = widesEx L h F N vals S :=
  Finset.prod_congr rfl fun i hi => by rw [hu i (Finset.mem_sdiff.mp hi).2]

/-- One more slot out of the frame. -/
theorem widesEx_out {S : Finset ℕ} {i : ℕ} (hi : i < N) (hiS : i ∉ S) (vals : ℕ → ℕ) :
    widesEx L h F N vals S =
      Assn.list (F + i * L) (limbsOf L h (vals i)) * widesEx L h F N vals (insert i S) := by
  have hrange : Finset.range N \ S = insert i (Finset.range N \ insert i S) := by
    ext j
    simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_insert]
    constructor
    · rintro ⟨hj, hjS⟩
      by_cases hji : j = i
      · exact Or.inl hji
      · exact Or.inr ⟨hj, fun h => h.elim hji hjS⟩
    · rintro (rfl | ⟨hj, hjS⟩)
      · exact ⟨hi, hiS⟩
      · exact ⟨hj, fun h => hjS (Or.inr h)⟩
  rw [widesEx, widesEx, hrange, Finset.prod_insert (by simp)]

/-- One slot out of the frame. -/
theorem wides_one {i : ℕ} (hi : i < N) (vals : ℕ → ℕ) :
    wides L h F N vals = Assn.list (F + i * L) (limbsOf L h (vals i)) * widesEx L h F N vals {i} := by
  rw [wides_split (S := {i}) (by simpa using hi), Finset.prod_singleton]

/-- Two slots out of the frame. -/
theorem wides_two {i j : ℕ} (hi : i < N) (hj : j < N) (hij : i ≠ j) (vals : ℕ → ℕ) :
    wides L h F N vals = Assn.list (F + i * L) (limbsOf L h (vals i)) *
      Assn.list (F + j * L) (limbsOf L h (vals j)) * widesEx L h F N vals {i, j} := by
  rw [wides_split (S := {i, j}) (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> simpa),
    Finset.prod_insert (by simpa using hij), Finset.prod_singleton]

/-- Three slots out of the frame. -/
theorem wides_three {i j k : ℕ} (hi : i < N) (hj : j < N) (hk : k < N) (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) (vals : ℕ → ℕ) :
    wides L h F N vals = Assn.list (F + i * L) (limbsOf L h (vals i)) *
      Assn.list (F + j * L) (limbsOf L h (vals j)) *
      Assn.list (F + k * L) (limbsOf L h (vals k)) * widesEx L h F N vals {i, j, k} := by
  rw [wides_split (S := {i, j, k})
      (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> simpa),
    Finset.prod_insert (by simp [hij, hik]), Finset.prod_insert (by simpa using hjk),
    Finset.prod_singleton]
  simp only [mul_assoc]

/-- Put one slot back with a new value. -/
theorem wides_put_one {i : ℕ} (hi : i < N) (vals : ℕ → ℕ) (v : ℕ) :
    Assn.list (F + i * L) (limbsOf L h v) * widesEx L h F N vals {i} =
      wides L h F N (Function.update vals i v) := by
  rw [wides_one hi, Function.update_self,
    widesEx_congr (u := Function.update vals i v) (vals := vals)
      fun j hj => Function.update_of_ne (by simpa using hj) _ _]

/-- Put two slots back, the second with a new value. -/
theorem wides_put_two {i j : ℕ} (hi : i < N) (hj : j < N) (hij : i ≠ j) (vals : ℕ → ℕ)
    (v : ℕ) :
    Assn.list (F + i * L) (limbsOf L h (vals i)) * Assn.list (F + j * L) (limbsOf L h v) *
      widesEx L h F N vals {i, j} = wides L h F N (Function.update vals j v) := by
  rw [wides_two hi hj hij, Function.update_self, Function.update_of_ne hij,
    widesEx_congr (u := Function.update vals j v) (vals := vals)
      fun x hx => Function.update_of_ne (by simp at hx; exact hx.2) _ _]

/-- Put three slots back, the third with a new value. -/
theorem wides_put_three {i j k : ℕ} (hi : i < N) (hj : j < N) (hk : k < N) (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) (vals : ℕ → ℕ) (v : ℕ) :
    Assn.list (F + i * L) (limbsOf L h (vals i)) * Assn.list (F + j * L) (limbsOf L h (vals j)) *
      Assn.list (F + k * L) (limbsOf L h v) * widesEx L h F N vals {i, j, k} =
      wides L h F N (Function.update vals k v) := by
  rw [wides_three hi hj hk hij hik hjk, Function.update_self, Function.update_of_ne hik,
    Function.update_of_ne hjk,
    widesEx_congr (u := Function.update vals k v) (vals := vals)
      fun x hx => Function.update_of_ne (by simp at hx; exact hx.2.2) _ _]

/-- Free cells are a frame of zeros. -/
theorem free_eq_wides (L h F N : ℕ) :
    Assn.free F (N * L) = wides L h F N (fun _ => 0) := by
  induction N with
  | zero => simp [wides]
  | succ N ih =>
    rw [Nat.add_one_mul, Assn.free_add', ih, wides, wides, Finset.prod_range_succ, limbsOf_zero,
      Assn.free]

/-! ### Writing constants into a slot -/

/-- The stores `mem[F + (s * L + j + t)] := ls[t]`, with `F` in register `0`. -/
def storesAt (L s : ℕ) : ℕ → List ℕ → Stmt
  | _, [] => .nop
  | j, l :: ls => .seq (.store (.bin .add (.reg 0) (.const (s * L + j))) (.const l))
      (storesAt L s (j + 1) ls)

/-! ### Triples in the standard form

The rules of `WordRAM/Sep/Rules.lean` have the form `⌜ρ' = ρ⌝ * $ c * H` before and
`⌜o = .normal ∧ ρ' = ρ⌝ * $ (c - k) * H'` after. These lemmas compose triples of this form. -/

theorem credits_split (c : ℤ) : ($ c : Assn) = $ 1 * $ (c - 1) := by
  rw [Assn.credits_mul_credits]; ring_nf

/-- A sequence of two triples in the standard form, where the first ends normally. -/
theorem Tri.seq_std {w : ℕ} {p : Program} {s t : Stmt} {ρ : Regs} {c k₁ : ℤ} {H H₁ : Assn}
    {Q : Outcome → Regs → Assn}
    (h₁ : Tri w p (fun ρ' => ⌜ρ' = ρ⌝ * $ (c - 1) * H) s
      (fun o ρ' => ⌜o = .normal ∧ ρ' = ρ⌝ * $ (c - 1 - k₁) * H₁))
    (h₂ : Tri w p (fun ρ' => ⌜ρ' = ρ⌝ * $ (c - 1 - k₁) * H₁) t Q) :
    Tri w p (fun ρ' => ⌜ρ' = ρ⌝ * $ c * H) (.seq s t) Q := by
  refine (Tri.seq_normal (h₁.mono_post fun o ρ' => ?_) h₂).mono_pre fun ρ' => ?_
  · exact le_of_eq (by rw [Assn.pure_and]; simp only [mul_assoc])
  · exact le_of_eq (by rw [credits_split c]; ac_rfl)

/-- The frame rule in the standard form. -/
theorem Tri.frame_std {w : ℕ} {p : Program} {s : Stmt} {ρ : Regs} {c k : ℤ} {H H' : Assn}
    (ht : Tri w p (fun ρ' => ⌜ρ' = ρ⌝ * $ c * H) s
      (fun o ρ' => ⌜o = .normal ∧ ρ' = ρ⌝ * $ (c - k) * H')) (R : Assn) :
    Tri w p (fun ρ' => ⌜ρ' = ρ⌝ * $ c * (R * H)) s
      (fun o ρ' => ⌜o = .normal ∧ ρ' = ρ⌝ * $ (c - k) * (R * H')) := by
  refine ((ht.frame_left R).mono_pre fun ρ' => le_of_eq ?_).mono_post fun o ρ' => le_of_eq ?_
  · ac_rfl
  · ac_rfl

/-- Change the credits and the owned cells of a post in the standard form. -/
theorem Tri.post_std {w : ℕ} {p : Program} {s : Stmt} {P : Regs → Assn} {ρ : Regs} {a b : ℤ}
    {H K : Assn} (ht : Tri w p P s (fun o ρ' => ⌜o = .normal ∧ ρ' = ρ⌝ * $ a * H)) (hab : a = b)
    (hHK : H = K) : Tri w p P s (fun o ρ' => ⌜o = .normal ∧ ρ' = ρ⌝ * $ b * K) := by
  subst hab hHK; exact ht

theorem storesAt_tri {w : ℕ} {p : Program} {s : ℕ} {ρ : Regs} :
    ∀ {j : ℕ} {ls zs : List ℕ} {c : ℤ}, zs.length = ls.length → (∀ l ∈ ls, l < 2 ^ w) →
      s * L + j + ls.length < 2 ^ w → ρ 0 + (s * L + j) + ls.length < 2 ^ w →
      Tri w p (fun ρ' => ⌜ρ' = ρ⌝ * $ c * Assn.list (ρ 0 + (s * L + j)) zs) (storesAt L s j ls)
        (fun o ρ' => ⌜o = .normal ∧ ρ' = ρ⌝ * $ (c - (6 * ls.length + 1)) *
          Assn.list (ρ 0 + (s * L + j)) ls) := by
  intro j ls
  induction ls generalizing j with
  | nil =>
    intro zs c hz _ _ _
    obtain rfl : zs = [] := List.length_eq_zero_iff.mp (by simpa using hz)
    simpa [storesAt] using (Tri.nop (w := w) (p := p) (ρ := ρ) (c := c) (H := Assn.list (ρ 0 + (s * L + j)) []))
  | cons l ls ih =>
    intro zs c hz hl hj ha
    obtain ⟨z, zs, rfl⟩ : ∃ z zs', zs = z :: zs' := by
      cases zs with
      | nil => simp at hz
      | cons z zs => exact ⟨z, zs, rfl⟩
    simp only [List.length_cons] at hz hj ha
    simp only [storesAt, Assn.list_cons]
    have hst := Tri.store (w := w) (p := p) (ρ := ρ) (c := c - 1)
      (H := Assn.list (ρ 0 + (s * L + j) + 1) zs) (x := ρ 0 + (s * L + j)) (v₀ := z) (v := l)
      (a := .bin .add (.reg 0) (.const (s * L + j))) (e := .const l)
      (EvalsTo.add (EvalsTo.reg 0) (EvalsTo.const (by wr_omega)) (by wr_omega))
      (EvalsTo.const (hl l (by simp)))
    have hrest := ih (j := j + 1) (zs := zs) (c := c - 1 - (3 + 1 + 1)) (by wr_omega)
      (fun x hx => hl x (by simp [hx])) (by wr_omega) (by wr_omega)
    rw [show ρ 0 + (s * L + (j + 1)) = ρ 0 + (s * L + j) + 1 by wr_omega] at hrest
    refine Tri.seq_std hst (Tri.post_std (Tri.frame_std hrest (ρ 0 + (s * L + j) ↦ l)) ?_ rfl)
    simp only [List.length_cons]; push_cast; ring

/-! ### The call rule, in the form of the simulation -/

universe u

/-- A call of a procedure that meets `S`: the caller owns `H`, which gives the pre of `S` and a
frame `Fr`; the post of `S` and the frame give `Q` of the new registers. -/
theorem tri_call_of {α : Type u} {w : ℕ} {p : Program} {f r : ℕ} {args : List Expr} {S : Spec α}
    (hf : Meets w p f S) {x : α} {vs : List ℕ} {ρ : Regs} {c : ℤ} {H Fr : Assn}
    {Q : Regs → Assn} (hargs : EvalsArgs w ρ (S.pre x vs * Fr) args vs)
    (hpre : H ≤ S.pre x vs * Fr * Assn.gc)
    (hpost : ∀ v, $ (c - (argsSize args + 1)) * (S.post x vs v * Fr) ≤
      Q (Function.update ρ r v) * Assn.gc) :
    Tri w p (fun ρ' => ⌜ρ' = ρ⌝ * $ c * H) (.call r f args) (fun o ρ' => ⌜o = .normal⌝ * Q ρ') := by
  refine Tri.conseq (Tri.call (r := r) (c := c) hf hargs) (fun ρ' => ?_) fun o ρ' => ?_
  · exact le_trans (Assn.mul_le_mul_of_le le_rfl hpre) (le_of_eq (by simp only [mul_assoc]))
  · refine Assn.iSup_le_iff'.2 fun v => ?_
    rw [mul_assoc]
    refine Assn.pure_mul_le.mpr fun ⟨ho, hρ⟩ => ?_
    subst hρ
    exact le_trans (hpost v) (Assn.mul_le_mul_of_le (Assn.le_pure_mul ho le_rfl) le_rfl)

end WordRAM.Wide
