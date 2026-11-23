module

public import WordRAM.Sep.Spec
public import WordRAM.Cost.Dominated

/-!
# Specifications with a cost up to a constant

A statement about a procedure should give the shape of its cost, such as `n + 1`, and not the
constant, such as the `14` of `14 * n + 12`, which changes whenever the code changes.

* `S.withCost T`: the specification `S` with `T x args` credits added to its pre. So `S` itself
  says nothing about the cost.
* `MeetsO w p f S g`: there is a constant `K` such that procedure `f` meets `S.withCost (K * g)`.
* To prove one: prove `Meets` with an explicit cost `T`, then `Dominated T g`
  (`MeetsO.of_meets`, or `MeetsO.of_meets_on` when the bound is needed only where the pre can
  hold). The tactic `wram_dominated` of `WordRAM/Cost/Dominated.lean` proves most `Dominated`
  goals.
* To use one at a call: take the constant out (`MeetsO.exists`), and call with
  `Tri.call_withCost`. A caller proves its own body with an explicit sum in which the callee's
  constants appear, then closes its own constant with `MeetsO.of_meets`; `MeetsO.of_callee` is
  this pattern in one lemma.
-/

@[expose] public section

open WordRAM.Sep

namespace WordRAM

universe u

/-- The specification `S` with `T x args` more credits in its pre. -/
def Spec.withCost {α : Type u} (S : Spec α) (T : α → List ℕ → ℕ) : Spec α where
  pre x args := S.pre x args * $ (T x args : ℤ)
  post := S.post

/-- Procedure `f` meets `S` with a cost of at most a constant times `g`. -/
def MeetsO {α : Type u} (w : ℕ) (p : Program) (f : ℕ) (S : Spec α) (g : α → List ℕ → ℕ) : Prop :=
  ∃ K : ℕ, Meets w p f (S.withCost fun x args => K * g x args)

variable {α : Type u} {w : ℕ} {p : Program} {f : ℕ} {S : Spec α}

/-- More credits than needed may be given. -/
theorem Meets.withCost_mono {T T' : α → List ℕ → ℕ} (h : Meets w p f (S.withCost T))
    (hT : ∀ x args, T x args ≤ T' x args) : Meets w p f (S.withCost T') := by
  refine h.conseq (fun x args => ?_) (fun _ _ _ => Assn.le_mul_gc _)
  simp only [Spec.withCost]
  rw [Assn.credits_sub (T' x args : ℤ) (T x args : ℤ), ← mul_assoc]
  exact Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (by have := hT x args; omega))

/-- More credits than needed may be given, on the inputs where the pre can hold. -/
theorem Meets.withCost_mono_on {T T' : α → List ℕ → ℕ} {P : α → List ℕ → Prop}
    (h : Meets w p f (S.withCost T)) (hP : ∀ x args, S.pre x args ≤ ⌜P x args⌝ * ⊤)
    (hT : ∀ x args, P x args → T x args ≤ T' x args) : Meets w p f (S.withCost T') := by
  refine h.conseq (fun x args g c hx => ?_) (fun _ _ _ => Assn.le_mul_gc _)
  obtain ⟨g₁, g₂, c₁, c₂, hd, rfl, rfl, hS, hc₂⟩ := hx
  obtain ⟨hPx, -⟩ := Assn.pure_mul_apply.mp (hP x args g₁ c₁ hS)
  have : (S.pre x args * $ (T' x args : ℤ)) (g₁.union g₂) (c₁ + c₂) := ⟨g₁, g₂, c₁, c₂, hd, rfl, rfl, hS, hc₂⟩
  simp only [Spec.withCost]
  rw [Assn.credits_sub (T' x args : ℤ) (T x args : ℤ), ← mul_assoc] at this
  exact Assn.mul_le_mul_of_le le_rfl
    (Assn.credits_le_gc (by have := hT x args hPx; omega)) _ _ this

/-- **Proving a cost up to a constant**, from an explicit cost `T` that a constant times `g`
bounds. -/
theorem MeetsO.of_meets {T g : α → List ℕ → ℕ} (h : Meets w p f (S.withCost T))
    (hd : Dominated (fun xa : α × List ℕ => T xa.1 xa.2) fun xa => g xa.1 xa.2) :
    MeetsO w p f S g := by
  obtain ⟨K, hK⟩ := hd
  exact ⟨K, h.withCost_mono fun x args => hK (x, args)⟩

/-- **Proving a cost up to a constant**, when the bound holds on the inputs where the pre can
hold. -/
theorem MeetsO.of_meets_on {T g : α → List ℕ → ℕ} {P : α → List ℕ → Prop}
    (h : Meets w p f (S.withCost T)) (hP : ∀ x args, S.pre x args ≤ ⌜P x args⌝ * ⊤)
    (hd : DominatedOn (fun xa : α × List ℕ => P xa.1 xa.2) (fun xa => T xa.1 xa.2)
      fun xa => g xa.1 xa.2) :
    MeetsO w p f S g := by
  obtain ⟨K, hK⟩ := hd
  exact ⟨K, h.withCost_mono_on hP fun x args hx => hK (x, args) hx⟩

/-- **Using a cost up to a constant**: the constant can be taken out. -/
theorem MeetsO.exists {g : α → List ℕ → ℕ} (h : MeetsO w p f S g) :
    ∃ K : ℕ, Meets w p f (S.withCost fun x args => K * g x args) := h

/-- A larger shape of cost. -/
theorem MeetsO.mono {g g' : α → List ℕ → ℕ} (h : MeetsO w p f S g)
    (hg : ∀ x args, g x args ≤ g' x args) : MeetsO w p f S g' := by
  obtain ⟨K, hK⟩ := h
  exact ⟨K, hK.withCost_mono fun x args => Nat.mul_le_mul_left K (hg x args)⟩

/-- A shape of cost that dominates. -/
theorem MeetsO.trans {g g' : α → List ℕ → ℕ} (h : MeetsO w p f S g)
    (hd : Dominated (fun xa : α × List ℕ => g xa.1 xa.2) fun xa => g' xa.1 xa.2) :
    MeetsO w p f S g' := by
  obtain ⟨K, hK⟩ := h
  exact MeetsO.of_meets hK ((Dominated.of_le fun _ => le_rfl).const_mul K |>.trans hd)

/-- A procedure that meets a specification with a cost up to a constant meets a weaker one with
the same shape of cost. -/
theorem MeetsO.conseq {S' : Spec α} {g : α → List ℕ → ℕ} (h : MeetsO w p f S g)
    (hpre : ∀ x args, S'.pre x args ≤ S.pre x args * Assn.gc)
    (hpost : ∀ x args v, S.post x args v ≤ S'.post x args v * Assn.gc) : MeetsO w p f S' g := by
  obtain ⟨K, hK⟩ := h
  refine ⟨K, hK.conseq (fun x args => ?_) hpost⟩
  simp only [Spec.withCost]
  calc S'.pre x args * $ ((K * g x args : ℕ) : ℤ)
      ≤ S.pre x args * Assn.gc * $ ((K * g x args : ℕ) : ℤ) := Assn.mul_le_mul_of_le (hpre x args) le_rfl
    _ = S.pre x args * $ ((K * g x args : ℕ) : ℤ) * Assn.gc := mul_right_comm _ _ _

/-- **The pattern of a caller.** If, for every constant of the callee, the caller meets its
specification with an explicit cost that `g` dominates, then the caller meets it with a cost up to
a constant times `g`. -/
theorem MeetsO.of_callee {β : Type u} {f' : ℕ} {S' : Spec β} {g' : β → List ℕ → ℕ}
    {g : α → List ℕ → ℕ} (hcallee : MeetsO w p f' S' g')
    (hcaller : ∀ K : ℕ, Meets w p f' (S'.withCost fun y args => K * g' y args) →
      ∃ T : α → List ℕ → ℕ, Meets w p f (S.withCost T) ∧
        Dominated (fun xa : α × List ℕ => T xa.1 xa.2) fun xa => g xa.1 xa.2) :
    MeetsO w p f S g := by
  obtain ⟨K, hK⟩ := hcallee
  obtain ⟨T, hT, hd⟩ := hcaller K hK
  exact MeetsO.of_meets hT hd

/-- **The call rule** for a specification with explicit credits: the caller owns the callee's pre,
the `T x vs` credits of its cost, and a frame `F`. -/
theorem Tri.call_withCost {f r : ℕ} {args : List Expr} {T : α → List ℕ → ℕ}
    (hf : Meets w p f (S.withCost T)) {x : α} {vs : List ℕ} {ρ : Regs} {c : ℤ} {F : Assn}
    (hargs : EvalsArgs w ρ (S.pre x vs * $ (T x vs : ℤ) * F) args vs) :
    Tri w p (fun ρ' => ⌜ρ' = ρ⌝ * $ c * (S.pre x vs * $ (T x vs : ℤ) * F)) (.call r f args)
      (fun o ρ' => ⨆ v, ⌜o = .normal ∧ ρ' = Function.update ρ r v⌝ *
        $ (c - (argsSize args + 1)) * (S.post x vs v * F)) :=
  Tri.call (S := S.withCost T) hf hargs

end WordRAM
