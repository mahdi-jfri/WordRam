module

public import WordRAM.Sep.ProbSpec

/-!
# An example of a specification that may fail

* `randNonzero` draws a random word and returns it. Its specification says that it returns a
  value other than `0`. This fails only when the word is `0`, so with probability `2⁻ʷ`
  (`randNonzero_meetsP`, by the averaging rule `TriP.rand_seq_bad`).
* `twoCalls` calls `randNonzero` twice and returns `1` when both values are positive. Its
  specification says that it returns `1`. It fails with probability at most `2⁻ʷ + 2⁻ʷ`: the two
  bounds add, by the call rule and the sequence rule (`twoCalls_meetsP`). The bridge to the
  first layer then gives a `MeetsProbContract` (`twoCalls_meetsProbContract`).

The new definitions are in the namespace `WordRAM.Sep.ProbExamples`.
-/

@[expose] public section

open WordRAM.Sep

namespace WordRAM.Sep.ProbExamples

open WordRAM

/-! ### A random word that should not be `0` -/

/-- Draw a random word in register `0` and return it. -/
def randNonzero : Stmt := .seq (.rand 0) (.ret (.reg 0))

/-- The specification of `randNonzero`: no arguments, `4` credits, and the value returned is
not `0`. -/
def randNonzeroSpec : Spec Unit where
  pre _ args := ⌜args = []⌝ * $ 4
  post _ _ v := ⌜v ≠ 0⌝

/-- `randNonzero` meets its specification except with probability `2⁻ʷ`. -/
theorem randNonzero_meetsP {w : ℕ} {p : Program} {b : ℕ}
    (hp : p.procs[b]? = some randNonzero) :
    MeetsP w p b randNonzeroSpec fun _ _ => (2 ^ w : ENNReal)⁻¹ := by
  refine ⟨randNonzero, hp, fun _ args => ?_⟩
  refine TriP.mono_pre (P := fun ρ => ⌜args = []⌝ * (⌜ρ = argRegs args⌝ * $ 4 * 1)) ?_
    fun ρ h c hx => ?_
  · refine TriP.pure_pre fun _ => ?_
    unfold randNonzero
    -- The only bad word is `0`.
    refine (TriP.rand_seq_bad (fun u => u = 0) fun u _ hu => ?_).mono_bound (le_of_eq ?_)
    · refine (Tri.ret (ρ := Function.update (argRegs args) 0 u) (c := 4 - 2) (H := 1)
        (EvalsTo.reg 0)).conseq (fun ρ' => Assn.le_mul_gc _) fun o ρ' h c hx => ?_
      rw [Assn.pure_credits_apply] at hx
      obtain ⟨⟨rfl, -⟩, h1⟩ := hx
      obtain ⟨-, hc⟩ := Assn.one_apply.mp h1
      show (⌜(Outcome.returned (Function.update (argRegs args) 0 u 0)).value ≠ 0⌝ * Assn.gc) h c
      refine Assn.pure_mul_apply.mpr ⟨by simpa [Outcome.value] using hu, ?_⟩
      rw [Assn.gc_apply]
      simp only [Expr.size] at hc
      omega
    · rw [Finset.filter_eq', ite_eq_left (Finset.mem_range.mpr (Nat.two_pow_pos w)),
        Finset.card_singleton, Nat.cast_one, one_div]
  · simp only [randNonzeroSpec, Assn.pure_mul_apply, mul_one] at hx ⊢
    tauto

/-! ### Two calls -/

/-- `1` when registers `0` and `1` are both positive, and `0` otherwise. -/
def bothPos : Expr :=
  .bin .and (.bin .lt (.const 0) (.reg 0)) (.bin .lt (.const 0) (.reg 1))

/-- Call procedure `b` (which is `randNonzero`) twice, into registers `0` and `1`, and return
`bothPos`. -/
def twoCalls (b : ℕ) : Stmt :=
  .seq (.call 0 b []) (.seq (.call 1 b []) (.ret bothPos))

/-- The specification of `twoCalls`: no arguments, `20` credits, and it returns `1`. The credits
pay `1` for each sequence, `1 + 4` for each call, and `8` for the return. -/
def twoCallsSpec : Spec Unit where
  pre _ args := ⌜args = []⌝ * $ 20
  post _ _ v := ⌜v = 1⌝

/-- The post of a call never holds on a return. -/
private theorem callPost_returned_le {ρ ρ' : Regs} {r u : ℕ} {c : ℤ} {G : ℕ → Assn}
    {X : Assn} :
    (⨆ v, ⌜(Outcome.returned u) = .normal ∧ ρ' = Function.update ρ r v⌝ * $ c * G v) ≤ X := by
  intro h c' hx
  obtain ⟨v, hx⟩ := (Assn.iSup_apply _ _ _).mp hx
  exact absurd (Assn.pure_credits_apply.mp hx).1.1 (by simp)

/-- `twoCalls` meets its specification except with probability `2⁻ʷ + 2⁻ʷ`: the bounds of the
two calls add. -/
theorem twoCalls_meetsP {w : ℕ} {p : Program} {bf bg : ℕ}
    (hf : p.procs[bf]? = some randNonzero) (hg : p.procs[bg]? = some (twoCalls bf)) :
    MeetsP w p bg twoCallsSpec fun _ _ => (2 ^ w : ENNReal)⁻¹ + (2 ^ w)⁻¹ := by
  have hF := randNonzero_meetsP (w := w) hf
  refine ⟨twoCalls bf, hg, fun _ args => ?_⟩
  -- At word size `0` the bound is `2`, and every triple holds with it.
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · exact TriP.of_one_le (by norm_num)
  have hw1 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  refine TriP.mono_pre (P := fun ρ => ⌜args = []⌝ * ($ 1 * (⌜ρ = argRegs args⌝ * $ 1 *
      (randNonzeroSpec.pre () [] * $ 14)))) ?_ fun ρ h c hx => ?_
  swap
  · simp only [twoCallsSpec, randNonzeroSpec, Assn.pure_mul_apply, Assn.credits_mul_apply,
      Assn.mul_credits_apply, Assn.pure_credits_apply] at hx ⊢
    obtain ⟨h1, h2, h3, h4⟩ := hx
    exact ⟨h2, h1, trivial, h3, by omega⟩
  refine TriP.pure_pre fun hargs => ?_
  subst hargs
  -- The first call, then the rest.
  refine (TriP.seq (δ₂ := (2 ^ w : ENNReal)⁻¹ + 0)
    (TriP.call hF (r := 0) (args := []) (x := ()) (vs := []) (ρ := argRegs []) (c := 1)
      (F := $ 14) EvalsArgs.nil) ?_ fun _ _ => callPost_returned_le).mono_bound
    (by rw [add_zero])
  refine TriP.exists_pre fun v => ?_
  set ρ₁ := Function.update (argRegs []) 0 v with hρ₁
  refine TriP.mono_pre (P := fun ρ => ⌜v ≠ 0⌝ * ($ 1 * (⌜ρ = ρ₁⌝ * $ 1 *
      (randNonzeroSpec.pre () [] * $ 8)))) ?_ fun ρ h c hx => ?_
  swap
  · simp only [randNonzeroSpec, Assn.pure_mul_apply, Assn.credits_mul_apply,
      Assn.mul_credits_apply, Assn.pure_credits_apply] at hx ⊢
    obtain ⟨⟨-, h1⟩, h2, h3, h4⟩ := hx
    exact ⟨h2, h1, trivial, h3, by simp only [argsSize] at h4; omega⟩
  refine TriP.pure_pre fun hv => ?_
  -- The second call, then the return.
  refine TriP.seq
    (TriP.call hF (r := 1) (args := []) (x := ()) (vs := []) (ρ := ρ₁) (c := 1)
      (F := $ 8) EvalsArgs.nil) ?_ fun _ _ => callPost_returned_le
  refine TriP.exists_pre fun v' => ?_
  set ρ₂ := Function.update ρ₁ 1 v' with hρ₂
  refine TriP.mono_pre (P := fun ρ => ⌜v' ≠ 0⌝ * (⌜ρ = ρ₂⌝ * $ 8 * 1)) ?_ fun ρ h c hx => ?_
  swap
  · simp only [randNonzeroSpec, Assn.pure_mul_apply, Assn.mul_credits_apply,
      Assn.pure_credits_apply, mul_one] at hx ⊢
    obtain ⟨⟨-, h1⟩, h2, h3, h4⟩ := hx
    exact ⟨h2, h1, h3, by simp only [argsSize] at h4; omega⟩
  refine TriP.pure_pre fun hv' => TriP.of_tri ?_
  -- The value of `bothPos` is `1`, since both words are positive.
  have h0 : ρ₂ 0 = v := by simp [hρ₂, hρ₁]
  have h1 : ρ₂ 1 = v' := by simp [hρ₂]
  have hval : BinOp.eval .and (if 0 < ρ₂ 0 then 1 else 0) (if 0 < ρ₂ 1 then 1 else 0) = 1 := by
    rw [h0, h1, ite_eq_left (Nat.pos_of_ne_zero hv), ite_eq_left (Nat.pos_of_ne_zero hv')]
    rfl
  have hE : EvalsTo w ρ₂ 1 bothPos 1 :=
    (EvalsTo.bin (op := .and) (EvalsTo.lt (EvalsTo.const (Nat.two_pow_pos w)) (EvalsTo.reg 0) hw1)
      (EvalsTo.lt (EvalsTo.const (Nat.two_pow_pos w)) (EvalsTo.reg 1) hw1)
      (by rw [hval]; exact hw1)).congr_val hval
  refine (Tri.ret hE).conseq (fun ρ' => Assn.le_mul_gc _) fun o ρ' h c hx => ?_
  rw [Assn.pure_credits_apply] at hx
  obtain ⟨⟨rfl, -⟩, h1'⟩ := hx
  obtain ⟨-, hc⟩ := Assn.one_apply.mp h1'
  show (⌜(Outcome.returned 1).value = 1⌝ * Assn.gc) h c
  refine Assn.pure_mul_apply.mpr ⟨rfl, ?_⟩
  rw [Assn.gc_apply]
  simp only [bothPos, Expr.size] at hc
  omega

/-- The bridge to the first layer, used on `twoCalls`. -/
theorem twoCalls_meetsProbContract {w : ℕ} {p : Program} {bf bg : ℕ}
    (hf : p.procs[bf]? = some randNonzero) (hg : p.procs[bg]? = some (twoCalls bf)) (h₀ : Heap)
    (c₀ : ℤ) :
    MeetsProbContract w p bg (twoCallsSpec.contract w () h₀ c₀)
      (fun _ _ => (2 ^ w : ENNReal)⁻¹ + (2 ^ w)⁻¹) :=
  (twoCalls_meetsP hf hg).meetsProbContract (fun _ _ _ => Assn.noDebt_pure _) () h₀ c₀

end WordRAM.Sep.ProbExamples
