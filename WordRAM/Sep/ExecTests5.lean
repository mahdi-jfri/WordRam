module

public import WordRAM.Sep.ExecTests2

/-!
# Tests of the symbolic executor: names of facts, entailments, side conditions

Small tests of points 3, 6 and 8 of the guide in the header of `WordRAM/Sep/Tactic.lean`. Each
test closes its goal with the tactics alone. A user can read them as examples of these points.

* `zeroAt_named`, `inc2_named`: the facts of `sep_enter` and `sep_step` named with `with`.
* the entailments after them: `sep_entail` on `P ≤ R` with `gc` inside `R` or with no `gc`
  at all, on equations of the left side (`ρ = ρ₀`), on an atom with a local head, and on a
  false fact.
* the side conditions: products in two orders and powers of two, a `Function.update` in an
  address, `getD`, a fact `∀ j < n, …`, an equation of two lists of the same length, a fact
  given by a definition.
* `Outcome.value` of a constructor.
-/

@[expose] public section

open WordRAM.Sep

namespace WordRAM.ExecTests5

open WordRAM.ExecTests2

/-! ### Names of the facts -/

theorem zeroAt_named {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some zeroAt) :
    Meets w p f (zeroAtSpec w) := by
  sep_enter ⟨xs, ys, k⟩ with hk hw
  have : 1 < 2 ^ w := hw
  have : k < xs.length + ys.length := hk
  sep_run

theorem inc2_named {w : ℕ} {p : Program} {f g : ℕ} (hp : p.procs[f]? = some (inc2 g))
    (hg : Meets w p g ((incSpec w).withCost fun _ _ => 4)) :
    Meets w p f ((inc2Spec w).withCost fun _ _ => 20) := by
  sep_enter x with hx
  have : x + 2 < 2 ^ w := hx
  sep_run

/-! ### Entailments -/

/-- `gc` inside the right side. -/
example (a b : ℕ) : (a ↦ 1) * (b ↦ 2) ≤ Assn.gc * (a ↦ 1) := by
  sep_entail

/-- `gc` under a `⨆` of the right side. -/
example (a b : ℕ) : (a ↦ 1) * (b ↦ 2) ≤ ⨆ v : ℕ, ⌜v = 1⌝ * (a ↦ v) * Assn.gc := by
  sep_entail

/-- No `gc`: the entailment is exact, credits included. -/
example (a b : ℕ) : $ 3 * (a ↦ 1) * (b ↦ 2) ≤ (b ↦ 2) * ($ 1 * (a ↦ 1) * $ 2) := by
  sep_entail

/-- An equation `ρ = ρ₀` of the left side is substituted. -/
example (a : ℕ) (ρ ρ₀ : Regs) : ⌜ρ = ρ₀⌝ * (a ↦ ρ 1) ≤ (a ↦ ρ₀ 1) * Assn.gc := by
  sep_entail

/-- An atom whose head is a local, against a `⨆`. -/
example (X : ℕ → Assn) : X 3 ≤ (⨆ a : ℕ, ⌜a = 3⌝ * X a) * Assn.gc := by
  sep_entail

/-- A fact that is an equation of two constructors closes the goal. -/
example (a v : ℕ) : ⌜Outcome.returned v = Outcome.normal⌝ * (a ↦ 1) ≤ (a ↦ 2) := by
  sep_entail

/-! ### Side conditions -/

/-- Products in two orders, and a power of two. -/
example (L h x : ℕ) (hx : x < L * 2 ^ h) : x < 2 ^ h * L ∧ 0 < 2 ^ h := by
  constructor <;> sep_omega

/-- `Function.update` in an address. -/
example (f : ℕ → ℕ) (a : ℕ) : (Function.update f 4 a 3 ↦ 1) ≤ (f 3 ↦ 1) * Assn.gc := by
  sep_entail

/-- `getD` in a value. -/
example (a : ℕ) (xs : List ℕ) (h : 2 < xs.length) :
    (a ↦ xs.getD 1 0) ≤ (a ↦ xs[1]) * Assn.gc := by
  sep_entail

/-- A fact `∀ j < n, …` from two such facts of the context. -/
example (a n : ℕ) (u v t : ℕ → ℕ) (h1 : ∀ j < n, u j = v j) (h2 : ∀ j < n, v j = t j) :
    (a ↦ 1) ≤ ⌜∀ j < n, u j = t j⌝ * (a ↦ 1) * Assn.gc := by
  sep_entail

/-- An equation of two lists whose arguments are equal numbers. -/
example (a n : ℕ) (l : List ℕ) (h : l.length = n) :
    (a ↦ 1) ≤ ⌜List.replicate l.length 0 = List.replicate n 0⌝ * (a ↦ 1) * Assn.gc := by
  sep_entail

/-- A fact given by a definition. -/
def IsThree (n : ℕ) : Prop := n = 3

example (a n : ℕ) (h : n = 3) : (a ↦ 1) ≤ ⌜IsThree n⌝ * (a ↦ 1) * Assn.gc := by
  sep_entail

/-! ### `Outcome.value` -/

example (a v : ℕ) : (a ↦ (Outcome.returned v).value) ≤ (a ↦ v) * Assn.gc := by
  sep_entail

end WordRAM.ExecTests5
