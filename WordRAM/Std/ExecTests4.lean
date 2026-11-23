module

public import WordRAM.Std.Limbs

/-!
# Tests of the symbolic executor: named values of calls, quotients, constants of callees

Small tests of points 4 and 8 of the guide in the header of `WordRAM/Sep/Tactic.lean`. Each
test closes its goal with the tactics alone, or checks an error. The tests are in
`WordRAM/Std/` since the first one calls `limbsCmp`.

* `cmpCall_meets`: a call of `limbsCmp`, whose value `(b, xs, ys)` has the base `b` only in the
  facts of its pre. The step finds `b` from the hypothesis `Limbs b xs`.
* `tagCall_meets`: a call whose value has a part named only in the post. The part is given by
  hand with `sep_step from (_, 7)`. The test also checks the error of a `from` on a step that is
  not a call.
* `loadBack_meets`: a load at `a + i - n / b - 1`. Its index `i - n / b - 1 < xs.length` needs
  `0 ≤ n / b`, which `omega` does not know and `sep_omega` adds. The value is
  `xs[i - n / b - 1]`, not `xs[a + i - n / b - 1 - a]`.
* `idTwice_meets`: a credit goal with the constant `K` of a callee, `↑K * ↑x` after `ring_nf`.
-/

@[expose] public section

open WordRAM.Sep

namespace WordRAM.ExecTests4

open WordRAM.Std

/-! ### A named value fixed by the facts) -/

wram_def cmpCall (g : ℕ) (pa, pb, k) {
  c := g(pa, pb, k)
  return c
}

/-- `cmpCall` compares two numbers by a call of `limbsCmp`. -/
def cmpCallSpec : Spec (ℕ × List ℕ × List ℕ) where
  pre := fun (b, xs, ys) args => ⨆ (pa : ℕ) (pb : ℕ),
    ⌜args = [pa, pb, xs.length] ∧ ys.length = xs.length ∧ Limbs b xs ∧ Limbs b ys ∧ 1 ≤ b⌝ *
    Assn.list pa xs * Assn.list pb ys * $ (40 * xs.length + 30)
  post := fun (b, xs, ys) args v => ⨆ (pa : ℕ) (pb : ℕ),
    ⌜args = [pa, pb, xs.length] ∧
      v = cmpCode (Nat.ofDigits (2 ^ b) xs) (Nat.ofDigits (2 ^ b) ys)⌝ *
    Assn.list pa xs * Assn.list pb ys

theorem cmpCall_meets {w : ℕ} {p : Program} {f g : ℕ} (hw : 2 < 2 ^ w)
    (hp : p.procs[f]? = some (cmpCall g)) (hg : p.procs[g]? = some limbsCmp) :
    Meets w p f cmpCallSpec := by
  have := limbsCmp_meets hw hg
  sep_enter ⟨b, xs, ys⟩
  sep_run

/-! ### A named value given by hand) -/

wram_def tag (x) {
  return x
}

/-- `tag` returns its argument. The second part `t` of the value is named only in the post (a
tag that the caller chooses), so no atom and no fact fixes it. -/
def tagSpec : Spec (ℕ × ℕ) where
  pre := fun (x, _) args => ⌜args = [x]⌝ * $ 3
  post := fun (x, t) args v => ⌜args = [x] ∧ v = x ∧ t = t⌝

wram_def tagCall (g : ℕ) (x) {
  y := g(x)
  return y
}

/-- `tagCall` returns its argument, by a call of `tag`. -/
def tagCallSpec : Spec ℕ where
  pre x args := ⌜args = [x]⌝ * $ 10
  post x args v := ⌜args = [x] ∧ v = x⌝

theorem tagCall_meets {w : ℕ} {p : Program} {f g : ℕ} (hp : p.procs[f]? = some (tagCall g))
    (hg : Meets w p g tagSpec) : Meets w p f tagCallSpec := by
  sep_enter x
  fail_if_success sep_step
  sep_step from (_, 7)
  sep_run

example {w : ℕ} {p : Program} {f g : ℕ} (hp : p.procs[f]? = some (tagCall g))
    (hg : Meets w p g tagSpec) : Meets w p f tagCallSpec := by
  sep_enter x
  sep_step from (x, 7)
  fail_if_success sep_step from (x, 7)
  sep_run

/-! ### A quotient in an index, and the index of a load -/

wram_def loadBack (a, n, b, i) {
  return mem[a + i - n / b - 1]
}

/-- `loadBack` reads the cell `i - n / b - 1` of a list. -/
def loadBackSpec (w : ℕ) : Spec (List ℕ × ℕ × ℕ × ℕ) where
  pre := fun (xs, n, b, i) args => ⨆ a : ℕ, ⌜args = [a, n, b, i] ∧ n / b < i ∧ i < xs.length ∧
      1 < 2 ^ w⌝ *
    Assn.list a xs * $ 20
  post := fun (xs, n, b, i) args v => ⨆ a : ℕ,
    ⌜args = [a, n, b, i] ∧ v = xs.getD (i - n / b - 1) 0⌝ * Assn.list a xs

theorem loadBack_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some loadBack) :
    Meets w p f (loadBackSpec w) := by
  sep_enter ⟨xs, n, b, i⟩
  -- the value of the load, `xs[i - n / b - 1]`, against the `getD` of the post: the side
  -- conditions rewrite `getD` when the index is in range
  sep_run

/-! ### A credit goal with the constant of a callee -/

wram_def idTwice (g : ℕ) (x) {
  y := g(x)
  return y
}

/-- The identity, as the spec of a callee of cost `K * (x + 1)`. -/
def idSpec : Spec ℕ where
  pre x args := ⌜args = [x]⌝
  post x args v := ⌜args = [x] ∧ v = x⌝

/-- `idTwice` pays twice the cost of its callee. -/
def idTwiceSpec (K : ℕ) : Spec ℕ where
  pre x args := ⌜args = [x]⌝ * $ (2 * K * (x + 1) + 10)
  post x args v := ⌜args = [x] ∧ v = x⌝

theorem idTwice_meets {w : ℕ} {p : Program} {f g K : ℕ} (hp : p.procs[f]? = some (idTwice g))
    (hg : Meets w p g (idSpec.withCost fun x _ => K * (x + 1))) :
    Meets w p f (idTwiceSpec K) := by
  sep_enter x
  sep_run

end WordRAM.ExecTests4
