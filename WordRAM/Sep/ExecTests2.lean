module

public import WordRAM.Sep.Tactic
public import WordRAM.Syntax
public import WordRAM.Sep.CostSpec

/-!
# Tests of the symbolic executor: specifications, names, loops and calls

Small tests of the guide in the header of `WordRAM/Sep/Tactic.lean`. Each test closes its goal
with the tactics alone, or shows the goal that is left. A user can read them as examples.

* `inc_meets`, `inc2_meets`: the post of a specification with `withCost` is unfolded after a
  call and at the end of a body.
* `post_le_post`: an entailment between two posts, with `⨆` on the left.
* `zeroAt_meets`: the index of a store is in range by the length of a merge (the simp set
  `sep_len`).
* `dbl_meets`, `len_meets`, `lenOf_meets`, `down_meets`: the names of values, and the
  substitution of equations.
* `downK_meets`: credits with products and a truncated subtraction.
* the example after `zeros`: `sep_for` says what the control of a loop costs.
* `copyT_meets`: a temporary register in a counter loop.
* `decAll_meets`: a call last in a loop body.
* `dbl_meets'`: `sep_exists`.
* `cdown_meets`: a recursive procedure with `meets_of_below`.
* the example after `readAt`: the error of a load names the side condition.
* `addr_meets`: the word fact of a list atom.
* `bump_meets`: a load in the test of a `while` loop.
-/

@[expose] public section

open WordRAM.Sep

namespace WordRAM.ExecTests2

/-! ### Specifications with a cost -/

wram_def inc (x) {
  return x + 1
}

/-- `inc` adds one. -/
def incSpec (w : ℕ) : Spec ℕ where
  pre x args := ⌜args = [x] ∧ x + 1 < 2 ^ w⌝
  post x args v := ⌜args = [x] ∧ v = x + 1⌝

theorem inc_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some inc) :
    Meets w p f ((incSpec w).withCost fun _ _ => 4) := by
  sep_enter x
  sep_run

wram_def inc2 (g : ℕ) (x) {
  r := g(x)
  r := g(r)
  return r
}

/-- `inc2` adds two, by two calls of `inc`. -/
def inc2Spec (w : ℕ) : Spec ℕ where
  pre x args := ⌜args = [x] ∧ x + 2 < 2 ^ w⌝
  post x args v := ⌜args = [x] ∧ v = x + 2⌝

theorem inc2_meets {w : ℕ} {p : Program} {f g : ℕ} (hp : p.procs[f]? = some (inc2 g))
    (hg : Meets w p g ((incSpec w).withCost fun _ _ => 4)) :
    Meets w p f ((inc2Spec w).withCost fun _ _ => 20) := by
  sep_enter x
  sep_run

/-! ### `⨆` on the left -/

/-- A post with a value that is not an argument. -/
def boxSpec : Spec (List ℕ) where
  pre xs args := ⨆ a : ℕ, ⌜args = [a]⌝ * Assn.list a xs
  post xs args _ := ⨆ (a : ℕ) (ys : List ℕ), ⌜args = [a] ∧ ys.length = xs.length⌝ *
    Assn.list a ys

/-- The same post, which names the list. -/
def boxSpec' : Spec (List ℕ) where
  pre := boxSpec.pre
  post xs args _ := ⨆ (a : ℕ) (ys : List ℕ) (n : ℕ), ⌜args = [a] ∧ n = xs.length ∧
    ys.length = n⌝ * Assn.list a ys

example (xs : List ℕ) (args : List ℕ) (v : ℕ) :
    boxSpec.post xs args v ≤ boxSpec'.post xs args v * Assn.gc := by
  sep_entail

/-! ### Lengths of list functions -/

wram_def zeroAt (d, k) {
  mem[d + k] := 0
  return 0
}

/-- `zeroAt` clears cell `k` of the merge of two lists. -/
def zeroAtSpec (w : ℕ) : Spec (List ℕ × List ℕ × ℕ) where
  pre := fun (xs, ys, k) args => ⨆ d : ℕ, ⌜args = [d, k] ∧ k < xs.length + ys.length ∧
    1 < 2 ^ w⌝ * Assn.list d (xs.merge ys) * $ 10
  post := fun (xs, ys, k) args _ => ⨆ d : ℕ, ⌜args = [d, k]⌝ *
    Assn.list d ((xs.merge ys).set k 0)

theorem zeroAt_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some zeroAt) :
    Meets w p f (zeroAtSpec w) := by
  sep_enter ⟨xs, ys, k⟩
  sep_run

/-! ### Names and substitutions -/

/-- A register named `h`, next to a hypothesis `h` of the user. -/
wram_def dbl (x) {
  h := x + x
  return h
}

def dblSpec (w : ℕ) : Spec ℕ where
  pre x args := ⌜args = [x] ∧ x + x < 2 ^ w⌝ * $ 10
  post x args v := ⌜args = [x] ∧ v = x + x⌝

theorem dbl_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some dbl) :
    Meets w p f (dblSpec w) := by
  sep_enter x
  sep_step
  guard_hyp h : x + x < 2 ^ w
  sep_run

/-- `len` returns the length of a list. -/
wram_def len (a, n) {
  return n
}

def lenSpec : Spec (List ℕ) where
  pre xs args := ⨆ a : ℕ, ⌜args = [a, xs.length]⌝ * Assn.list a xs * $ 2
  post xs args v := ⨆ a : ℕ, ⌜args = [a, xs.length] ∧ v = xs.length⌝ * Assn.list a xs

theorem len_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some len) :
    Meets w p f lenSpec := by
  sep_enter xs
  sep_run

/-- Calls `len` on the second list, whose length is the register `n`. The register `m` keeps
its name after the call, and the result is substituted. -/
wram_def lenOf (g : ℕ) (a, b, n) {
  m := n + 0
  r := g(b, m)
  return r
}

def lenOfSpec : Spec (List ℕ × List ℕ) where
  pre := fun (xs, ys) args => ⨆ (a : ℕ) (b : ℕ), ⌜args = [a, b, xs.length] ∧
    ys.length = xs.length⌝ * Assn.list a xs * Assn.list b ys * $ 20
  post := fun (xs, ys) args v => ⨆ (a : ℕ) (b : ℕ), ⌜args = [a, b, xs.length] ∧ v = ys.length⌝ *
    Assn.list a xs * Assn.list b ys

theorem lenOf_meets {w : ℕ} {p : Program} {f g : ℕ} (hp : p.procs[f]? = some (lenOf g))
    (hg : Meets w p g lenSpec) : Meets w p f lenOfSpec := by
  sep_enter ⟨xs, ys⟩
  sep_step
  sep_step
  guard_hyp hm : m = xs.length + 0
  sep_run

/-- A count down; the exit test `i = 0` is substituted. -/
wram_def down (n) {
  while n {
    n := n - 1
  }
  return n
}

def downSpec : Spec ℕ where
  pre n args := ⌜args = [n]⌝ * $ (10 * n + 10)
  post n args v := ⌜args = [n] ∧ v = 0⌝

theorem down_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some down) : Meets w p f downSpec := by
  sep_enter n
  sep_while (fun i : ℕ => (⟨[i], True, 10 * i + 8, []⟩ : SInv)) (fun i => i) from n with i
  · sep_run
  · fail_if_success have := hcond
    sep_run

/-! ### Credits with products -/

/-- A count down that pays `m + 10` per turn: the credit goals have products `(m + 10) * i`
and the truncated `i - 1`. -/
theorem downK_meets {w : ℕ} {p : Program} {f : ℕ} (m : ℕ) (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some down) :
    Meets w p f ⟨fun n args => ⌜args = [n]⌝ * $ ((m + 10) * n + 10), downSpec.post⟩ := by
  sep_enter n
  sep_while (fun i : ℕ => (⟨[i], True, (m + 10) * i + 8, []⟩ : SInv)) (fun i => i) from n with i
  · sep_run
  · sep_run

/-! ### The cost of a `for` loop -/

wram_def zeros (a, n) {
  for i in 0 .. n {
    mem[a + i] := 0
  }
  return 0
}

-- The credits `5 * n + 8` cannot pay for the loop: `sep_for` says the cost of the control of
-- the loop, `(n - 0) * 9 + 8`. The proof stops there (`drop error` drops its unsolved goals).
/--
info: sep_for: the control of the loop costs 9 credits per turn (the size of the bound plus 8) and 8 once (the sizes of both bounds plus 6), that is `(xs.length - 0) * 9 + 8`. The credits at the entry must pay this and the credits of the invariant at the first index; this goal stays:
  0 ≤ 5 * ↑xs.length + 8 - ↑((xs.length - 0) * 9 + 8) - (5 * (↑xs.length - ↑0) + 4)
-/
#guard_msgs (info, drop error) in
example {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w) (hp : p.procs[f]? = some zeros) :
    Meets w p f ⟨fun xs args => ⨆ a : ℕ, ⌜args = [a, xs.length] ∧ a + xs.length < 2 ^ w⌝ *
      Assn.list a xs * $ (5 * xs.length + 8), fun xs args _ => ⨆ a : ℕ,
      ⌜args = [a, xs.length]⌝ * Assn.list a (List.replicate xs.length 0)⟩ := by
  sep_enter xs
  sep_for fun i => ⟨[a, xs.length, i], i ≤ xs.length, 5 * (xs.length - i) + 4,
    [Assn.list a (List.replicate i 0 ++ xs.drop i)]⟩

/-! ### A temporary register in a counter loop -/

/-- `s` holds the cell of the last turn at the top of each turn. -/
wram_def copyT (a, b, k) {
  s := 0
  for i in 0 .. k {
    s := mem[a + i]
    mem[b + i] := s
  }
  return 0
}

def copyTSpec : Spec (List ℕ × List ℕ) where
  pre := fun (xs, ys) args => ⨆ (a : ℕ) (b : ℕ), ⌜args = [a, b, xs.length] ∧
    ys.length = xs.length⌝ * Assn.list a xs * Assn.list b ys * $ (20 * xs.length + 20)
  post := fun (xs, _) args _ => ⨆ (a : ℕ) (b : ℕ), ⌜args = [a, b, xs.length]⌝ *
    Assn.list a xs * Assn.list b xs

theorem take_drop_set {xs ys : List ℕ} {i : ℕ} (hi : i < xs.length)
    (h : ys.length = xs.length) :
    (xs.take i ++ ys.drop i).set i xs[i] = xs.take (i + 1) ++ ys.drop (i + 1) := by
  rw [List.set_append_right _ _ (by simp), List.length_take, min_eq_left (by wr_omega),
    Nat.sub_self, List.drop_eq_getElem_cons (by wr_omega), List.set_cons_zero]
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.append_assoc]
  rfl

theorem copyT_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some copyT) : Meets w p f copyTSpec := by
  sep_enter ⟨xs, ys⟩
  sep_step
  sep_for (fun i (t : ℕ) => ⟨[a, b, xs.length, t, i], i ≤ xs.length, 11 * (xs.length - i) + 4,
    [Assn.list a xs, Assn.list b (xs.take i ++ ys.drop i)]⟩) with t
  · sep_run
    exact take_drop_set hhi h
  · sep_run

/-! ### A call last in a loop body -/

/-- The cell at `a` goes down by one. -/
def decSpec : Spec ℕ where
  pre k args := ⨆ a : ℕ, ⌜args = [a] ∧ 0 < k⌝ * (a ↦ k)
  post k args v := ⨆ a : ℕ, ⌜args = [a] ∧ v = 0⌝ * (a ↦ k - 1)

/-- Calls `g` on the cell `a` `n` times; the call is the last statement of the body. -/
wram_def decAll (g : ℕ) (a, n) {
  r := 0
  while n {
    n := n - 1
    r := g(a)
  }
  return 0
}

theorem decAll_meets {w : ℕ} {p : Program} {f g : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some (decAll g)) (hg : Meets w p g (decSpec.withCost fun _ _ => 5)) :
    Meets w p f ⟨fun n args => ⨆ a : ℕ, ⌜args = [a, n]⌝ * (a ↦ n) * $ (20 * n + 20),
      fun n args _ => ⨆ a : ℕ, ⌜args = [a, n]⌝ * (a ↦ 0)⟩ := by
  sep_enter n
  sep_step
  sep_while (fun x : ℕ × ℕ => (⟨[a, x.1, x.2], True, 20 * x.1 + 10, [a ↦ x.1]⟩ : SInv))
    (fun x => x.1) from (n, 0) with ⟨k, r⟩
  · sep_run
  · sep_run

/-! ### A value of a `⨆` that the atoms do not fix -/

/-- The value `k` with `v = 2 * k` is not found by matching; `sep_run` leaves the entailment,
and `sep_exists x` gives it. -/
theorem dbl_meets' {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some dbl) :
    Meets w p f ⟨(dblSpec w).pre, fun x args v => ⨆ k : ℕ, ⌜args = [x] ∧ v = 2 * k⌝⟩ := by
  sep_enter x
  sep_run
  sep_exists x

/-! ### A recursive procedure -/

/-- Calls itself on `n - 1` until `n` is below one. -/
wram_def cdown (self : ℕ) (n) {
  if n < 1 { return 0 }
  r := self(n - 1)
  return 0
}

def cdownSpec : Spec ℕ where
  pre n args := ⌜args = [n]⌝ * $ (30 * n + 30)
  post n args v := ⌜args = [n] ∧ v = 0⌝

/-- `meets_of_below` gives a `Meets` goal, which `sep_enter` takes. -/
theorem cdown_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some (cdown f)) : Meets w p f cdownSpec := by
  refine meets_of_below (fun n _ => n) hp fun N hN => ?_
  sep_enter n
  sep_run

/-! ### The side condition that a load needs -/

wram_def readAt (a, k) {
  return mem[a + k]
}

-- Without `k < xs.length`, no atom has the cell; the error names the side condition.
/--
error: sep: no owned atom has the cell at the address
  a + k
the atoms are
  [Assn.list a xs]
an atom has the cell if these side conditions hold, which the tactics could not prove:
  k < xs.length
-/
#guard_msgs in
example {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some readAt) :
    Meets w p f ⟨fun xs args => ⨆ (a : ℕ) (k : ℕ), ⌜args = [a, k]⌝ * Assn.list a xs * $ 10,
      fun xs args _ => ⨆ (a : ℕ) (k : ℕ), ⌜args = [a, k]⌝ * Assn.list a xs⟩ := by
  sep_enter xs
  sep_run

/-! ### Word facts of atoms -/

/-- The address `a + m` inside a list at `a` is a word, by the word fact of the list atom. -/
wram_def addr (a, m) {
  return a + m
}

def addrSpec : Spec (List ℕ × ℕ) where
  pre := fun (xs, m) args => ⨆ a : ℕ, ⌜args = [a, m] ∧ m < xs.length⌝ * Assn.list a xs * $ 4
  post := fun (xs, m) args v => ⨆ a : ℕ, ⌜args = [a, m] ∧ v = a + m⌝ * Assn.list a xs

theorem addr_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some addr) :
    Meets w p f addrSpec := by
  sep_enter ⟨xs, m⟩
  sep_run

/-! ### A load in the test of a loop -/

/-- Adds one to cell `i` of the list at `a` until it is at least `5`. -/
wram_def bump (a, i) {
  while mem[a + i] < 5 {
    mem[a + i] := mem[a + i] + 1
  }
  return 0
}

def bumpSpec : Spec (List ℕ) where
  pre xs args := ⨆ (a : ℕ) (i : ℕ), ⌜args = [a, i] ∧ i < xs.length⌝ * Assn.list a xs * $ 130
  post _ args _ := ⨆ (a : ℕ) (i : ℕ) (l : List ℕ), ⌜args = [a, i]⌝ * Assn.list a l

/-- The index `(l, j)` of the invariant says nothing of `l.length` against the list at the entry,
so the fit `a + j < 2 ^ w` of the address in the test comes from the cell of `Assn.list a l`
that the test reads, as in a statement. -/
theorem bump_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 5 < 2 ^ w)
    (hp : p.procs[f]? = some bump) : Meets w p f bumpSpec := by
  sep_enter xs
  sep_while (fun q : List ℕ × ℕ => (⟨[a, q.2], q.2 < q.1.length,
    20 * ((5 - q.1.getD q.2 0 : ℕ) : ℤ) + 20, [Assn.list a q.1]⟩ : SInv))
    (fun q => 5 - q.1.getD q.2 0) from (xs, i) with ⟨l, j⟩
  · -- the test is the cell `j`; the measure goes down
    have h₁ : l.getD j 0 = l[j] := by simp [hinv]
    have h₂ : (l.set j (l[j] + 1)).getD j 0 = l[j] + 1 := by simp [hinv]
    sep_run
  · sep_run

end WordRAM.ExecTests2
