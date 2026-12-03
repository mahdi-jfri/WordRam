module

public import WordRAM.Wide.SimulateExpr
public import WordRAM.Std.ListFacts

/-!
# Host procedures of the entry

* `putLimbs (v, dst)` writes the `L` limbs of the host word `v` at `dst`.
* `getLimbs (a)` returns the value of the `L` limbs at `a`, when it is a host word.

It also defines `encode L h xs`, the list of the `L` limbs of each word of `xs`: the input and
the output of the host, as the main theorems state them. The rest of the file is a step of the
proof of `wide_runsTo` (`WordRAM/Wide/Theorem.lean`).
-/

@[expose] public section

open WordRAM.Sep

namespace WordRAM.Wide

/-! ### Limbs of a host word -/

wram_def putLimbs (L B : ℕ) (v, dst) {
  for i in 0 .. L {
    mem[dst + i] := v % B
    v := v / B
  }
  return 0
}

/-- `putLimbs` writes the limbs of `v` over the `L` cells at `dst`. -/
def putLimbsSpec (w L h : ℕ) : Spec (ℕ × List ℕ) where
  pre := fun (v, zs) args => ⨆ dst : ℕ, ⌜args = [v, dst] ∧ zs.length = L ∧ 1 < 2 ^ w ∧
    L < 2 ^ w ∧ 2 ^ h < 2 ^ w⌝ * Assn.list dst zs
  post := fun (v, _) args r => ⨆ dst : ℕ, ⌜args = [v, dst] ∧ r = 0⌝ *
    Assn.list dst (limbsOf L h v)

theorem div_pow_succ (v h i : ℕ) : v / 2 ^ (h * i) / 2 ^ h = v / 2 ^ (h * (i + 1)) := by
  rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.mul_add_one]

theorem putLimbs_meets {w L h : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some (putLimbs L (2 ^ h))) :
    Meets w p f ((putLimbsSpec w L h).withCost fun _ _ => 22 * L + 10) := by
  sep_enter ⟨v, zs⟩
  sep_for fun i => ⟨[v / 2 ^ (h * i), dst, i], i ≤ L, 13 * (L - i) + 2,
    [Assn.list dst ((limbsOf L h v).take i ++ zs.drop i)]⟩
  · sep_run
    all_goals first
      | exact div_pow_succ v h i
      | exact WordRAM.Std.set_take_append_drop (by simp; wr_omega) (by simp; wr_omega) (getElem_limbsOf _)
  · sep_run
    rw [List.drop_of_length_le (by wr_omega), List.append_nil, List.take_of_length_le (by simp)]

wram_def getLimbs (L B : ℕ) (a) {
  v := 0
  i := L
  while i {
    i := i - 1
    v := v * B + mem[a + i]
  }
  return v
}

/-- `getLimbs` returns the value of the limbs of `x` at `a`, when `x` is a host word. -/
def getLimbsSpec (w L h : ℕ) : Spec ℕ where
  pre := fun x args => ⨆ a : ℕ, ⌜args = [a] ∧ x < 2 ^ w ∧ x < 2 ^ (h * L) ∧ L < 2 ^ w ∧
    2 ^ h < 2 ^ w⌝ * Assn.list a (limbsOf L h x)
  post := fun x args r => ⨆ a : ℕ, ⌜args = [a] ∧ r = x⌝ * Assn.list a (limbsOf L h x)

theorem div_pow_pred {x h i : ℕ} (hi : i ≠ 0) :
    x / 2 ^ (h * i) * 2 ^ h + x / 2 ^ (h * (i - 1)) % 2 ^ h = x / 2 ^ (h * (i - 1)) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by wr_omega⟩
  rw [Nat.add_sub_cancel, ← div_pow_succ, mul_comm]
  exact Nat.div_add_mod _ _

theorem getLimbs_meets {w L h : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some (getLimbs L (2 ^ h))) :
    Meets w p f ((getLimbsSpec w L h).withCost fun _ _ => 20 * L + 11) := by
  sep_enter x
  sep_run
  sep_while (fun i : ℕ => (⟨[a, x / 2 ^ (h * i), i], i ≤ L, 20 * i + 4,
      [Assn.list a (limbsOf L h x)]⟩ : SInv)) (fun i => i) from L with i
  · sep_run
    all_goals
      have key : x / 2 ^ (h * i) * 2 ^ h + (limbsOf L h x)[i - 1]'(by simp; wr_omega) =
          x / 2 ^ (h * (i - 1)) := by
        rw [getElem_limbsOf]; exact div_pow_pred (by wr_omega)
      have := Nat.div_le_self x (2 ^ (h * (i - 1)))
      first | exact key | wr_omega
  · sep_run
  · exact (Nat.div_eq_of_lt (by assumption : x < 2 ^ (h * L))).symm

/-! ### Encoded lists -/

/-- A list of wide values, each as `L` limbs of `h` bits. -/
def encode (L h : ℕ) (xs : List ℕ) : List ℕ := xs.flatMap (limbsOf L h)

@[simp, sep_len] theorem length_encode (L h : ℕ) (xs : List ℕ) :
    (encode L h xs).length = L * xs.length := by
  induction xs with
  | nil => simp [encode]
  | cons x xs ih =>
    simp only [encode, List.flatMap_cons, List.length_append, length_limbsOf] at ih ⊢
    rw [ih, List.length_cons, Nat.mul_add_one]; wr_omega

theorem list_encode_drop {L h : ℕ} {x : List ℕ} {i : ℕ} (hi : i < x.length) (a : ℕ) :
    Assn.list a (encode L h (x.drop i)) =
      Assn.list a (limbsOf L h x[i]) * Assn.list (a + L) (encode L h (x.drop (i + 1))) := by
  rw [List.drop_eq_getElem_cons hi, encode, List.flatMap_cons, Assn.list_append, length_limbsOf]
  rfl

theorem list_encode_take {L h : ℕ} {x : List ℕ} {i : ℕ} (hi : i < x.length) {a : ℕ}
    (ha : a = i * L) :
    Assn.list 0 (encode L h (x.take i)) * Assn.list a (limbsOf L h x[i]) =
      Assn.list 0 (encode L h (x.take (i + 1))) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi]
  simp only [Option.toList_some, encode, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil]
  rw [Assn.list_append, zero_add]
  congr 2
  rw [ha, ← encode, length_encode, List.length_take, Nat.min_eq_left hi.le, mul_comm]

/-! ### Building the trie from the input -/

/-- The guest memory after the first `i` input words are written. -/
def buildF (x : List ℕ) (i : ℕ) : ℕ → ℕ := fun q => if q < i then x.getD q 0 else 0

theorem buildF_succ {x : List ℕ} {i : ℕ} (hi : i < x.length) :
    Function.update (buildF x i) i x[i] = buildF x (i + 1) := by
  ext q
  simp only [buildF, Function.update]
  by_cases hq : q = i
  · subst hq; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  · rw [dite_eq_right_iff.mpr (fun h => absurd h hq)]
    by_cases hq' : q < i
    · rw [ite_eq_left hq', ite_eq_left (by wr_omega)]
    · rw [ite_eq_right hq', ite_eq_right (by wr_omega)]

theorem list_encode_zero (L h : ℕ) (x : List ℕ) :
    Assn.list 0 (encode L h x) =
      Assn.list 0 (encode L h (x.take 0)) * Assn.list 0 (encode L h (x.drop 0)) := by
  simp [encode]

theorem trie_buildF_zero (L h D rt : ℕ) (x : List ℕ) :
    trie L h D rt (fun _ => 0) = trie L h D rt (buildF x 0) := by
  congr 1

theorem trie_len (L h D rt i : ℕ) (f : ℕ → ℕ) :
    trie L h D rt f = trie L h (limbsOf D h i).length rt f := by
  rw [length_limbsOf]

wram_def wideBuild (L D putK trW : ℕ) (n, rt, kb, hp) {
  i := 0
  a := 0
  while i < n {
    x := putK(i, kb)
    hp := trW(rt, D, kb, a, hp)
    i := i + 1
    a := a + L
  }
  return hp
}

/-- `wideBuild` writes the `n` input words (at `0`, `L` limbs each) into the trie at `rt`, with
the key buffer at `kb`, and the trie nodes from the free cells at `hp`. -/
def wideBuildSpec (w L h D : ℕ) : Spec (List ℕ × List ℕ × ℕ) where
  pre := fun (x, ks, m) args => ⨆ (rt : ℕ) (kb : ℕ) (hp : ℕ),
    ⌜args = [x.length, rt, kb, hp] ∧ rt ≠ 0 ∧ hp ≠ 0 ∧ ks.length = D ∧
      x.length ≤ 2 ^ (h * D) ∧ x.length * (D * (L + 2 ^ h)) ≤ m ∧ 1 < 2 ^ w ∧ D < 2 ^ w ∧
      L + 2 ^ h < 2 ^ w ∧ kb + D < 2 ^ w ∧ hp + m < 2 ^ w ∧ L * x.length < 2 ^ w⌝ *
      Assn.list 0 (encode L h x) * trie L h D rt (fun _ => 0) * Assn.list kb ks *
      Assn.free hp m
  post := fun (x, _, m) args hp' => ⨆ (rt : ℕ) (kb : ℕ) (hp : ℕ) (ks' : List ℕ),
    ⌜args = [x.length, rt, kb, hp] ∧ hp ≤ hp' ∧ hp' ≤ hp + x.length * (D * (L + 2 ^ h)) ∧
      ks'.length = D⌝ *
      Assn.list 0 (encode L h x) * trie L h D rt (buildF x x.length) * Assn.list kb ks' *
      Assn.free hp' (hp + m - hp')

theorem wideBuild_meets {w L h D : ℕ} {p : Program} {f putK trW : ℕ}
    (hpf : p.procs[f]? = some (wideBuild L D putK trW))
    (hput : Meets w p putK ((putLimbsSpec w D h).withCost fun _ _ => 22 * D + 10))
    (htr : Meets w p trW ((trieWriteSpec w L h).withCost fun x _ => 50 * x.1.length + 17 * L + 40)) :
    Meets w p f ((wideBuildSpec w L h D).withCost fun x _ =>
      (72 * D + 17 * L + 80) * x.1.length + 20) := by
  sep_enter ⟨x, ks, m⟩
  sep_run
  sep_apply list_encode_zero L h x
  sep_apply trie_buildF_zero L h D rt x
  sep_while (fun (t : ℕ × ℕ × ℕ × List ℕ) => (⟨[x.length, rt, kb, t.2.2.1, t.1, t.2.1, 0],
      t.1 ≤ x.length ∧ t.2.1 = t.1 * L ∧ hp ≤ t.2.2.1 ∧
        t.2.2.1 + (x.length - t.1) * (D * (L + 2 ^ h)) ≤ hp + x.length * (D * (L + 2 ^ h)) ∧
        t.2.2.2.length = D,
      (72 * D + 17 * L + 80) * (x.length - t.1) + 6,
      [Assn.list 0 (encode L h (x.take t.1)), Assn.list t.2.1 (encode L h (x.drop t.1)),
        trie L h D rt (buildF x t.1), Assn.list kb t.2.2.2,
        Assn.free t.2.2.1 (hp + m - t.2.2.1)]⟩ : SInv))
    (fun t => x.length - t.1) from ⟨0, 0, hp, ks⟩ with ⟨i, a, hp₁, ks₁⟩
  · have hks : ∀ k ∈ limbsOf D h i, k < 2 ^ h := fun k hk => lt_of_mem_limbsOf hk
    have hK : D * (L + 2 ^ h) ≤ (x.length - i) * (D * (L + 2 ^ h)) :=
      Nat.le_mul_of_pos_left _ (by wr_omega)
    have hsplit : (x.length - i) * (D * (L + 2 ^ h)) =
        (x.length - (i + 1)) * (D * (L + 2 ^ h)) + D * (L + 2 ^ h) := by
      rw [show x.length - i = x.length - (i + 1) + 1 by wr_omega]; ring
    have haL : a + L ≤ L * x.length := by
      rw [hinv_1, show i * L + L = L * (i + 1) by ring]; exact Nat.mul_le_mul_left _ hcond
    have hkey : keyOf h (limbsOf D h i) = i := by
      rw [keyOf_limbsOf]; exact Nat.mod_eq_of_lt (by wr_omega)
    sep_step
    sep_apply list_encode_drop hcond a
    sep_apply trie_len L h D rt i (buildF x i)
    sep_step
    sep_apply list_encode_take hcond hinv_1
    sep_run
    all_goals first
      | wr_omega
      | (rw [hkey]; exact buildF_succ hcond)
  · have hi : i = x.length := by wr_omega
    subst hi
    sep_run

/-! ### Reading the output from the trie -/

theorem list_drop_split {zs : List ℕ} {a L i : ℕ} (h : (i + 1) * L ≤ zs.length) :
    Assn.list a (zs.drop (i * L)) =
      Assn.list a ((zs.drop (i * L)).take L) * Assn.list (a + L) (zs.drop ((i + 1) * L)) := by
  conv_lhs => rw [← List.take_append_drop L (zs.drop (i * L))]
  rw [Assn.list_append, List.drop_drop, List.length_take, List.length_drop,
    Nat.min_eq_left (by rw [Nat.add_one_mul] at h; wr_omega), Nat.add_one_mul]

theorem list_out_zero (L h d : ℕ) (g : ℕ → ℕ) (zs : List ℕ) :
    Assn.list d zs =
      Assn.list d (encode L h ((List.range 0).map g)) * Assn.list d (zs.drop (0 * L)) := by
  simp [encode]

theorem list_encode_range {L h : ℕ} {g : ℕ → ℕ} {d i a k : ℕ} (ha : a = d + i * L) (hk : k = i) :
    Assn.list d (encode L h ((List.range i).map g)) * Assn.list a (limbsOf L h (g k)) =
      Assn.list d (encode L h ((List.range (i + 1)).map g)) := by
  subst hk
  rw [List.range_succ, List.map_append]
  simp only [encode, List.flatMap_append, List.map_cons, List.map_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]
  rw [Assn.list_append]
  congr 2
  rw [ha, ← encode, length_encode, List.length_map, List.length_range, mul_comm]

wram_def wideOut (L D putK trR : ℕ) (n, rt, kb, d) {
  i := 0
  a := d
  while i < n {
    x := putK(i, kb)
    x := trR(rt, D, kb, a)
    i := i + 1
    a := a + L
  }
  return 0
}

/-- `wideOut` writes the values of the trie at the keys `0, …, n - 1`, each as `L` limbs, over
the cells from `d` on. -/
def wideOutSpec (w L h D : ℕ) : Spec (ℕ × (ℕ → ℕ) × List ℕ × List ℕ) where
  pre := fun (n, g, zs, ks) args => ⨆ (rt : ℕ) (kb : ℕ) (d : ℕ),
    ⌜args = [n, rt, kb, d] ∧ zs.length = L * n ∧ ks.length = D ∧ n ≤ 2 ^ (h * D) ∧ 1 < 2 ^ w ∧
      D < 2 ^ w ∧ L < 2 ^ w ∧ 2 ^ h < 2 ^ w ∧ kb + D < 2 ^ w ∧ d + L * n < 2 ^ w⌝ *
      Assn.list d zs * trie L h D rt g * Assn.list kb ks
  post := fun (n, g, _, _) args r => ⨆ (rt : ℕ) (kb : ℕ) (d : ℕ) (ks' : List ℕ),
    ⌜args = [n, rt, kb, d] ∧ r = 0 ∧ ks'.length = D⌝ *
      Assn.list d (encode L h ((List.range n).map g)) * trie L h D rt g * Assn.list kb ks'

theorem wideOut_meets {w L h D : ℕ} {p : Program} {f putK trR : ℕ}
    (hpf : p.procs[f]? = some (wideOut L D putK trR))
    (hput : Meets w p putK ((putLimbsSpec w D h).withCost fun _ _ => 22 * D + 10))
    (htr : Meets w p trR ((trieReadSpec w L h).withCost fun x _ => 40 * x.1.length + 17 * L + 40)) :
    Meets w p f ((wideOutSpec w L h D).withCost fun x _ =>
      (62 * D + 17 * L + 80) * x.1 + 20) := by
  sep_enter ⟨n, g, zs, ks⟩ with hzs
  sep_run
  sep_apply list_out_zero L h d g zs
  sep_while (fun (t : ℕ × ℕ × List ℕ) => (⟨[n, rt, kb, d, t.1, t.2.1, 0],
      t.1 ≤ n ∧ t.2.1 = d + t.1 * L ∧ t.2.2.length = D,
      (62 * D + 17 * L + 80) * (n - t.1) + 6,
      [Assn.list d (encode L h ((List.range t.1).map g)), Assn.list t.2.1 (zs.drop (t.1 * L)),
        trie L h D rt g, Assn.list kb t.2.2]⟩ : SInv))
    (fun t => n - t.1) from ⟨0, d, ks⟩ with ⟨i, a, ks₁⟩
  · have hiL : (i + 1) * L ≤ zs.length := by
      rw [hzs, mul_comm L n]; exact Nat.mul_le_mul_right _ hcond
    have haL : a + L ≤ d + L * n := by
      rw [hinv_1, mul_comm L n, add_assoc, ← Nat.add_one_mul]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hcond) _
    have hkey : keyOf h (limbsOf D h i) = i := by
      rw [keyOf_limbsOf]; exact Nat.mod_eq_of_lt (by wr_omega)
    have hlen : ((zs.drop (i * L)).take L).length = L := by
      simp only [List.length_take, List.length_drop]; rw [Nat.add_one_mul] at hiL; wr_omega
    have hks : ∀ k ∈ limbsOf D h i, k < 2 ^ h := fun k hk => lt_of_mem_limbsOf hk
    sep_step
    sep_apply list_drop_split (zs := zs) (a := a) (L := L) (i := i) hiL
    sep_apply trie_len L h D rt i g
    sep_step
    sep_apply list_encode_range (L := L) (h := h) (g := g) hinv_1 hkey
    sep_run
  · have hi : i = n := by wr_omega
    subst hi
    sep_run

/-! ### Moving a list down -/

wram_def moveDown (src, dst, m) {
  for i in 0 .. m {
    mem[dst + i] := mem[src + i]
  }
  return 0
}

/-- `moveDown` on the list `zs` at `d`: the `m` cells from `d + k` on are copied to the cells from
`d` on, from the bottom up. The ranges may overlap. -/
def moveDownSpec (w : ℕ) : Spec (ℕ × List ℕ × ℕ × ℕ) where
  pre := fun (d, zs, k, m) args =>
    ⌜args = [d + k, d, m] ∧ zs.length = k + m ∧ 1 < 2 ^ w⌝ * Assn.list d zs
  post := fun (d, zs, k, m) _ v => ⌜v = 0⌝ * Assn.list d (zs.drop k ++ zs.drop m)

/-- The store of turn `i` of `moveDown`: cell `i` gets the old cell `k + i`, which is not written
yet since `i ≤ k + i`. -/
theorem moveDown_set {zs : List ℕ} {k m i : ℕ} (hz : zs.length = k + m) (hi : i < m)
    (hlt : k + i < ((zs.drop k).take i ++ zs.drop i).length) :
    ((zs.drop k).take i ++ zs.drop i).set i (((zs.drop k).take i ++ zs.drop i)[k + i]) =
      (zs.drop k).take (i + 1) ++ zs.drop (i + 1) := by
  have hti : ((zs.drop k).take i).length = i := by simp; wr_omega
  refine WordRAM.Std.set_take_append_drop (by simp; wr_omega) (by simp) ?_
  rw [List.getElem_append_right (by wr_omega), List.getElem_drop, List.getElem_drop]
  congr 1
  wr_omega

theorem moveDown_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some moveDown) :
    Meets w p f ((moveDownSpec w).withCost fun x _ => 20 * x.2.2.2 + 10) := by
  sep_enter ⟨d, zs, k, m⟩
  sep_for fun i => ⟨[d + k, d, m, i], i ≤ m, 10 * (m - i) + 2,
    [Assn.list d ((zs.drop k).take i ++ zs.drop i)]⟩
  · sep_run
    exact moveDown_set h hhi _
  · sep_run

/-! ### Before and after the guest code -/

theorem free_eq_list (a n : ℕ) : Assn.free a n = Assn.list a (List.replicate n 0) := rfl

theorem noDebt_trie (L h : ℕ) : ∀ (d r : ℕ) (f : ℕ → ℕ), Assn.NoDebt (trie L h d r f)
  | 0, r, f => by
    unfold trie; split
    · exact Assn.noDebt_pure _
    · exact Assn.noDebt_list _ _
  | d + 1, r, f => by
    unfold trie; split
    · exact Assn.noDebt_pure _
    · exact Assn.noDebt_iSup fun _ => ((Assn.noDebt_pure _).mul (Assn.noDebt_list _ _)).mul
        (Assn.noDebt_prod _ fun _ _ => noDebt_trie L h d _ _)

instance Affine.trie {L h d r : ℕ} {f : ℕ → ℕ} : Affine (trie L h d r f) := ⟨noDebt_trie L h d r f⟩

instance Affine.wides {L h F N : ℕ} {vals : ℕ → ℕ} : Affine (wides L h F N vals) :=
  ⟨Assn.noDebt_prod _ fun _ _ => Assn.noDebt_list _ _⟩

instance Affine.widesEx {L h F N : ℕ} {vals : ℕ → ℕ} {S : Finset ℕ} :
    Affine (widesEx L h F N vals S) := ⟨Assn.noDebt_prod _ fun _ _ => Assn.noDebt_list _ _⟩

wram_def entryPre (L oR oK oF oH build putL : ℕ) (len) {
  n := len / L
  hp := build(n, len + oR, len + oK, len + oH)
  x := putL(n, len + oF)
  return hp
}

/-- `entryPre` builds the trie of the input at `len + oR`, with the key buffer at `len + oK`, and
puts the length of the input in slot `0` of the main frame at `len + oF`. The other slots hold
`0`. The trie nodes come from the free cells at `len + oH`. Here `len = L * x.length` is the
length of the encoded input. It returns the heap pointer. -/
def entryPreSpec (w L h D N oR oK oF oH : ℕ) : Spec (List ℕ × ℕ) where
  pre := fun (x, m) args => ⌜args = [L * x.length] ∧ 1 ≤ L ∧ 1 ≤ N ∧ 1 ≤ oR ∧ 1 ≤ oH ∧
      x.length ≤ 2 ^ (h * D) ∧ x.length * (D * (L + 2 ^ h)) ≤ m ∧ 1 < 2 ^ w ∧ D < 2 ^ w ∧
      L + 2 ^ h < 2 ^ w ∧ L * x.length + oK + D < 2 ^ w ∧ L * x.length + oH + m < 2 ^ w ∧
      L * x.length + oR < 2 ^ w ∧ L * x.length + oF < 2 ^ w⌝ *
      Assn.list 0 (encode L h x) * Assn.free (L * x.length + oR) (L + 2 ^ h) *
      Assn.free (L * x.length + oK) D * Assn.free (L * x.length + oF) (N * L) *
      Assn.free (L * x.length + oH) m
  post := fun (x, m) _ hp₁ => ⨆ ks' : List ℕ,
    ⌜L * x.length + oH ≤ hp₁ ∧ hp₁ ≤ L * x.length + oH + x.length * (D * (L + 2 ^ h)) ∧
      ks'.length = D⌝ *
      Assn.list 0 (encode L h x) * trie L h D (L * x.length + oR) (buildF x x.length) *
      Assn.list (L * x.length + oK) ks' *
      wides L h (L * x.length + oF) N (Function.update (fun _ => 0) 0 x.length) *
      Assn.free hp₁ (L * x.length + oH + m - hp₁)

theorem entryPre_meets {w L h D N oR oK oF oH : ℕ} {p : Program} {f build putL putK trW : ℕ}
    (hpf : p.procs[f]? = some (entryPre L oR oK oF oH build putL))
    (hb : p.procs[build]? = some (wideBuild L D putK trW))
    (hput : Meets w p putK ((putLimbsSpec w D h).withCost fun _ _ => 22 * D + 10))
    (hputL : Meets w p putL ((putLimbsSpec w L h).withCost fun _ _ => 22 * L + 10))
    (htr : Meets w p trW ((trieWriteSpec w L h).withCost fun x _ => 50 * x.1.length + 17 * L + 40)) :
    Meets w p f ((entryPreSpec w L h D N oR oK oF oH).withCost fun x _ =>
      (72 * D + 17 * L + 80) * x.1.length + 22 * L + 60) := by
  have hB := wideBuild_meets hb hput htr
  sep_enter ⟨x, m⟩
  have hn : L * x.length / L = x.length := Nat.mul_div_cancel_left _ (by wr_omega)
  have hrt : L * x.length + oR ≠ 0 := by wr_omega
  sep_step
  sep_apply trie_fresh (L := L) (h := h) (d := D) hrt (f := fun _ => 0) (fun _ _ => rfl)
  sep_apply free_eq_list (L * x.length + oK) D
  sep_apply free_eq_wides L h (L * x.length + oF) N
  sep_apply wides_one (L := L) (h := h) (F := L * x.length + oF) (N := N) (i := 0) (by wr_omega)
    (fun _ => 0)
  sep_run
  obtain rfl : n = x.length := by rw [hn_1, hn]
  sep_apply wides_put_one (L := L) (h := h) (F := L * x.length + oF) (N := N) (i := 0) (by wr_omega)
    (fun _ => 0) x.length
  sep_entail

wram_def entryPost (L oR oK oS getL out : ℕ) (len, hp) {
  l := getL(len + oS)
  x := out(l, len + oR, len + oK, hp)
  return l * L
}

theorem list_at_eq {a b : ℕ} (hab : a = b) (xs : List ℕ) : Assn.list a xs = Assn.list b xs :=
  hab ▸ rfl

theorem free_split {a m n : ℕ} (h : n ≤ m) :
    Assn.free a m = Assn.list a (List.replicate n 0) * Assn.free (a + n) (m - n) := by
  rw [← free_eq_list, ← Assn.free_add', Nat.add_sub_cancel' h]

/-- `entryPost` reads the length `ℓ` of the output from slot `R` of the main frame at
`len + oF` (slot `R` is at `len + oS`), and writes the `L * ℓ` limbs of the output from the trie
at `len + oR` over the first of the `m` free cells at `hp`. It returns `ℓ * L`. -/
def entryPostSpec (w L h D N R oR oK oF oS : ℕ) :
    Spec (ℕ × (ℕ → ℕ) × (ℕ → ℕ) × ℕ × List ℕ) where
  pre := fun (l, vals, g, m, ks) args => ⨆ (len : ℕ) (hp : ℕ), ⌜args = [len, hp] ∧
      oS = oF + R * L ∧ R < N ∧ vals R = l ∧ L * l ≤ m ∧ ks.length = D ∧
      l ≤ 2 ^ (h * D) ∧ l < 2 ^ w ∧ l < 2 ^ (h * L) ∧ 1 < 2 ^ w ∧ D < 2 ^ w ∧ L < 2 ^ w ∧
      2 ^ h < 2 ^ w ∧ len + oK + D < 2 ^ w ∧ hp + m < 2 ^ w ∧ len + oR < 2 ^ w ∧
      len + oS < 2 ^ w⌝ *
      wides L h (len + oF) N vals * trie L h D (len + oR) g * Assn.list (len + oK) ks *
      Assn.free hp m
  post := fun (l, _, g, _, _) args r => ⨆ (len : ℕ) (hp : ℕ), ⌜args = [len, hp] ∧ r = l * L⌝ *
      Assn.list hp (encode L h ((List.range l).map g))

theorem entryPost_meets {w L h D N R oR oK oF oS : ℕ} {p : Program} {f getL out putK trR : ℕ}
    (hpf : p.procs[f]? = some (entryPost L oR oK oS getL out))
    (ho : p.procs[out]? = some (wideOut L D putK trR))
    (hput : Meets w p putK ((putLimbsSpec w D h).withCost fun _ _ => 22 * D + 10))
    (hget : Meets w p getL ((getLimbsSpec w L h).withCost fun _ _ => 20 * L + 11))
    (htr : Meets w p trR ((trieReadSpec w L h).withCost fun x _ => 40 * x.1.length + 17 * L + 40)) :
    Meets w p f ((entryPostSpec w L h D N R oR oK oF oS).withCost fun x _ =>
      (62 * D + 17 * L + 80) * x.1 + 20 * L + 60) := by
  have hO := wideOut_meets ho hput htr
  sep_enter ⟨l, vals, g, m, ks⟩ with _ hRN hvl hlm
  sep_apply wides_one (L := L) (h := h) (F := len + oF) (N := N) (i := R) hRN vals
  sep_apply list_at_eq (show len + oF + R * L = len + oS by wr_omega) (limbsOf L h (vals R))
  sep_apply free_split (a := hp) hlm
  rw [hvl]
  sep_run

/-! ### The module -/

/-- The procedures of the entry, for wide values of `L` limbs of `h` bits and keys of `D` limbs.
The trie root, the key buffer, the main frame, the first free cell and the output slot are at
the offsets `oR`, `oK`, `oF`, `oH`, `oS` from the end of the encoded input. They call `trieRead`
and `trieWrite` of `Trie.lean`. -/
def entryProcsMod (L h D oR oK oF oH oS : ℕ) : Module String := ⟨[
  ("getL", fun _ => getLimbs L (2 ^ h)),
  ("putL", fun _ => putLimbs L (2 ^ h)),
  ("putK", fun _ => putLimbs D (2 ^ h)),
  ("wideBuild", fun i => wideBuild L D (i "putK") (i "trieWrite")),
  ("wideOut", fun i => wideOut L D (i "putK") (i "trieRead")),
  ("moveDown", fun _ => moveDown),
  ("entryPre", fun i => entryPre L oR oK oF oH (i "wideBuild") (i "putL")),
  ("entryPost", fun i => entryPost L oR oK oS (i "getL") (i "wideOut"))]⟩

end WordRAM.Wide
