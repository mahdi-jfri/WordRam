module

public import WordRAM.Std.Array
public import WordRAM.Sep.Layouts
public import Mathlib.Data.Nat.Digits.Defs

/-!
# The wide memory: a trie of wide values

A wide value `v` is kept in `L` cells of `h` bits each, lowest limb first: the list
`limbsOf L h v`. The wide memory is a function `f : ℕ → ℕ` from wide addresses to wide values. It
is kept in a trie of depth `d` whose nodes have `2 ^ h` children: the key `q < 2 ^ (h * d)` is
written in base `2 ^ h` with `d` digits, the lowest digit picks the child of the root, and the
rest of the key is looked up in that child. A leaf holds one wide value. A pointer `0` stands for
a subtrie whose values are all `0`, so the trie is made only where values were written.

`trie L h d r f` says that the trie of depth `d` at `r` holds `f` on the keys below
`2 ^ (h * d)`. The children of a node are separate factors, so changing one child leaves the
others as they are by the frame rule.

The procedures take the key as a list of `d` digits at a pointer `kp`:
* `trieRead (r, d, kp, dst)` writes the value at the key into the `L` cells at `dst`;
* `trieWrite (r, d, kp, vp, hp)` writes the value at `vp` at the key, takes the cells of new
  nodes from the free cells at `hp`, and returns the new `hp`.
Both go down one level per call, so they are recursive with the depth as the measure.
-/

@[expose] public section

open WordRAM.Sep

namespace WordRAM.Wide

/-! ### Wide values -/

/-- The `L` limbs of `h` bits of `v`, lowest first. -/
def limbsOf (L h v : ℕ) : List ℕ := (List.range L).map fun i => v / 2 ^ (h * i) % 2 ^ h

@[simp, sep_len] theorem length_limbsOf (L h v : ℕ) : (limbsOf L h v).length = L := by
  simp [limbsOf]

theorem limbsOf_zero (L h : ℕ) : limbsOf L h 0 = List.replicate L 0 := by
  simp [limbsOf, List.map_const']

theorem getElem_limbsOf {L h v i : ℕ} (hi : i < (limbsOf L h v).length) :
    (limbsOf L h v)[i] = v / 2 ^ (h * i) % 2 ^ h := by
  simp [limbsOf]

theorem lt_of_mem_limbsOf {L h v x : ℕ} (hx : x ∈ limbsOf L h v) : x < 2 ^ h := by
  simp only [limbsOf, List.mem_map, List.mem_range] at hx
  obtain ⟨i, -, rfl⟩ := hx
  exact Nat.mod_lt _ (Nat.two_pow_pos h)

/-! ### The trie -/

/-- The trie of depth `d` at `r` holds `f` on the keys below `2 ^ (h * d)`. A pointer `0` holds
the function `0`. A leaf holds `f 0` in `L` cells. A node holds the pointers `cs` of its
`2 ^ h` children, and child `k` holds the values at the keys `k + 2 ^ h * q`. -/
def trie (L h : ℕ) : ℕ → ℕ → (ℕ → ℕ) → Assn
  | 0, r, f => if r = 0 then ⌜f 0 = 0⌝ else Assn.list r (limbsOf L h (f 0))
  | d + 1, r, f => if r = 0 then ⌜∀ q < 2 ^ (h * (d + 1)), f q = 0⌝ else
      ⨆ cs : List ℕ, ⌜cs.length = 2 ^ h⌝ * Assn.list r cs *
        ∏ k ∈ Finset.range (2 ^ h), trie L h d (cs.getD k 0) (fun q => f (k + 2 ^ h * q))

/-- The trie at `0` holds the function `0`. -/
theorem trie_null (L h d : ℕ) (f : ℕ → ℕ) :
    trie L h d 0 f = ⌜∀ q < 2 ^ (h * d), f q = 0⌝ := by
  cases d with
  | zero =>
    simp only [trie, ite_true, mul_zero, pow_zero]
    congr 1
    exact propext ⟨fun h0 q hq => by rw [show q = 0 by wr_omega]; exact h0, fun h0 => h0 0 one_pos⟩
  | succ d => simp [trie]

theorem trie_leaf {L h r : ℕ} (hr : r ≠ 0) (f : ℕ → ℕ) :
    trie L h 0 r f = Assn.list r (limbsOf L h (f 0)) := by
  simp [trie, hr]

theorem trie_node {L h d r : ℕ} (hr : r ≠ 0) (f : ℕ → ℕ) :
    trie L h (d + 1) r f = ⨆ cs : List ℕ, ⌜cs.length = 2 ^ h⌝ * Assn.list r cs *
      ∏ k ∈ Finset.range (2 ^ h), trie L h d (cs.getD k 0) (fun q => f (k + 2 ^ h * q)) := by
  simp [trie, hr]

/-- The trie depends only on the values at the keys below `2 ^ (h * d)`. -/
theorem trie_congr {L h d r : ℕ} {f g : ℕ → ℕ} (hfg : ∀ q < 2 ^ (h * d), f q = g q) :
    trie L h d r f = trie L h d r g := by
  induction d generalizing r f g with
  | zero =>
    have := hfg 0 (by simp)
    simp only [trie, this]
  | succ d ih =>
    simp only [trie]
    split_ifs
    · congr 1
      exact propext (forall_congr' fun q => imp_congr_right fun hq => by rw [hfg q hq])
    · congr 1; funext cs; congr 1
      refine Finset.prod_congr rfl fun k hk => ih fun q hq => hfg _ ?_
      have hk := Finset.mem_range.mp hk
      calc k + 2 ^ h * q < 2 ^ h + 2 ^ h * q := by wr_omega
        _ = 2 ^ h * (q + 1) := by ring
        _ ≤ 2 ^ h * 2 ^ (h * d) := Nat.mul_le_mul_left _ hq
        _ = 2 ^ (h * (d + 1)) := by rw [← pow_add]; ring_nf

/-! ### Keys -/

/-- The key with digits `ks` in base `2 ^ h`, lowest digit first. -/
def keyOf (h : ℕ) (ks : List ℕ) : ℕ := Nat.ofDigits (2 ^ h) ks

theorem keyOf_cons (h k : ℕ) (ks : List ℕ) : keyOf h (k :: ks) = k + 2 ^ h * keyOf h ks := by
  simp [keyOf, Nat.ofDigits_cons]

/-- A key with `d` digits below `2 ^ h` is below `2 ^ (h * d)`. -/
theorem keyOf_lt {h : ℕ} {ks : List ℕ} (hks : ∀ k ∈ ks, k < 2 ^ h) :
    keyOf h ks < 2 ^ (h * ks.length) := by
  induction ks with
  | nil => simp [keyOf]
  | cons k ks ih =>
    rw [keyOf_cons]
    have hk := hks k (by simp)
    have := ih fun x hx => hks x (by simp [hx])
    calc k + 2 ^ h * keyOf h ks < 2 ^ h * (keyOf h ks + 1) := by rw [Nat.mul_add_one]; wr_omega
      _ ≤ 2 ^ h * 2 ^ (h * ks.length) := Nat.mul_le_mul_left _ this
      _ = 2 ^ (h * (k :: ks).length) := by rw [← pow_add, List.length_cons]; ring_nf

/-! ### Opening and closing a node -/

theorem trie_null_le (L h d : ℕ) (f : ℕ → ℕ) :
    trie L h d 0 f ≤ ⌜∀ q < 2 ^ (h * d), f q = 0⌝ * trie L h d 0 f := by
  rw [trie_null]
  intro hp c hx
  exact Assn.pure_mul_apply.mpr ⟨(Assn.pure_apply.mp hx).1, hx⟩

/-- A trie at `0` holds `0`; it owns nothing. -/
theorem trie_null_drop (L h d : ℕ) {r : ℕ} (f : ℕ → ℕ) (hr : r = 0) :
    trie L h d r f ≤ ⌜∀ q < 2 ^ (h * d), f q = 0⌝ * Assn.gc := by
  subst hr
  rw [trie_null]
  exact Assn.le_mul_gc _

/-- The first `m` free cells, and the rest. -/
theorem Assn.free_split (a : ℕ) {n m : ℕ} (hm : m ≤ n) :
    Assn.free a n = Assn.free a m * Assn.free (a + m) (n - m) := by
  rw [← Assn.free_add', Nat.add_sub_cancel' hm]

theorem getD_set_self {cs : List ℕ} {k : ℕ} (hk : k < cs.length) (x : ℕ) :
    (cs.set k x).getD k 0 = x := by
  simp [List.getD_eq_getElem?_getD, hk]

theorem getD_set_ne {cs : List ℕ} {k j : ℕ} (hjk : k ≠ j) (x : ℕ) :
    (cs.set k x).getD j 0 = cs.getD j 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne hjk]

/-- A node, with its child `k` taken out of the product. -/
theorem trie_open {L h d r k : ℕ} (hr : r ≠ 0) (hk : k < 2 ^ h) (f : ℕ → ℕ) :
    trie L h (d + 1) r f ≤ ⨆ cs : List ℕ, ⌜cs.length = 2 ^ h⌝ * Assn.list r cs *
      trie L h d (cs.getD k 0) (fun q => f (k + 2 ^ h * q)) *
      ∏ j ∈ (Finset.range (2 ^ h)).erase k, trie L h d (cs.getD j 0) (fun q => f (j + 2 ^ h * q)) := by
  rw [trie_node hr]
  refine Assn.iSup_le_iff'.2 fun cs => ?_
  refine le_trans ?_ (le_iSup _ cs)
  rw [Assn.prod_eq_mul_erase (Finset.mem_range.mpr hk)]
  exact le_of_eq (mul_assoc _ _ _).symm

/-- A node is closed from its pointers, a child `k` that holds the values of `F` below it, and
the other children, which hold the values of `f`; `F` and `f` agree away from child `k`. -/
theorem trie_close {L h d r k : ℕ} (hr : r ≠ 0) (hk : k < 2 ^ h) {cs cs' : List ℕ}
    (hcs : cs'.length = 2 ^ h) {c : ℕ} (hc : cs'.getD k 0 = c)
    (hcs' : ∀ j, j ≠ k → cs'.getD j 0 = cs.getD j 0) (f F : ℕ → ℕ)
    (hF : ∀ j < 2 ^ h, j ≠ k → ∀ q, F (j + 2 ^ h * q) = f (j + 2 ^ h * q)) :
    Assn.list r cs' * trie L h d c (fun q => F (k + 2 ^ h * q)) *
      ∏ j ∈ (Finset.range (2 ^ h)).erase k, trie L h d (cs.getD j 0) (fun q => f (j + 2 ^ h * q)) ≤
      trie L h (d + 1) r F := by
  rw [trie_node hr]
  refine le_trans ?_ (le_iSup _ cs')
  have hrest : ∏ j ∈ (Finset.range (2 ^ h)).erase k,
      trie L h d (cs.getD j 0) (fun q => f (j + 2 ^ h * q)) =
      ∏ j ∈ (Finset.range (2 ^ h)).erase k,
      trie L h d (cs'.getD j 0) (fun q => F (j + 2 ^ h * q)) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    have hjk := Finset.ne_of_mem_erase hj
    have hj := Finset.mem_range.mp (Finset.mem_of_mem_erase hj)
    rw [hcs' j hjk]
    congr 1; funext q; exact (hF j hj hjk q).symm
  rw [hrest, Assn.prod_eq_mul_erase (Finset.mem_range.mpr hk), hc, mul_assoc (Assn.pure _)]
  exact Assn.le_pure_mul hcs (le_of_eq (mul_assoc _ _ _))

/-- The values below child `k` after a write at the key `k + 2 ^ h * q₀`. -/
theorem update_child {h k q₀ : ℕ} (f : ℕ → ℕ) (v : ℕ) :
    (fun q => Function.update f (k + 2 ^ h * q₀) v (k + 2 ^ h * q)) =
      Function.update (fun q => f (k + 2 ^ h * q)) q₀ v := by
  funext q
  by_cases hq : q = q₀
  · subst hq; simp
  · rw [Function.update_of_ne hq, Function.update_of_ne]
    intro he
    exact hq (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos h) (by wr_omega))

/-- A write at a key below child `k` does not change the other children. -/
theorem update_other {h k j q₀ : ℕ} (hk : k < 2 ^ h) (hj : j < 2 ^ h) (hjk : j ≠ k) (f : ℕ → ℕ)
    (v q : ℕ) : Function.update f (k + 2 ^ h * q₀) v (j + 2 ^ h * q) = f (j + 2 ^ h * q) := by
  refine Function.update_of_ne (fun he => hjk ?_) _ _
  have h1 := congrArg (· % 2 ^ h) he
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hk] at h1
  exact h1

/-- A node closed after a write in child `k`. -/
theorem trie_close_update {L h d r k : ℕ} (hr : r ≠ 0) (hk : k < 2 ^ h) {cs cs' : List ℕ}
    (hcs : cs'.length = 2 ^ h) {c : ℕ} (hc : cs'.getD k 0 = c)
    (hcs' : ∀ j, j ≠ k → cs'.getD j 0 = cs.getD j 0) (f : ℕ → ℕ) (q₀ v : ℕ) :
    Assn.list r cs' * trie L h d c (Function.update (fun q => f (k + 2 ^ h * q)) q₀ v) *
      ∏ j ∈ (Finset.range (2 ^ h)).erase k, trie L h d (cs.getD j 0) (fun q => f (j + 2 ^ h * q)) ≤
      trie L h (d + 1) r (Function.update f (k + 2 ^ h * q₀) v) := by
  rw [← update_child]
  exact trie_close hr hk hcs hc hcs' f _ fun j hj hjk q => update_other hk hj hjk f v q

theorem getD_replicate_zero (n j : ℕ) : (List.replicate n 0).getD j 0 = 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split_ifs <;> rfl

/-- New cells of zeros hold a trie of the function `0`. A leaf needs `L` cells, and a node
`2 ^ h`; the new cells are `L + 2 ^ h`, and the cells not used are thrown away. -/
theorem trie_fresh {L h d a : ℕ} (ha : a ≠ 0) {f : ℕ → ℕ} (hf : ∀ q < 2 ^ (h * d), f q = 0) :
    Assn.free a (L + 2 ^ h) ≤ trie L h d a f * Assn.gc := by
  cases d with
  | zero =>
    rw [trie_leaf ha, hf 0 (by simp), limbsOf_zero, Assn.free_add]
    exact Assn.mul_le_mul_gc (Assn.noDebt_free _ _)
  | succ d =>
    rw [trie_node ha, show L + 2 ^ h = 2 ^ h + L by wr_omega, Assn.free_add]
    refine Assn.mul_le_mul_of_le ?_ (Assn.noDebt_free _ _)
    refine le_trans ?_ (le_iSup _ (List.replicate (2 ^ h) 0))
    have hone : ∏ j ∈ Finset.range (2 ^ h),
        trie L h d ((List.replicate (2 ^ h) 0).getD j 0) (fun q => f (j + 2 ^ h * q)) = 1 := by
      refine Finset.prod_eq_one fun j hj => ?_
      have hj := Finset.mem_range.mp hj
      have hz : ∀ q < 2 ^ (h * d), f (j + 2 ^ h * q) = 0 := fun q hq => hf _ (by
        calc j + 2 ^ h * q < 2 ^ h * (q + 1) := by rw [Nat.mul_add_one]; wr_omega
          _ ≤ 2 ^ h * 2 ^ (h * d) := Nat.mul_le_mul_left _ hq
          _ = 2 ^ (h * (d + 1)) := by rw [← pow_add]; ring_nf)
      simp only [getD_replicate_zero, trie_null]
      rw [eq_true hz, Assn.pure_true]
    rw [hone, mul_one]
    exact Assn.le_pure_mul (by simp) le_rfl

/-! ### Reading -/

wram_def trieRead (L cp fl self : ℕ) (r, d, kp, dst) {
  if r == 0 {
    x := fl(dst, L, 0)
    return 0
  }
  if d == 0 {
    x := cp(r, dst, L)
    return 0
  }
  c := mem[r + mem[kp]]
  x := self(c, d - 1, kp + 1, dst)
  return 0
}

/-- `trieRead` writes the value of `f` at the key with digits `ks` into the `L` cells at
`dst`. -/
def trieReadSpec (w L h : ℕ) : Spec (List ℕ × (ℕ → ℕ) × List ℕ) where
  pre := fun (ks, f, zs) args => ⨆ (r : ℕ) (kp : ℕ) (dst : ℕ),
    ⌜args = [r, ks.length, kp, dst] ∧ (∀ k ∈ ks, k < 2 ^ h) ∧ zs.length = L ∧ 1 < 2 ^ w ∧
      L < 2 ^ w ∧ kp + ks.length < 2 ^ w⌝ * trie L h ks.length r f * Assn.list kp ks * Assn.list dst zs
  post := fun (ks, f, _) args v => ⨆ (r : ℕ) (kp : ℕ) (dst : ℕ),
    ⌜args = [r, ks.length, kp, dst] ∧ v = 0⌝ *
      trie L h ks.length r f * Assn.list kp ks * Assn.list dst (limbsOf L h (f (keyOf h ks)))

theorem trieRead_meets {w L h : ℕ} {p : Program} {fn cp fl : ℕ}
    (hp : p.procs[fn]? = some (trieRead L cp fl fn))
    (hcp : Meets w p cp ((WordRAM.Std.copySpec w).withCost fun x _ => 17 * x.1.length + 10))
    (hfl : Meets w p fl ((WordRAM.Std.fillSpec w).withCost fun x _ => 14 * x.1.length + 10)) :
    Meets w p fn ((trieReadSpec w L h).withCost fun x _ => 40 * x.1.length + 17 * L + 40) := by
  refine meets_of_below (fun x _ => x.1.length) hp fun N hN => ?_
  sep_enter ⟨ks, g, zs⟩ with _ hdig hzs
  sep_step
  · subst hcond
    have hz := trie_null_le L h ks.length g
    sep_apply hz
    sep_run
    have h0 : ∀ q < 2 ^ (h * ks.length), g q = 0 := by assumption
    rw [h0 _ (keyOf_lt hdig), limbsOf_zero, hzs]
  · sep_step
    sep_step
    · obtain rfl : ks = [] := List.length_eq_zero_iff.mp hcond_1
      have hl := trie_leaf (L := L) (h := h) hcond g
      sep_apply hl
      sep_run
      simp only [List.length_nil]
      rw [hl]
      sep_entail
    · obtain ⟨k, ks, rfl⟩ : ∃ k ks', ks = k :: ks' := by
        cases ks with
        | nil => exact absurd rfl hcond_1
        | cons k ks => exact ⟨k, ks, rfl⟩
      have hk : k < 2 ^ h := hdig k (by simp)
      have ho := trie_open (L := L) (d := ks.length) hcond hk g
      sep_apply ho
      sep_apply Assn.list_cons kp k ks
      have hks : ∀ x ∈ ks, x < 2 ^ h := fun x hx => hdig x (by simp [hx])
      have hcs : cs.length = 2 ^ h := by assumption
      have hg : cs.getD k 0 = cs[k]'(by wr_omega) := List.getD_eq_getElem _ _ _
      sep_run
      rw [Assn.list_cons]
      have hc := trie_close (L := L) (d := ks.length) hcond hk hcs hg (fun _ _ => rfl) g g (fun _ _ _ _ => rfl)
      refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le hc le_rfl) le_rfl)
      sep_entail

/-! ### Writing -/

wram_def trieWrite (L S cp self : ℕ) (r, d, kp, vp, hp) {
  if d == 0 {
    x := cp(vp, r, L)
    return hp
  }
  a := r + mem[kp]
  c := mem[a]
  if c == 0 {
    c := hp
    mem[a] := hp
    hp := hp + S
  }
  hp := self(c, d - 1, kp + 1, vp, hp)
  return hp
}

/-- `trieWrite` writes the value `v` at `vp` at the key with digits `ks`, into the trie of
depth `ks.length` at `r ≠ 0`. A missing node is made from the `S = L + 2 ^ h` free cells at `hp`,
which then moves on. It returns the new `hp`; at most `S` cells per level are taken. -/
def trieWriteSpec (w L h : ℕ) : Spec (List ℕ × (ℕ → ℕ) × ℕ × ℕ) where
  pre := fun (ks, f, v, n) args => ⨆ (r : ℕ) (kp : ℕ) (vp : ℕ) (hp : ℕ),
    ⌜args = [r, ks.length, kp, vp, hp] ∧ r ≠ 0 ∧ hp ≠ 0 ∧ (∀ k ∈ ks, k < 2 ^ h) ∧
      ks.length * (L + 2 ^ h) ≤ n ∧ 1 < 2 ^ w ∧ L + 2 ^ h < 2 ^ w ∧ kp + ks.length < 2 ^ w ∧
      hp + n < 2 ^ w⌝ *
      trie L h ks.length r f * Assn.list kp ks * Assn.list vp (limbsOf L h v) * Assn.free hp n
  post := fun (ks, f, v, n) args hp' => ⨆ (r : ℕ) (kp : ℕ) (vp : ℕ) (hp : ℕ),
    ⌜args = [r, ks.length, kp, vp, hp] ∧ hp ≤ hp' ∧ hp' ≤ hp + ks.length * (L + 2 ^ h)⌝ *
      trie L h ks.length r (Function.update f (keyOf h ks) v) * Assn.list kp ks *
      Assn.list vp (limbsOf L h v) * Assn.free hp' (hp + n - hp')

theorem trieWrite_meets {w L h : ℕ} {p : Program} {fn cp : ℕ}
    (hp : p.procs[fn]? = some (trieWrite L (L + 2 ^ h) cp fn))
    (hcp : Meets w p cp ((WordRAM.Std.copySpec w).withCost fun x _ => 17 * x.1.length + 10)) :
    Meets w p fn ((trieWriteSpec w L h).withCost fun x _ => 50 * x.1.length + 17 * L + 40) := by
  refine meets_of_below (fun x _ => x.1.length) hp fun N hN => ?_
  sep_enter ⟨ks, g, v, n⟩ with _ hr hhp hdig hn
  sep_step
  · obtain rfl : ks = [] := List.length_eq_zero_iff.mp hcond
    have hl := trie_leaf (L := L) (h := h) hr g
    sep_apply hl
    sep_run
    simp only [List.length_nil, keyOf, Nat.ofDigits_nil]
    rw [trie_leaf hr, Function.update_self]
    sep_entail
  · obtain ⟨k, ks, rfl⟩ : ∃ k ks', ks = k :: ks' := by
      cases ks with
      | nil => exact absurd rfl hcond
      | cons k ks => exact ⟨k, ks, rfl⟩
    have hk : k < 2 ^ h := hdig k (by simp)
    have hks : ∀ x ∈ ks, x < 2 ^ h := fun x hx => hdig x (by simp [hx])
    have hn' : ks.length * (L + 2 ^ h) + (L + 2 ^ h) ≤ n := by
      rw [List.length_cons, Nat.add_one_mul] at hn; exact hn
    have ho := trie_open (L := L) (d := ks.length) hr hk g
    sep_apply ho
    sep_apply Assn.list_cons kp k ks
    have hcs : cs.length = 2 ^ h := by assumption
    have hg : cs.getD k 0 = cs[k]'(by wr_omega) := List.getD_eq_getElem _ _ _
    sep_step
    sep_step
    sep_step
    sep_step
    · have h0 : cs.getD k 0 = 0 := by rwa [hg]
      have hd := trie_null_drop (L := L) (h := h) (d := ks.length) (fun q => g (k + 2 ^ h * q)) h0
      sep_apply hd
      have hz : ∀ q < 2 ^ (h * ks.length), g (k + 2 ^ h * q) = 0 := by assumption
      have hs := Assn.free_split hp_1 (show L + 2 ^ h ≤ n by wr_omega)
      sep_apply hs
      have hf := trie_fresh (L := L) (d := ks.length) hhp hz
      sep_apply hf
      sep_run
      · simp only [keyOf_cons]
        rw [Assn.list_cons]
        have hc := trie_close_update (L := L) (d := ks.length) hr hk (cs := cs)
          (cs' := cs.set k hp_1) (by simp [hcs]) (getD_set_self (by wr_omega) hp_1)
          (fun j hj => getD_set_ne hj.symm hp_1) g (keyOf h ks) v
        refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le hc le_rfl) le_rfl)
        sep_entail
      · simp only [Nat.add_one_mul]; wr_omega
    · sep_run
      · simp only [keyOf_cons]
        rw [Assn.list_cons]
        have hc := trie_close_update (L := L) (d := ks.length) hr hk (cs := cs)
          (cs' := cs) hcs hg (fun _ _ => rfl) g (keyOf h ks) v
        refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le hc le_rfl) le_rfl)
        sep_entail
      · simp only [Nat.add_one_mul]; wr_omega

/-! ### The module -/

/-- The two procedures of the trie, for limbs of `h` bits and wide values of `L` limbs. They
call `copy` and `fill` of `WordRAM/Std/Array.lean`. -/
def trieMod (L h : ℕ) : Module String := ⟨[
  ("trieRead", fun idx => trieRead L (idx "copy") (idx "fill") (idx "trieRead")),
  ("trieWrite", fun idx => trieWrite L (L + 2 ^ h) (idx "copy") (idx "trieWrite"))]⟩

/-- Both procedures of `trieMod` meet their specifications in every program that places the
module and has `copy` and `fill` at the indices of their names. -/
theorem trieMod_meets {w L h : ℕ} {p : Program} {idx : String → ℕ} (hp : (trieMod L h).Placed p idx)
    (hcp : Meets w p (idx "copy")
      ((WordRAM.Std.copySpec w).withCost fun x _ => 17 * x.1.length + 10))
    (hfl : Meets w p (idx "fill")
      ((WordRAM.Std.fillSpec w).withCost fun x _ => 14 * x.1.length + 10)) :
    Meets w p (idx "trieRead")
      ((trieReadSpec w L h).withCost fun x _ => 40 * x.1.length + 17 * L + 40) ∧
    Meets w p (idx "trieWrite")
      ((trieWriteSpec w L h).withCost fun x _ => 50 * x.1.length + 17 * L + 40) :=
  ⟨trieRead_meets (hp.get (n := "trieRead")
      (b := fun idx => trieRead L (idx "copy") (idx "fill") (idx "trieRead")) (by simp [trieMod]))
      hcp hfl,
    trieWrite_meets (hp.get (n := "trieWrite")
      (b := fun idx => trieWrite L (L + 2 ^ h) (idx "copy") (idx "trieWrite")) (by simp [trieMod]))
      hcp⟩

end WordRAM.Wide
