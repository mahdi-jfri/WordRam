module

public import WordRAM.Wide.Compile
public import WordRAM.Wide.EntryProcs
public import WordRAM.Std.Limbs
public import WordRAM.Std.LimbsBits
public import WordRAM.Std.LimbsShift
public import WordRAM.Std.LimbsMul
public import WordRAM.Std.LimbsDiv
public import WordRAM.Std.Array

/-!
# The operations of the guest, from the procedures on long numbers

The compiled code calls one procedure for each `BinOp`, with the specification `wideOpSpec`,
and one for the test, with `wideTestSpec`. This file writes them on top of the procedures of
`WordRAM/Std/`. A wide value is the list `limbsOf L h x`, which is the list `toLimbs h L x` of
`WordRAM/Std/LimbsBits.lean`. The module `opsMod` holds the wrappers by name.

`wideOpSpec` asks for the result only when it fits in `L` limbs, since the simulation follows a
guest run that exists. So no wrapper tests for an overflow. Each wrapper ends by writing zeros
over the two scratch slots (`fill`), as `wideOpSpec` asks.

| `BinOp` | wrapper | how it gets the result |
| --- | --- | --- |
| `add` | `opAdd` | `limbsAdd`, whose carry is `0` since the sum fits |
| `sub` | `opSub` | `limbsSub`, and on a borrow (`x < y`) the result `0` of the subtraction of `ℕ` |
| `lt` | `opLt` | the borrow of `limbsSub` on `x - y`, which is `1` exactly when `x < y`, written by `limbsOfWord` |
| `eq` | `opEq` | `limbsEq`, then `limbsOfWord` |
| `and`, `or`, `xor` | `opAnd`, `opOr`, `opXor` | `limbsAnd`, `limbsOr`, `limbsXor` |
| `mul` | `opMul` | `limbsMul` into the `2 L` scratch cells, then `limbsTrunc` to `L` limbs |
| `div`, `mod` | `opDiv`, `opMod` | `limbsDivMod`, with the other result in a scratch slot |
| `shiftLeft`, `shiftRight` | `opShl`, `opShr` | when `y < L h` (the borrow of `limbsSub` against `L h`, which `limbsOfWord` writes), `limbsShl` or `limbsShr` by the host word `y` (`getL`), and else `0` |
| the test | `opTest` | `limbsIsZero`, and `1` minus its answer |
-/

@[expose] public section

open WordRAM.Sep WordRAM.Std

namespace WordRAM.Wide

/-! ### Wide values as long numbers -/

theorem limbsOf_eq_toLimbs (L h v : ℕ) : limbsOf L h v = toLimbs h L v := rfl

theorem limbs_limbsOf (L h v : ℕ) : Limbs h (limbsOf L h v) := limbs_toLimbs _ _ _

theorem ofDigits_limbsOf {L h v : ℕ} (hv : v < 2 ^ (h * L)) :
    Nat.ofDigits (2 ^ h) (limbsOf L h v) = v := by
  rw [limbsOf_eq_toLimbs, ofDigits_toLimbs, Nat.mod_eq_of_lt hv]

/-- A list of `L` limbs is the wide value of its number. -/
theorem eq_limbsOf {L h v : ℕ} {zs : List ℕ} (hz : Limbs h zs) (hl : zs.length = L)
    (hv : Nat.ofDigits (2 ^ h) zs = v) : zs = limbsOf L h v := by
  rw [← toLimbs_ofDigits hz, hl, hv]; rfl

theorem toLimbs_eq_limbsOf {L h v : ℕ} : toLimbs h L v = limbsOf L h v :=
  rfl

theorem length_addLimbs (b : ℕ) (xs ys : List ℕ) : (addLimbs b xs ys).length = xs.length :=
  length_carryRun _ _

theorem length_subLimbs (b : ℕ) (xs ys : List ℕ) : (subLimbs b xs ys).length = xs.length :=
  length_carryRun _ _

theorem pow_limbs (h L : ℕ) : (2 ^ h) ^ (limbsOf L h 0).length = 2 ^ (h * L) := by
  rw [length_limbsOf, ← pow_mul]

/-- The side goals that the wrappers leave: lengths of `subLimbs`, `addLimbs` and `toLimbs`. -/
macro "wide_side" : tactic => `(tactic| (simp only [length_limbsOf, length_subLimbs,
  length_addLimbs, List.length_append, List.length_replicate, length_toLimbs] at * <;> wr_omega))

/-! ### Addition -/

theorem addLimbs_eq {L h x y c : ℕ} (hx : x < 2 ^ (h * L)) (hy : y < 2 ^ (h * L))
    (hxy : x + y < 2 ^ (h * L)) (hl : Limbs h (addLimbs h (limbsOf L h x) (limbsOf L h y)))
    (hv : Nat.ofDigits (2 ^ h) (addLimbs h (limbsOf L h x) (limbsOf L h y)) +
      c * (2 ^ h) ^ (limbsOf L h x).length =
      Nat.ofDigits (2 ^ h) (limbsOf L h x) + Nat.ofDigits (2 ^ h) (limbsOf L h y)) :
    addLimbs h (limbsOf L h x) (limbsOf L h y) = limbsOf L h (BinOp.add.eval x y) := by
  rw [ofDigits_limbsOf hx, ofDigits_limbsOf hy, length_limbsOf, ← pow_mul] at hv
  have hc : c = 0 := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · exact h0
    · have : 2 ^ (h * L) ≤ c * 2 ^ (h * L) := Nat.le_mul_of_pos_left _ h0
      wr_omega
  subst hc
  exact eq_limbsOf hl (by rw [length_addLimbs, length_limbsOf]) (by simpa [BinOp.eval] using hv)

wram_def opAdd (add fl : ℕ) (pa, pb, pc, ps, k, b) {
  c := add(pa, pb, pc, k, b)
  x := fl(ps, k, 0)
  x := fl(ps + k, k, 0)
  return 0
}

theorem opAdd_meets {w L h : ℕ} {p : Program} {f add fl : ℕ}
    (hpf : p.procs[f]? = some (opAdd add fl)) (h1 : 1 ≤ h) (h2 : 2 * h ≤ w)
    (hadd : Meets w p add ((limbsAddSpec w).withCost fun x _ => 50 * x.2.1.length + 30))
    (hfl : Meets w p fl ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10)) :
    Meets w p f ((wideOpSpec L h .add).withCost fun _ _ => 78 * L + 80) := by
  sep_enter ⟨x, y, z, s₁, s₂⟩ with _ _ hxL hyL hop
  have hw : 1 < 2 ^ w := Nat.one_lt_two_pow (by wr_omega)
  have hx := limbs_limbsOf L h x
  have hy := limbs_limbsOf L h y
  sep_run
  · exact addLimbs_eq hxL hyL hop (by assumption) (by assumption)

/-! ### Subtraction and comparison -/

theorem subLimbs_eq {L h x y c : ℕ} (hx : x < 2 ^ (h * L)) (hy : y < 2 ^ (h * L))
    (hl : Limbs h (subLimbs h (limbsOf L h x) (limbsOf L h y)))
    (hv : Nat.ofDigits (2 ^ h) (subLimbs h (limbsOf L h x) (limbsOf L h y)) +
      Nat.ofDigits (2 ^ h) (limbsOf L h y) = Nat.ofDigits (2 ^ h) (limbsOf L h x) +
      c * (2 ^ h) ^ (limbsOf L h x).length) (hc : c ≤ 1) :
    (c = 0 → subLimbs h (limbsOf L h x) (limbsOf L h y) = limbsOf L h (x - y)) ∧
      (c = if x < y then 1 else 0) := by
  rw [ofDigits_limbsOf hx, ofDigits_limbsOf hy, length_limbsOf, ← pow_mul] at hv
  have hs := ofDigits_lt_pow hl
  rw [length_subLimbs, length_limbsOf] at hs
  refine ⟨fun h0 => ?_, ?_⟩
  · subst h0
    exact eq_limbsOf hl (by rw [length_subLimbs, length_limbsOf]) (by wr_omega)
  · rcases Nat.lt_or_ge c 1 with h0 | h0
    · have : c = 0 := by wr_omega
      subst this
      simp only [show ¬ x < y by wr_omega, ite_false]
    · have : c = 1 := by wr_omega
      subst this
      simp only [show x < y by wr_omega, ite_true]

wram_def opSub (sub fl : ℕ) (pa, pb, pc, ps, k, b) {
  c := sub(pa, pb, pc, k, b)
  if c {
    x := fl(pc, k, 0)
  }
  x := fl(ps, k, 0)
  x := fl(ps + k, k, 0)
  return 0
}

theorem opSub_meets {w L h : ℕ} {p : Program} {f sub fl : ℕ}
    (hpf : p.procs[f]? = some (opSub sub fl)) (h1 : 1 ≤ h) (h2 : 2 * h ≤ w)
    (hsub : Meets w p sub ((limbsSubSpec w).withCost fun x _ => 60 * x.2.1.length + 30))
    (hfl : Meets w p fl ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10)) :
    Meets w p f ((wideOpSpec L h .sub).withCost fun _ _ => 102 * L + 100) := by
  sep_enter ⟨x, y, z, s₁, s₂⟩ with hs₁ hs₂ hxL hyL hop
  have hw : 1 < 2 ^ w := Nat.one_lt_two_pow (by wr_omega)
  have hx := limbs_limbsOf L h x
  have hy := limbs_limbsOf L h y
  sep_run
  · wide_side
  · obtain ⟨-, hc'⟩ := subLimbs_eq hxL hyL (by assumption) (by assumption) (by assumption)
    rw [← hc] at hc'
    have hxy : x < y := by
      by_contra hn; rw [ite_eq_right hn] at hc'; exact hcond hc'
    rw [length_subLimbs, length_limbsOf, ← limbsOf_zero L h]
    simp [BinOp.eval, Nat.sub_eq_zero_of_le hxy.le]
  all_goals first
    | wide_side
    | exact (subLimbs_eq hxL hyL (by assumption) (by assumption) (by assumption)).1 (by wr_omega)

wram_def opLt (sub lw fl : ℕ) (pa, pb, pc, ps, k, b) {
  c := sub(pa, pb, ps, k, b)
  x := lw(pc, k, c, b)
  x := fl(ps, k, 0)
  x := fl(ps + k, k, 0)
  return 0
}

theorem opLt_meets {w L h : ℕ} {p : Program} {f sub lw fl : ℕ}
    (hpf : p.procs[f]? = some (opLt sub lw fl)) (h1 : 1 ≤ h) (h2 : 2 * h ≤ w)
    (hsub : Meets w p sub ((limbsSubSpec w).withCost fun x _ => 60 * x.2.1.length + 30))
    (hlw : Meets w p lw ((limbsOfWordSpec w).withCost fun x _ => 30 * x.2.2.length + 20))
    (hfl : Meets w p fl ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10)) :
    Meets w p f ((wideOpSpec L h .lt).withCost fun _ _ => 118 * L + 120) := by
  sep_enter ⟨x, y, z, s₁, s₂⟩ with hs₁ hs₂ hxL hyL hop
  have hw : 1 < 2 ^ w := Nat.one_lt_two_pow (by wr_omega)
  have hx := limbs_limbsOf L h x
  have hy := limbs_limbsOf L h y
  sep_run
  all_goals first
    | wide_side
    | (rw [length_limbsOf, hc, (subLimbs_eq (c := subBorrow h (limbsOf L h x) (limbsOf L h y))
        hxL hyL (by assumption) (by assumption) (by assumption)).2]; rfl)

wram_def opEq (eq lw fl : ℕ) (pa, pb, pc, ps, k, b) {
  v := eq(pa, pb, k)
  x := lw(pc, k, v, b)
  x := fl(ps, k, 0)
  x := fl(ps + k, k, 0)
  return 0
}

theorem opEq_meets {w L h : ℕ} {p : Program} {f eq lw fl : ℕ}
    (hpf : p.procs[f]? = some (opEq eq lw fl)) (h1 : 1 ≤ h) (h2 : 2 * h ≤ w)
    (heq : Meets w p eq ((limbsEqSpec w).withCost fun x _ => 30 * x.2.1.length + 20))
    (hlw : Meets w p lw ((limbsOfWordSpec w).withCost fun x _ => 30 * x.2.2.length + 20))
    (hfl : Meets w p fl ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10)) :
    Meets w p f ((wideOpSpec L h .eq).withCost fun _ _ => 88 * L + 110) := by
  sep_enter ⟨x, y, z, s₁, s₂⟩ with hs₁ hs₂ hxL hyL hop
  have hw : 1 < 2 ^ w := Nat.one_lt_two_pow (by wr_omega)
  have hx := limbs_limbsOf L h x
  have hy := limbs_limbsOf L h y
  sep_run
  all_goals first
    | wide_side
    | (rw [length_limbsOf, hv, ofDigits_limbsOf hxL, ofDigits_limbsOf hyL]; rfl)

wram_def opAnd (and fl : ℕ) (pa, pb, pc, ps, k, b) {
  x := and(pa, pb, pc, k)
  x := fl(ps, k, 0)
  x := fl(ps + k, k, 0)
  return 0
}

theorem opAnd_meets {w L h : ℕ} {p : Program} {f and fl : ℕ}
    (hpf : p.procs[f]? = some (opAnd and fl)) (hw : 1 < 2 ^ w)
    (hand : Meets w p and (limbsAndSpec.withCost fun x _ => 25 * x.2.1.length + 15))
    (hfl : Meets w p fl ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10)) :
    Meets w p f ((wideOpSpec L h .and).withCost fun _ _ => 53 * L + 70) := by
  sep_enter ⟨x, y, z, s₁, s₂⟩ with hs₁ hs₂ hxL hyL hop
  have hx := limbs_limbsOf L h x
  have hy := limbs_limbsOf L h y
  sep_run
  all_goals first
    | wide_side
    | (rw [length_limbsOf, ofDigits_limbsOf hxL, ofDigits_limbsOf hyL]; rfl)

wram_def opOr (or fl : ℕ) (pa, pb, pc, ps, k, b) {
  x := or(pa, pb, pc, k)
  x := fl(ps, k, 0)
  x := fl(ps + k, k, 0)
  return 0
}

theorem opOr_meets {w L h : ℕ} {p : Program} {f or fl : ℕ}
    (hpf : p.procs[f]? = some (opOr or fl)) (hw : 1 < 2 ^ w)
    (hor : Meets w p or (limbsOrSpec.withCost fun x _ => 25 * x.2.1.length + 15))
    (hfl : Meets w p fl ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10)) :
    Meets w p f ((wideOpSpec L h .or).withCost fun _ _ => 53 * L + 70) := by
  sep_enter ⟨x, y, z, s₁, s₂⟩ with hs₁ hs₂ hxL hyL hop
  have hx := limbs_limbsOf L h x
  have hy := limbs_limbsOf L h y
  sep_run
  all_goals first
    | wide_side
    | (rw [length_limbsOf, ofDigits_limbsOf hxL, ofDigits_limbsOf hyL]; rfl)

wram_def opXor (xor fl : ℕ) (pa, pb, pc, ps, k, b) {
  x := xor(pa, pb, pc, k)
  x := fl(ps, k, 0)
  x := fl(ps + k, k, 0)
  return 0
}

theorem opXor_meets {w L h : ℕ} {p : Program} {f xor fl : ℕ}
    (hpf : p.procs[f]? = some (opXor xor fl)) (hw : 1 < 2 ^ w)
    (hxor : Meets w p xor (limbsXorSpec.withCost fun x _ => 25 * x.2.1.length + 15))
    (hfl : Meets w p fl ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10)) :
    Meets w p f ((wideOpSpec L h .xor).withCost fun _ _ => 53 * L + 70) := by
  sep_enter ⟨x, y, z, s₁, s₂⟩ with hs₁ hs₂ hxL hyL hop
  have hx := limbs_limbsOf L h x
  have hy := limbs_limbsOf L h y
  sep_run
  all_goals first
    | wide_side
    | (rw [length_limbsOf, ofDigits_limbsOf hxL, ofDigits_limbsOf hyL]; rfl)

wram_def opTest (isz : ℕ) (pa, k, b) {
  r := isz(pa, k)
  return 1 - r
}

theorem opTest_meets {w L h : ℕ} {p : Program} {f isz : ℕ}
    (hpf : p.procs[f]? = some (opTest isz)) (hw : 1 < 2 ^ w)
    (hisz : Meets w p isz ((limbsIsZeroSpec w).withCost fun x _ => 30 * x.2.length + 20)) :
    Meets w p f ((wideTestSpec L h).withCost fun _ _ => 30 * L + 30) := by
  sep_enter x with hxL
  have hx := limbs_limbsOf L h x
  sep_step from (h, _)
  sep_run
  rw [hr, ofDigits_limbsOf hxL]
  split_ifs with h0 <;> simp [h0]

/-! ### Multiplication and division -/

theorem list_join {a L : ℕ} {s₁ s₂ : List ℕ} (h : s₁.length = L) :
    Assn.list a s₁ * Assn.list (a + L) s₂ = Assn.list a (s₁ ++ s₂) := by
  rw [Assn.list_append, h]

theorem list_rep_split {a L n : ℕ} (h : n = L + L) :
    Assn.list a (List.replicate n 0) =
      Assn.list a (List.replicate L 0) * Assn.list (a + L) (List.replicate L 0) := by
  rw [h, List.replicate_add, Assn.list_append, List.length_replicate]

theorem length_mulLimbsAll {b : ℕ} (hb : 1 ≤ b) {xs ys : List ℕ} (hx : Limbs b xs)
    (hy : Limbs b ys) : (mulLimbsAll b xs ys).length = xs.length + ys.length :=
  (mulAcc_spec hb hx hy ys.length le_rfl).1

wram_def opMul (fl mul tr : ℕ) (pa, pb, pc, ps, k, b) {
  n := k + k
  x := fl(ps, n, 0)
  x := mul(pa, pb, ps, k, k, b)
  x := tr(ps, n, pc, k)
  x := fl(ps, n, 0)
  return 0
}

theorem opMul_meets {w L h : ℕ} {p : Program} {f fl mul tr : ℕ}
    (hpf : p.procs[f]? = some (opMul fl mul tr)) (h1 : 1 ≤ h) (h2 : 2 * h ≤ w)
    (hL2 : L + L < 2 ^ w)
    (hfl : Meets w p fl ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10))
    (hmul : Meets w p mul ((limbsMulSpec w).withCost fun x _ =>
      limbsMulCost x.2.1.length x.2.2.length))
    (htr : Meets w p tr ((limbsTruncSpec w).withCost fun x _ => 30 * x.2.2.length + 20)) :
    Meets w p f ((wideOpSpec L h .mul).withCost fun _ _ => limbsMulCost L L + 86 * L + 100) := by
  sep_enter ⟨x, y, z, s₁, s₂⟩ with hs₁ hs₂ hxL hyL hop
  have hw : 1 < 2 ^ w := Nat.one_lt_two_pow (by wr_omega)
  have hx := limbs_limbsOf L h x
  have hy := limbs_limbsOf L h y
  have hml : (mulLimbsAll h (limbsOf L h x) (limbsOf L h y)).length = L + L := by
    rw [length_mulLimbsAll h1 hx hy, length_limbsOf, length_limbsOf]
  sep_step
  sep_apply list_join (a := ps) hs₁
  sep_step
  sep_step
  sep_step
  sep_step
  sep_apply list_rep_split (a := ps) (L := L) hml
  sep_run
  all_goals first
    | wide_side
    | (have hmv : Nat.ofDigits (2 ^ h) (mulLimbsAll h (limbsOf L h x) (limbsOf L h y)) =
          Nat.ofDigits (2 ^ h) (limbsOf L h x) * Nat.ofDigits (2 ^ h) (limbsOf L h y) := by
          assumption
       rw [length_limbsOf, hmv, ofDigits_limbsOf hxL, ofDigits_limbsOf hyL]; rfl)

wram_def opDiv (fl dm : ℕ) (pa, pb, pc, ps, k, b) {
  x := fl(pc, k, 0)
  x := fl(ps, k, 0)
  x := dm(pa, pb, pc, ps, ps + k, k, b)
  x := fl(ps, k, 0)
  x := fl(ps + k, k, 0)
  return 0
}

set_option maxRecDepth 8000 in
theorem opDiv_meets {w L h : ℕ} {T : ℕ → ℕ → ℕ} {p : Program} {f fl dm : ℕ}
    (hpf : p.procs[f]? = some (opDiv fl dm)) (h1 : 1 ≤ h) (h2 : 2 * h ≤ w)
    (hhL : h * L < 2 ^ w)
    (hfl : Meets w p fl ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10))
    (hdm : Meets w p dm ((limbsDivModSpec w).withCost fun x _ => T x.2.1.length x.1)) :
    Meets w p f ((wideOpSpec L h .div).withCost fun _ _ => T L h + 56 * L + 100) := by
  sep_enter ⟨x, y, z, s₁, s₂⟩ with hs₁ hs₂ hxL hyL hop
  have hw : 1 < 2 ^ w := Nat.one_lt_two_pow (by wr_omega)
  have hx := limbs_limbsOf L h x
  have hy := limbs_limbsOf L h y
  sep_run
  all_goals first
    | wide_side
    | (rw [length_limbsOf, ofDigits_limbsOf hxL, ofDigits_limbsOf hyL]; rfl)

wram_def opMod (fl dm : ℕ) (pa, pb, pc, ps, k, b) {
  x := fl(pc, k, 0)
  x := fl(ps, k, 0)
  x := dm(pa, pb, ps, pc, ps + k, k, b)
  x := fl(ps, k, 0)
  x := fl(ps + k, k, 0)
  return 0
}

set_option maxRecDepth 8000 in
theorem opMod_meets {w L h : ℕ} {T : ℕ → ℕ → ℕ} {p : Program} {f fl dm : ℕ}
    (hpf : p.procs[f]? = some (opMod fl dm)) (h1 : 1 ≤ h) (h2 : 2 * h ≤ w)
    (hhL : h * L < 2 ^ w)
    (hfl : Meets w p fl ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10))
    (hdm : Meets w p dm ((limbsDivModSpec w).withCost fun x _ => T x.2.1.length x.1)) :
    Meets w p f ((wideOpSpec L h .mod).withCost fun _ _ => T L h + 56 * L + 100) := by
  sep_enter ⟨x, y, z, s₁, s₂⟩ with hs₁ hs₂ hxL hyL hop
  have hw : 1 < 2 ^ w := Nat.one_lt_two_pow (by wr_omega)
  have hx := limbs_limbsOf L h x
  have hy := limbs_limbsOf L h y
  sep_run
  all_goals first
    | wide_side
    | (rw [length_limbsOf, ofDigits_limbsOf hxL, ofDigits_limbsOf hyL]; rfl)

/-! ### Shifts -/

/-- The borrow of `y - v` tells whether `y < v`. -/
theorem borrow_fact {h L y v c : ℕ} {ys : List ℕ} (hy : y < 2 ^ (h * L))
    (hys : Nat.ofDigits (2 ^ h) ys = v)
    (hl : Limbs h (subLimbs h (limbsOf L h y) ys))
    (heq : Nat.ofDigits (2 ^ h) (subLimbs h (limbsOf L h y) ys) + Nat.ofDigits (2 ^ h) ys =
      Nat.ofDigits (2 ^ h) (limbsOf L h y) + c * (2 ^ h) ^ (limbsOf L h y).length)
    (hc : c ≤ 1) : (c = 1 ∧ y < v) ∨ (c = 0 ∧ v ≤ y) := by
  rw [ofDigits_limbsOf hy, length_limbsOf, ← pow_mul, hys] at heq
  have hs := ofDigits_lt_pow hl
  rw [length_subLimbs, length_limbsOf] at hs
  rcases (by wr_omega : c = 0 ∨ c = 1) with rfl | rfl
  · simp only [zero_mul, add_zero] at heq; wr_omega
  · simp only [one_mul] at heq; wr_omega

wram_def opShl (lw sub getL shl fl : ℕ) (pa, pb, pc, ps, k, b) {
  m := k * b
  x := lw(ps, k, m, b)
  c := sub(pb, ps, ps + k, k, b)
  if c {
    n := getL(pb)
    x := shl(pa, pc, k, n, b)
  } else {
    x := fl(pc, k, 0)
  }
  x := fl(ps, k, 0)
  x := fl(ps + k, k, 0)
  return 0
}

theorem opShl_meets {w L h : ℕ} {p : Program} {f lw sub getL shl fl : ℕ}
    (hpf : p.procs[f]? = some (opShl lw sub getL shl fl)) (h1 : 1 ≤ h) (h2 : 2 * h ≤ w)
    (hhL : h * L < 2 ^ w) (hL1 : 1 ≤ L)
    (hlw : Meets w p lw ((limbsOfWordSpec w).withCost fun x _ => 30 * x.2.2.length + 20))
    (hsub : Meets w p sub ((limbsSubSpec w).withCost fun x _ => 60 * x.2.1.length + 30))
    (hget : Meets w p getL ((getLimbsSpec w L h).withCost fun _ _ => 20 * L + 11))
    (hshl : Meets w p shl ((limbsShlSpec w).withCost fun x _ => 65 * x.2.1.length + 40))
    (hfl : Meets w p fl ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10)) :
    Meets w p f ((wideOpSpec L h .shiftLeft).withCost fun _ _ => 203 * L + 200) := by
  sep_enter ⟨x, y, z, s₁, s₂⟩ with hs₁ hs₂ hxL hyL hop
  have hw : 1 < 2 ^ w := Nat.one_lt_two_pow (by wr_omega)
  have hx := limbs_limbsOf L h x
  have hy := limbs_limbsOf L h y
  have hhL' : h * L < 2 ^ (h * L) := Nat.lt_two_pow_self
  sep_step
  sep_step with _ _ hlv
  sep_step with _ hsl hsc hsv
  have hb := borrow_fact (v := L * h) hyL
    (by rw [hlv, hs₁, Nat.mod_eq_of_lt (by sep_omega)]) hsl hsv hsc
  rw [← hc] at hb
  have h2hw : 2 ^ h < 2 ^ w := Nat.pow_lt_pow_right (by norm_num) (by wr_omega)
  sep_run
  all_goals first
    | wide_side
    | exact h2hw
    | (rw [length_limbsOf, ofDigits_limbsOf hxL]; rfl)
    | (have hy' : L * h ≤ y := by wr_omega
       have hx0 : x = 0 := by
         by_contra hx0
         have e1 : 2 ^ y ≤ x <<< y := by
           rw [Nat.shiftLeft_eq]; exact Nat.le_mul_of_pos_left _ (by wr_omega)
         have e2 : 2 ^ (h * L) ≤ 2 ^ y :=
           Nat.pow_le_pow_right (by norm_num) (by sep_omega)
         simp only [BinOp.eval] at hop
         wr_omega
       subst hx0
       simp [BinOp.eval, limbsOf_zero])

wram_def opShr (lw sub getL shr fl : ℕ) (pa, pb, pc, ps, k, b) {
  m := k * b
  x := lw(ps, k, m, b)
  c := sub(pb, ps, ps + k, k, b)
  if c {
    n := getL(pb)
    x := shr(pa, pc, k, n, b)
  } else {
    x := fl(pc, k, 0)
  }
  x := fl(ps, k, 0)
  x := fl(ps + k, k, 0)
  return 0
}

theorem opShr_meets {w L h : ℕ} {p : Program} {f lw sub getL shr fl : ℕ}
    (hpf : p.procs[f]? = some (opShr lw sub getL shr fl)) (h1 : 1 ≤ h) (h2 : 2 * h ≤ w)
    (hhL : h * L < 2 ^ w) (hL1 : 1 ≤ L)
    (hlw : Meets w p lw ((limbsOfWordSpec w).withCost fun x _ => 30 * x.2.2.length + 20))
    (hsub : Meets w p sub ((limbsSubSpec w).withCost fun x _ => 60 * x.2.1.length + 30))
    (hget : Meets w p getL ((getLimbsSpec w L h).withCost fun _ _ => 20 * L + 11))
    (hshr : Meets w p shr ((limbsShrSpec w).withCost fun x _ => 65 * x.2.1.length + 40))
    (hfl : Meets w p fl ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10)) :
    Meets w p f ((wideOpSpec L h .shiftRight).withCost fun _ _ => 203 * L + 200) := by
  sep_enter ⟨x, y, z, s₁, s₂⟩ with hs₁ hs₂ hxL hyL hop
  have hw : 1 < 2 ^ w := Nat.one_lt_two_pow (by wr_omega)
  have hx := limbs_limbsOf L h x
  have hy := limbs_limbsOf L h y
  have hhL' : h * L < 2 ^ (h * L) := Nat.lt_two_pow_self
  sep_step
  sep_step with _ _ hlv
  sep_step with _ hsl hsc hsv
  have hb := borrow_fact (v := L * h) hyL
    (by rw [hlv, hs₁, Nat.mod_eq_of_lt (by sep_omega)]) hsl hsv hsc
  rw [← hc] at hb
  have h2hw : 2 ^ h < 2 ^ w := Nat.pow_lt_pow_right (by norm_num) (by wr_omega)
  sep_run
  all_goals first
    | wide_side
    | exact h2hw
    | (rw [length_limbsOf, ofDigits_limbsOf hxL]; rfl)
    | (have hy' : L * h ≤ y := by wr_omega
       have e2 : 2 ^ (h * L) ≤ 2 ^ y :=
         Nat.pow_le_pow_right (by norm_num) (by sep_omega)
       have hz : x >>> y = 0 := by
         rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt (by wr_omega)
       simp [BinOp.eval, hz, limbsOf_zero])

/-! ### The module -/

/-- The operations and the test. They call procedures of `WordRAM/Std/` and `getL`, the
procedure `getLimbs` of `EntryProcs.lean` for `L` limbs. -/
def opsMod : Module String := ⟨[
  ("opAdd", fun i => opAdd (i "limbsAdd") (i "fill")),
  ("opSub", fun i => opSub (i "limbsSub") (i "fill")),
  ("opMul", fun i => opMul (i "fill") (i "limbsMul") (i "limbsTrunc")),
  ("opDiv", fun i => opDiv (i "fill") (i "limbsDivMod")),
  ("opMod", fun i => opMod (i "fill") (i "limbsDivMod")),
  ("opLt", fun i => opLt (i "limbsSub") (i "limbsOfWord") (i "fill")),
  ("opEq", fun i => opEq (i "limbsEq") (i "limbsOfWord") (i "fill")),
  ("opAnd", fun i => opAnd (i "limbsAnd") (i "fill")),
  ("opOr", fun i => opOr (i "limbsOr") (i "fill")),
  ("opXor", fun i => opXor (i "limbsXor") (i "fill")),
  ("opShl", fun i => opShl (i "limbsOfWord") (i "limbsSub") (i "getL") (i "limbsShl") (i "fill")),
  ("opShr", fun i => opShr (i "limbsOfWord") (i "limbsSub") (i "getL") (i "limbsShr") (i "fill")),
  ("opTest", fun i => opTest (i "limbsIsZero"))]⟩

end WordRAM.Wide
