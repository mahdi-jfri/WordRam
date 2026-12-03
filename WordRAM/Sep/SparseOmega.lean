module

public import Init.Omega

/-!
# Sparse coefficients for the proofs of `omega`

The proofs of Lean's `omega` keep the coefficients of a constraint as a list with one entry for
each atom. The kernel checks a step of the derivation by computing on these lists, so a step
costs time in proportion to the number of atoms, even though a constraint mentions only a few
of them. Here the coefficients are kept as a list of pairs `(i, c)`, one for each nonzero
coefficient `c` of the atom `i`, by increasing `i`. A step then costs time in proportion to the
number of atoms that its constraints mention.

The functions are written with `List.rec`, so that the kernel computes them without the
recursion helpers of structural recursion. They are only computed by the kernel. The proofs
of `omega` give the result of each step as a literal list, and the kernel checks the step by
computing it.

Each step of the derivation has a lemma here: a fact from a linear combination
(`ineq_sat`, `eq_sat`), a combination of two facts (`combo_sat`, `combine_sat`), the steps of
`tidy` (`neg_sat`, `div_sat`, `trivial_sat`, `impossible_sat`), and the contradiction
(`not_sat`). The lemmas `sparse_of_dense` and `dense_of_sparse` pass to and from the lists of
Lean's `omega`, for its `bmod` step.
-/

@[expose] public section

namespace WordRAM.SparseOmega

open Lean.Omega

/-- Coefficients as pairs `(i, c)`: `c` is the coefficient of the atom `i`. -/
abbrev SC := List (Nat × Int)

/-- The value of the coefficients `xs` at the atoms `v`. -/
noncomputable def sdot (v : Coeffs) (xs : SC) : Int :=
  List.rec (motive := fun _ => Int) 0 (fun p _ ih => p.2 * v.get p.1 + ih) xs

theorem sdot_nil (v : Coeffs) : sdot v [] = 0 := rfl

theorem sdot_cons (v : Coeffs) (p : Nat × Int) (xs : SC) :
    sdot v (p :: xs) = p.2 * v.get p.1 + sdot v xs := rfl

/-- Add `c` times the atom `i` to `xs`, keeping the indices in increasing order and dropping a
coefficient that becomes `0`. -/
noncomputable def sinsert (i : Nat) (c : Int) (xs : SC) : SC :=
  List.rec (motive := fun _ => SC) [(i, c)]
    (fun p ys ih =>
      if i < p.1 then (i, c) :: p :: ys
      else if i = p.1 then (if c + p.2 = 0 then ys else (i, c + p.2) :: ys)
      else p :: ih) xs

theorem sinsert_cons (i : Nat) (c : Int) (p : Nat × Int) (ys : SC) :
    sinsert i c (p :: ys) =
      if i < p.1 then (i, c) :: p :: ys
      else if i = p.1 then (if c + p.2 = 0 then ys else (i, c + p.2) :: ys)
      else p :: sinsert i c ys := rfl

theorem sdot_sinsert (v : Coeffs) (i : Nat) (c : Int) (xs : SC) :
    sdot v (sinsert i c xs) = c * v.get i + sdot v xs := by
  induction xs with
  | nil => simp [sinsert, sdot_cons, sdot_nil]
  | cons p ys ih =>
    obtain ⟨j, d⟩ := p
    rw [sinsert_cons]
    dsimp only
    split
    · rfl
    · split
      · rename_i h
        subst h
        split
        · rename_i h'
          have : c * v.get i + d * v.get i = 0 := by rw [← Int.add_mul, h', Int.zero_mul]
          simp only [sdot_cons]
          omega
        · simp only [sdot_cons, Int.add_mul]
          omega
      · simp only [sdot_cons, ih]
        omega

/-- The sum of two lists of coefficients. -/
noncomputable def sadd (xs ys : SC) : SC :=
  List.rec (motive := fun _ => SC) ys (fun p _ ih => sinsert p.1 p.2 ih) xs

theorem sdot_sadd (v : Coeffs) (xs ys : SC) : sdot v (sadd xs ys) = sdot v xs + sdot v ys := by
  induction xs with
  | nil => simp [sadd, sdot_nil]
  | cons p xs ih =>
    show sdot v (sinsert p.1 p.2 (sadd xs ys)) = _
    rw [sdot_sinsert, ih, sdot_cons]
    omega

/-- The coefficients `xs` times `a`. -/
noncomputable def smulAux (a : Int) (xs : SC) : SC :=
  List.rec (motive := fun _ => SC) [] (fun p _ ih => (p.1, a * p.2) :: ih) xs

/-- The coefficients `xs` times `a`, with no coefficient `0` when `a = 0`. -/
noncomputable def ssmul (a : Int) (xs : SC) : SC := if a = 0 then [] else smulAux a xs

theorem sdot_smulAux (v : Coeffs) (a : Int) (xs : SC) : sdot v (smulAux a xs) = a * sdot v xs := by
  induction xs with
  | nil => simp [smulAux, sdot_nil]
  | cons p xs ih =>
    show (a * p.2) * v.get p.1 + sdot v (smulAux a xs) = a * (p.2 * v.get p.1 + sdot v xs)
    rw [ih, Int.mul_add, Int.mul_assoc]

theorem sdot_ssmul (v : Coeffs) (a : Int) (xs : SC) : sdot v (ssmul a xs) = a * sdot v xs := by
  unfold ssmul
  split
  · rename_i h
    subst h
    simp [sdot_nil]
  · exact sdot_smulAux v a xs

/-- The combination `a * xs + b * ys`. -/
noncomputable def scombo (a : Int) (xs : SC) (b : Int) (ys : SC) : SC :=
  sadd (ssmul a xs) (ssmul b ys)

theorem sdot_scombo (v : Coeffs) (a : Int) (xs : SC) (b : Int) (ys : SC) :
    sdot v (scombo a xs b ys) = a * sdot v xs + b * sdot v ys := by
  rw [scombo, sdot_sadd, sdot_ssmul, sdot_ssmul]

/-- Whether `g` divides every coefficient. -/
noncomputable def sdvd (g : Int) (xs : SC) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun p _ ih => (p.2 % g == 0) && ih) xs

/-- The coefficients divided by `g`. -/
noncomputable def ssdiv (g : Int) (xs : SC) : SC :=
  List.rec (motive := fun _ => SC) [] (fun p _ ih => (p.1, p.2 / g) :: ih) xs

theorem sdot_ssdiv (v : Coeffs) (g : Int) (xs : SC) (h : sdvd g xs = true) :
    sdot v xs = g * sdot v (ssdiv g xs) := by
  induction xs with
  | nil => simp [ssdiv, sdot_nil]
  | cons p xs ih =>
    have h' : (p.2 % g == 0) = true ∧ sdvd g xs = true := by
      simpa [sdvd, Bool.and_eq_true] using h
    have hp : p.2 % g = 0 := by simpa using h'.1
    show p.2 * v.get p.1 + sdot v xs = g * ((p.2 / g) * v.get p.1 + sdot v (ssdiv g xs))
    rw [Int.mul_add, ← ih h'.2, ← Int.mul_assoc, Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hp)]

/-! ### A linear combination of atoms -/

/-- A constant plus coefficients of atoms. -/
structure SLin where
  /-- The constant. -/
  const : Int
  /-- The coefficients. -/
  coeffs : SC

/-- The value of a linear combination at the atoms `v`. -/
noncomputable def SLin.eval (l : SLin) (v : Coeffs) : Int := l.const + sdot v l.coeffs

/-- The sum of two linear combinations. -/
noncomputable def SLin.add (l₁ l₂ : SLin) : SLin := ⟨l₁.const + l₂.const, sadd l₁.coeffs l₂.coeffs⟩

/-- The difference of two linear combinations. -/
noncomputable def SLin.sub (l₁ l₂ : SLin) : SLin :=
  ⟨l₁.const - l₂.const, sadd l₁.coeffs (ssmul (-1) l₂.coeffs)⟩

/-- The negation of a linear combination. -/
noncomputable def SLin.neg (l : SLin) : SLin := ⟨-l.const, ssmul (-1) l.coeffs⟩

/-- A linear combination times `c` on the left. -/
noncomputable def SLin.smulLeft (c : Int) (l : SLin) : SLin := ⟨c * l.const, ssmul c l.coeffs⟩

/-- A linear combination times `c` on the right. -/
noncomputable def SLin.smulRight (l : SLin) (c : Int) : SLin := ⟨l.const * c, ssmul c l.coeffs⟩

theorem SLin.add_eval (l₁ l₂ : SLin) (v : Coeffs) :
    l₁.eval v + l₂.eval v = (l₁.add l₂).eval v := by
  simp only [SLin.eval, SLin.add, sdot_sadd]
  omega

theorem SLin.sub_eval (l₁ l₂ : SLin) (v : Coeffs) :
    l₁.eval v - l₂.eval v = (l₁.sub l₂).eval v := by
  simp only [SLin.eval, SLin.sub, sdot_sadd, sdot_ssmul]
  omega

theorem SLin.neg_eval (l : SLin) (v : Coeffs) : -(l.eval v) = l.neg.eval v := by
  simp only [SLin.eval, SLin.neg, sdot_ssmul]
  omega

theorem SLin.mul_const_left_eval (c : Int) (l : SLin) (v : Coeffs) :
    (SLin.mk c []).eval v * l.eval v = (l.smulLeft c).eval v := by
  simp only [SLin.eval, SLin.smulLeft, sdot_ssmul, sdot_nil, Int.add_zero, Int.mul_add]

theorem SLin.mul_const_right_eval (l : SLin) (c : Int) (v : Coeffs) :
    l.eval v * (SLin.mk c []).eval v = (l.smulRight c).eval v := by
  simp only [SLin.eval, SLin.smulRight, sdot_ssmul, sdot_nil, Int.add_zero, Int.add_mul]
  rw [Int.mul_comm (sdot v l.coeffs) c]

theorem SLin.coord_eval (n : Nat) (v : Coeffs) : (SLin.mk 0 [(n, 1)]).eval v = v.get n := by
  simp [SLin.eval, sdot_cons, sdot_nil]

/-- The atom `a` at index `n` of the atoms `v`, as a linear combination. The kernel checks `h` by
finding the entry `n` of `v` and comparing it with `a`, which is the same term. -/
theorem SLin.coord_eval_get (v : Coeffs) (n : Nat) (a : Int) (h : (v : List Int)[n]? = some a) :
    a = (SLin.mk 0 [(n, 1)]).eval v := by
  rw [SLin.coord_eval]
  simp [Coeffs.get, IntList.get, h]

/-! ### The steps of a derivation -/

/-- The constraint `s` holds at the value of the coefficients `x` at the atoms `v`. -/
noncomputable abbrev ssat (s : Constraint) (x : SC) (v : Coeffs) : Bool := s.sat (sdot v x)

theorem ineq_sat (c : Int) (x : SC) (v : Coeffs) (w : c + sdot v x ≥ 0) :
    ssat { lowerBound := some (-c), upperBound := none } x v := by
  have : -c ≤ sdot v x := by omega
  simpa [ssat, Constraint.sat, LowerBound.sat, UpperBound.sat] using this

theorem eq_sat (c : Int) (x : SC) (v : Coeffs) (w : c + sdot v x = 0) :
    ssat { lowerBound := some (-c), upperBound := some (-c) } x v := by
  have : -c ≤ sdot v x ∧ sdot v x ≤ -c := by omega
  simpa [ssat, Constraint.sat, LowerBound.sat, UpperBound.sat] using this

theorem combo_sat (s t : Constraint) (a : Int) (x : SC) (b : Int) (y : SC) (v : Coeffs)
    (wx : ssat s x v) (wy : ssat t y v) : ssat (Constraint.combo a s b t) (scombo a x b y) v := by
  simp only [ssat, sdot_scombo]
  exact Constraint.combo_sat a wx b wy

theorem combine_sat (s t : Constraint) (x : SC) (v : Coeffs) (ws : ssat s x v)
    (wt : ssat t x v) : ssat (s.combine t) x v :=
  (Constraint.combine_sat _ _ _).mpr ⟨ws, wt⟩

theorem neg_sat (s : Constraint) (x : SC) (v : Coeffs) (w : ssat s x v) :
    ssat s.neg (ssmul (-1) x) v := by
  simp only [ssat, sdot_ssmul, ← Int.neg_eq_neg_one_mul]
  exact Constraint.neg_sat w

theorem div_sat (s : Constraint) (x : SC) (v : Coeffs) (g : Nat) (hg : (g == 0) = false)
    (hd : sdvd g x = true) (w : ssat s x v) : ssat (s.div g) (ssdiv g x) v := by
  have hg' : g ≠ 0 := by simpa using hg
  have he := sdot_ssdiv v g x hd
  have hgi : (g : Int) ≠ 0 := by exact_mod_cast hg'
  have hq : sdot v (ssdiv g x) = sdot v x / g := by
    rw [he, Int.mul_ediv_cancel_left _ hgi]
  simp only [ssat] at w ⊢
  rw [hq]
  exact Constraint.div_sat s _ g hg' ⟨_, he⟩ w

theorem trivial_sat (x : SC) (v : Coeffs) : ssat Constraint.trivial x v := by
  simp [ssat, Constraint.trivial, Constraint.sat, LowerBound.sat, UpperBound.sat]

theorem impossible_sat (s : Constraint) (v : Coeffs) (h : s.sat 0 = false) (w : ssat s [] v) :
    ssat Constraint.impossible [] v := by
  simp only [ssat, sdot_nil] at w
  rw [h] at w
  exact absurd w (by decide)

theorem not_sat (s : Constraint) (x : SC) (v : Coeffs) (h : s.isImpossible = true)
    (w : ssat s x v) : False :=
  Constraint.not_sat_of_isImpossible h w

/-! ### The lists of Lean's `omega` -/

/-- The nonzero entries of `xs`, the first one with index `i`. -/
noncomputable def toSparseAux (xs : List Int) : Nat → SC :=
  List.rec (motive := fun _ => Nat → SC) (fun _ => [])
    (fun c _ ih i => if c = 0 then ih (i + 1) else (i, c) :: ih (i + 1)) xs

/-- The nonzero entries of a list of coefficients of Lean's `omega`. -/
noncomputable def toSparse (x : Coeffs) : SC := toSparseAux x 0

theorem dot_cons_drop (c : Int) (cs : List Int) :
    ∀ (v : Coeffs) (i : Nat),
      Coeffs.dot (c :: cs) (v.drop i) = c * v.get i + Coeffs.dot cs (v.drop (i + 1))
  | [], i => by simp [Coeffs.dot, IntList.dot]
  | y :: ys, 0 => by simp [Coeffs.dot, IntList.dot_cons_cons]
  | y :: ys, i + 1 => by
    rw [List.drop_succ_cons, List.drop_succ_cons, dot_cons_drop c cs ys i]
    simp [IntList.get]

theorem sdot_toSparseAux (v : Coeffs) (xs : List Int) :
    ∀ i, sdot v (toSparseAux xs i) = Coeffs.dot xs (v.drop i) := by
  induction xs with
  | nil => intro i; simp [toSparseAux, sdot_nil, Coeffs.dot, IntList.dot]
  | cons c cs ih =>
    intro i
    rw [dot_cons_drop]
    show sdot v (if c = 0 then toSparseAux cs (i + 1) else (i, c) :: toSparseAux cs (i + 1)) = _
    split
    · rename_i h
      subst h
      rw [ih]
      simp
    · rw [sdot_cons, ih]

theorem sdot_toSparse (v x : Coeffs) : sdot v (toSparse x) = Coeffs.dot x v := by
  rw [toSparse, sdot_toSparseAux, List.drop_zero]

theorem sparse_of_dense (s : Constraint) (x v : Coeffs) (w : s.sat' x v) :
    ssat s (toSparse x) v := by
  simpa [ssat, sdot_toSparse] using w

theorem dense_of_sparse (s : Constraint) (x v : Coeffs) (w : ssat s (toSparse x) v) :
    s.sat' x v := by
  simpa [ssat, sdot_toSparse] using w

end WordRAM.SparseOmega
