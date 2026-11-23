module

public import WordRAM.Sep.Tri

/-!
# Values of expressions from owned cells

A rule for a statement needs the values of its expressions. `EvalsTo w ρ H e v` says: in every
state with registers `ρ` whose memory holds cells that satisfy `H * ⊤`, the expression `e` has
value `v`. So `v` depends only on the registers and on cells that `H` owns. There is one lemma
for each constructor of `Expr`, and `EvalsArgs` does the same for the argument list of a call.
-/

@[expose] public section

open WordRAM.Sep

namespace WordRAM

/-- In every state with registers `ρ` whose memory holds cells that satisfy `H * ⊤`, the
expression `e` has value `v`. -/
def EvalsTo (w : ℕ) (ρ : Regs) (H : Assn) (e : Expr) (v : ℕ) : Prop :=
  ∀ (st : State) (h : Heap) (c : ℤ), st.regs = ρ → (H * ⊤) h c → h.In st.mem →
    e.eval w st = some v

namespace EvalsTo

variable {w : ℕ} {ρ : Regs} {H : Assn}

/-- A smaller assertion also determines the value. -/
theorem of_le {H' : Assn} {e : Expr} {v : ℕ} (he : EvalsTo w ρ H e v) (hle : H' ≤ H * ⊤) :
    EvalsTo w ρ H' e v := by
  intro st h c hρ hH hin
  refine he st h c hρ ?_ hin
  have : H' * ⊤ ≤ H * ⊤ * ⊤ := Assn.mul_le_mul_of_le hle le_rfl
  rw [mul_assoc, Assn.top_mul_top] at this
  exact this _ _ hH

theorem mul_right {e : Expr} {v : ℕ} (he : EvalsTo w ρ H e v) (R : Assn) :
    EvalsTo w ρ (H * R) e v :=
  he.of_le (Assn.mul_le_mul_of_le le_rfl le_top)

theorem mul_left {e : Expr} {v : ℕ} (he : EvalsTo w ρ H e v) (R : Assn) :
    EvalsTo w ρ (R * H) e v := by
  rw [mul_comm]; exact he.mul_right R

/-- A pure fact in front of the owned cells may be assumed. -/
theorem pure_credits {φ : Prop} {z : ℤ} {e : Expr} {v : ℕ} (he : φ → EvalsTo w ρ H e v) :
    EvalsTo w ρ (⌜φ⌝ * $ z * H) e v := by
  intro st h c hρ hx hin
  obtain ⟨h₁, h₂, c₁, c₂, hd, rfl, rfl, hx₁, -⟩ := hx
  have hφ := (Assn.pure_credits_apply.mp hx₁).1
  exact (he hφ).of_le (Assn.pure_credits_le_mul_top φ z H) st _ (c₁ + c₂) hρ
    ⟨h₁, h₂, c₁, c₂, hd, rfl, rfl, hx₁, trivial⟩ hin

/-- A constant has its value when it is a word. -/
theorem const {k : ℕ} (hk : k < 2 ^ w) : EvalsTo w ρ H (.const k) k :=
  fun _ _ _ _ _ _ => by simp [Expr.eval, hk]

/-- A register has the value that `ρ` gives it. -/
theorem reg (r : ℕ) : EvalsTo w ρ H (.reg r) (ρ r) :=
  fun _ _ _ hρ _ _ => by simp [Expr.eval, hρ]

/-- A load reads an owned cell: `H` owns the cell `x`, which holds `v`. -/
theorem load {a : Expr} {x v : ℕ} (ha : EvalsTo w ρ H a x) (hx : H ≤ (x ↦ v) * ⊤) :
    EvalsTo w ρ H (.load a) v := by
  intro st h c hρ hH hin
  have hax := ha st h c hρ hH hin
  obtain ⟨h₁, h₂, c₁, c₂, hd, rfl, rfl, hH₁, -⟩ := hH
  have hin₁ := ((Heap.in_union hd).mp hin).1
  obtain ⟨g₁, g₂, d₁, d₂, hdg, rfl, -, ⟨rfl, -⟩, -⟩ := hx _ _ hH₁
  have hcell := Heap.in_single.mp ((Heap.in_union hdg).mp hin₁).1
  simp [Expr.eval, hax, hcell]

/-- A load of a cell that the first factor owns. -/
theorem load_pointsTo {a : Expr} {x v : ℕ} {F : Assn} (ha : EvalsTo w ρ ((x ↦ v) * F) a x) :
    EvalsTo w ρ ((x ↦ v) * F) (.load a) v :=
  ha.load (Assn.mul_le_mul_of_le le_rfl le_top)

/-- A binary operation whose result is a word. -/
theorem bin {op : BinOp} {a b : Expr} {x y : ℕ} (ha : EvalsTo w ρ H a x)
    (hb : EvalsTo w ρ H b y) (hfit : op.eval x y < 2 ^ w) :
    EvalsTo w ρ H (.bin op a b) (op.eval x y) := by
  intro st h c hρ hH hin
  simp [Expr.eval, ha st h c hρ hH hin, hb st h c hρ hH hin, hfit]

theorem add {a b : Expr} {x y : ℕ} (ha : EvalsTo w ρ H a x) (hb : EvalsTo w ρ H b y)
    (hfit : x + y < 2 ^ w) : EvalsTo w ρ H (.bin .add a b) (x + y) :=
  bin (op := .add) ha hb hfit

theorem sub {a b : Expr} {x y : ℕ} (ha : EvalsTo w ρ H a x) (hb : EvalsTo w ρ H b y)
    (hfit : x - y < 2 ^ w) : EvalsTo w ρ H (.bin .sub a b) (x - y) :=
  bin (op := .sub) ha hb hfit

theorem mul {a b : Expr} {x y : ℕ} (ha : EvalsTo w ρ H a x) (hb : EvalsTo w ρ H b y)
    (hfit : x * y < 2 ^ w) : EvalsTo w ρ H (.bin .mul a b) (x * y) :=
  bin (op := .mul) ha hb hfit

/-- A comparison `a < b`, with value `1` or `0`. -/
theorem lt {a b : Expr} {x y : ℕ} (ha : EvalsTo w ρ H a x) (hb : EvalsTo w ρ H b y)
    (hw : 1 < 2 ^ w) : EvalsTo w ρ H (.bin .lt a b) (if x < y then 1 else 0) :=
  bin (op := .lt) ha hb (by simp only [BinOp.eval]; split_ifs <;> omega)

/-- A comparison `a = b`, with value `1` or `0`. -/
theorem eq {a b : Expr} {x y : ℕ} (ha : EvalsTo w ρ H a x) (hb : EvalsTo w ρ H b y)
    (hw : 1 < 2 ^ w) : EvalsTo w ρ H (.bin .eq a b) (if x = y then 1 else 0) :=
  bin (op := .eq) ha hb (by simp only [BinOp.eval]; split_ifs <;> omega)

/-- The value can be rewritten. -/
theorem congr_val {e : Expr} {v v' : ℕ} (he : EvalsTo w ρ H e v) (hv : v = v') :
    EvalsTo w ρ H e v' := hv ▸ he

/-- Use the value in a state that holds the owned cells. -/
theorem eval {e : Expr} {v : ℕ} (he : EvalsTo w ρ H e v) {st : State} {h : Heap} {c : ℤ}
    (hρ : st.regs = ρ) (hH : H h c) (hin : h.In st.mem) : e.eval w st = some v :=
  he st h c hρ (Assn.le_mul_top H h c hH) hin

end EvalsTo

/-- `EvalsTo` in the states that a triple runs in: the registers and the memory hold words,
and the owned addresses are words. So the value may rest on word facts of the registers and of
`H` (`EvalsToW.of_words`). The tests of loops are evaluated in this form. -/
def EvalsToW (w : ℕ) (ρ : Regs) (H : Assn) (e : Expr) (v : ℕ) : Prop :=
  ∀ (st : State) (h : Heap) (c : ℤ), st.regs = ρ → WordsOk w st → (H * ⊤) h c →
    h.AddrOk w → h.In st.mem → e.eval w st = some v

/-- A value in every state is a value in the states of a triple. -/
theorem EvalsTo.words {w : ℕ} {ρ : Regs} {H : Assn} {e : Expr} {v : ℕ}
    (he : EvalsTo w ρ H e v) : EvalsToW w ρ H e v :=
  fun st h c hρ _ hH _ hin => he st h c hρ hH hin

namespace EvalsToW

variable {w : ℕ} {ρ : Regs} {H : Assn}

/-- **Evaluation with word facts.** To evaluate `e` under the registers `ρ` and the owned
cells `H`, the facts that the registers are words and all word facts of `H` may be assumed. -/
theorem of_words {e : Expr} {v : ℕ}
    (he : (∀ r, ρ r < 2 ^ w) → WordsOf w H → EvalsTo w ρ H e v) : EvalsToW w ρ H e v := by
  intro st h c hρ hw hH hok hin
  exact he (hρ ▸ hw.1) (fun φ hφ => (hφ.mul_right ⊤) h c hH hok st.mem hin hw.2)
    st h c hρ hH hin

theorem of_le {H' : Assn} {e : Expr} {v : ℕ} (he : EvalsToW w ρ H e v) (hle : H' ≤ H * ⊤) :
    EvalsToW w ρ H' e v := by
  intro st h c hρ hw hH hok hin
  refine he st h c hρ hw ?_ hok hin
  have : H' * ⊤ ≤ H * ⊤ * ⊤ := Assn.mul_le_mul_of_le hle le_rfl
  rw [mul_assoc, Assn.top_mul_top] at this
  exact this _ _ hH

/-- A binary operation whose result is a word. -/
theorem bin {op : BinOp} {a b : Expr} {x y : ℕ} (ha : EvalsToW w ρ H a x)
    (hb : EvalsToW w ρ H b y) (hfit : op.eval x y < 2 ^ w) :
    EvalsToW w ρ H (.bin op a b) (op.eval x y) := by
  intro st h c hρ hw hH hok hin
  simp [Expr.eval, ha st h c hρ hw hH hok hin, hb st h c hρ hw hH hok hin, hfit]

/-- A comparison `a < b`, with value `1` or `0`. -/
theorem lt {a b : Expr} {x y : ℕ} (ha : EvalsToW w ρ H a x) (hb : EvalsToW w ρ H b y)
    (hw : 1 < 2 ^ w) : EvalsToW w ρ H (.bin .lt a b) (if x < y then 1 else 0) :=
  bin (op := .lt) ha hb (by simp only [BinOp.eval]; split_ifs <;> omega)

/-- Use the value in a state of a triple that holds the owned cells. -/
theorem eval {e : Expr} {v : ℕ} (he : EvalsToW w ρ H e v) {st : State} {h : Heap} {c : ℤ}
    (hρ : st.regs = ρ) (hw : WordsOk w st) (hH : H h c) (hok : h.AddrOk w)
    (hin : h.In st.mem) : e.eval w st = some v :=
  he st h c hρ hw (Assn.le_mul_top H h c hH) hok hin

end EvalsToW

/-- In every state with registers `ρ` whose memory holds cells that satisfy `H * ⊤`, the
arguments `args` have the values `vs`. -/
def EvalsArgs (w : ℕ) (ρ : Regs) (H : Assn) (args : List Expr) (vs : List ℕ) : Prop :=
  ∀ (st : State) (h : Heap) (c : ℤ), st.regs = ρ → (H * ⊤) h c → h.In st.mem →
    evalArgs w st args = some vs

namespace EvalsArgs

variable {w : ℕ} {ρ : Regs} {H : Assn}

theorem nil : EvalsArgs w ρ H [] [] := fun _ _ _ _ _ _ => rfl

theorem cons {e : Expr} {es : List Expr} {v : ℕ} {vs : List ℕ} (he : EvalsTo w ρ H e v)
    (hes : EvalsArgs w ρ H es vs) : EvalsArgs w ρ H (e :: es) (v :: vs) := by
  intro st h c hρ hH hin
  simp [evalArgs, he st h c hρ hH hin, hes st h c hρ hH hin]

theorem of_le {H' : Assn} {args : List Expr} {vs : List ℕ} (ha : EvalsArgs w ρ H args vs)
    (hle : H' ≤ H * ⊤) : EvalsArgs w ρ H' args vs := by
  intro st h c hρ hH hin
  refine ha st h c hρ ?_ hin
  have : H' * ⊤ ≤ H * ⊤ * ⊤ := Assn.mul_le_mul_of_le hle le_rfl
  rw [mul_assoc, Assn.top_mul_top] at this
  exact this _ _ hH

theorem eval {args : List Expr} {vs : List ℕ} (ha : EvalsArgs w ρ H args vs) {st : State}
    {h : Heap} {c : ℤ} (hρ : st.regs = ρ) (hH : H h c) (hin : h.In st.mem) :
    evalArgs w st args = some vs :=
  ha st h c hρ (Assn.le_mul_top H h c hH) hin

end EvalsArgs

end WordRAM
