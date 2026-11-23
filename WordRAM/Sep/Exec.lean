module

public import WordRAM.Sep.Spec
public import WordRAM.Sep.Layout
public import WordRAM.Sep.ExecAttr

/-!
# The judgment of the symbolic executor

The tactics of `WordRAM/Sep/Tactic.lean` step through a procedure body. They work on one
judgment, `SE`: a triple whose pre fixes the registers to a list of values, holds a pool of
credits, and owns a list of atoms.

  `SE w p names l c Hs s Q := Tri w p (fun ρ => ⌜ρ = argRegs l⌝ * $ c * Hs.prod) s Q`

* `l` is a list literal; register `i` holds its `i`-th element (`argRegs`, the start registers of
  `Meets`). An assignment replaces one element (`argRegs_set`).
* `c` is one integer expression; each step subtracts a numeral (`pool_sub`).
* `Hs` is a list of atoms, such as `a ↦ v` or `Assn.list a xs`. A rule that changes one atom is
  stated for `Hs = pre ++ A :: post`, so the other atoms keep their places.
* `names` is not used by the meaning. It holds the names of the registers (`body.vars` of
  `wram_def`), so that the goal can show them.

This file gives the judgment and one lemma for each statement in each place it can stand: first
in a sequence (`SE.assign_seq`, …) or alone (`SE.assign`, …). The lemmas have the form the tactics
apply: the new register list, the new pool, and the new atoms are arguments, with equations that
the tactics close by `rfl`. It also gives the rules that put the atoms in normal form
(`SE.norm_mul`, …), the word facts (`SE.regs_words`, `SE.cell_words`, `SE.words`), the cells of
an atom (`CellAt`, with the lemmas of attribute `@[sep_cell]`), and the entry from `Meets`
(`SE.meets`). The loop rules are in `WordRAM/Sep/ExecLoop.lean`.

What a user takes from this file: an assertion of your own (such as a linked list) works with
the tactics once it has an `Affine` instance (it holds no debt, so `sep_entail` may throw it
away), an `AtomWords` instance (its word facts, which the side conditions use), and, if a load or
a store reads its cells directly, a `@[sep_cell]` lemma with conclusion `CellAt`.
-/

@[expose] public section

open WordRAM.Sep

namespace WordRAM

/-! ### Registers as a list -/

theorem argRegs_apply (l : List ℕ) (i : ℕ) : argRegs l i = l.getD i 0 := rfl

/-- Writing a register that the list holds replaces one element. -/
theorem argRegs_set {l : List ℕ} {r : ℕ} (hr : r < l.length) (v : ℕ) :
    Function.update (argRegs l) r v = argRegs (l.set r v) := by
  funext i
  simp only [argRegs, Function.update_apply, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : i = r
  · subst h; simp [hr]
  · simp [h, Ne.symm h]

/-- Zeros at the end of the list change nothing. -/
theorem argRegs_append_zeros (l : List ℕ) (k : ℕ) :
    argRegs (l ++ List.replicate k 0) = argRegs l := by
  funext i
  simp only [argRegs, List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_ge i l.length with h | h
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_append_right h, List.getElem?_eq_none h, List.getElem?_replicate]
    split_ifs <;> rfl

theorem argRegs_injective_of_length {l l' : List ℕ} (h : l = l') : argRegs l = argRegs l' :=
  h ▸ rfl

/-! ### Lists of atoms -/

namespace Assn

theorem prod_mid (pre post : List Assn) (A : Assn) :
    (pre ++ A :: post).prod = A * (pre ++ post).prod := by
  simp only [List.prod_append, List.prod_cons]; ac_rfl

theorem prod_mid_two (pre post : List Assn) (A B : Assn) :
    (pre ++ A :: B :: post).prod = (pre ++ (A * B) :: post).prod := by
  simp only [List.prod_append, List.prod_cons, mul_assoc]

theorem prod_mid_list (pre post L : List Assn) :
    (pre ++ L ++ post).prod = (pre ++ L.prod :: post).prod := by
  simp only [List.prod_append, List.prod_cons, mul_assoc]

/-- The pre of the judgment, at a heap and credits. -/
theorem pre_apply {ρ ρ₀ : Regs} {c : ℤ} {H : Assn} {h : Heap} {c₀ : ℤ} :
    (⌜ρ = ρ₀⌝ * $ c * H) h c₀ ↔ ρ = ρ₀ ∧ H h (c₀ - c) := pure_credits_apply

/-- Take `k` credits out of the pool, in front. -/
theorem pre_pay (ρ ρ₀ : Regs) (c k : ℤ) (H : Assn) :
    ⌜ρ = ρ₀⌝ * $ c * H = $ k * (⌜ρ = ρ₀⌝ * $ (c - k) * H) := by
  ext h c₀
  rw [credits_mul_apply, pre_apply, pre_apply]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨h₁, by convert h₂ using 1; ring⟩

/-- The credits of the pool may be moved into the owned part. -/
theorem pre_credits (ρ ρ₀ : Regs) (c z : ℤ) (H : Assn) :
    ⌜ρ = ρ₀⌝ * $ c * ($ z * H) = ⌜ρ = ρ₀⌝ * $ (c + z) * H := by
  rw [credits_add]; ac_rfl

end Assn

/-! ### The judgment -/

/-- The judgment of the symbolic executor: registers `l` (register `i` holds the `i`-th element,
and `0` past the end), a pool of `c` credits, and the atoms `Hs`. The list `names` only names the
registers in goals. -/
def SE (w : ℕ) (p : Program) (_names : List String) (l : List ℕ) (c : ℤ) (Hs : List Assn)
    (s : Stmt) (Q : Outcome → Regs → Assn) : Prop :=
  Tri w p (fun ρ => ⌜ρ = argRegs l⌝ * $ c * Hs.prod) s Q

/-- The credits of the pool after a step of cost `n`, when the pool is `c₀ - K` for numerals
`K` and `n`. -/
theorem pool_sub (c₀ K n K' : ℤ) (h : K + n = K') : c₀ - K - n = c₀ - K' := by
  rw [← h]; ring

/-- A state of a loop invariant: registers, a fact, credits and owned atoms. -/
structure SInv where
  /-- The registers. -/
  regs : List ℕ
  /-- A fact about the values. -/
  fact : Prop
  /-- The credits held. -/
  credits : ℤ
  /-- The owned atoms. -/
  own : List Assn

/-- The assertion of an invariant state. -/
def SInv.assn (I : SInv) : Regs → Assn :=
  fun ρ => ⌜ρ = argRegs I.regs ∧ I.fact⌝ * $ I.credits * I.own.prod

theorem SInv.assn_apply {I : SInv} {ρ : Regs} {h : Heap} {c : ℤ} :
    I.assn ρ h c ↔ (ρ = argRegs I.regs ∧ I.fact) ∧ I.own.prod h (c - I.credits) :=
  Assn.pure_credits_apply

/-- The invariant state with register `r` set to `i`. -/
def SInv.setReg (I : SInv) (r i : ℕ) : SInv := { I with regs := I.regs.set r i }

/-! ### Three rules of the triple proved from runs -/

namespace Tri

variable {w : ℕ} {p : Program}

/-- A statement that runs whenever `s'` runs, with the same end and at most `d` more steps,
satisfies the triple of `s'` with `d` more credits. -/
theorem of_runs_le {s s' : Stmt} {P : Regs → Assn} {Q : Outcome → Regs → Assn} (d : ℕ)
    (h : Tri w p P s' Q)
    (hrun : ∀ ω st o st' k, Runs w p ω s' st o st' k → ∃ k', Runs w p ω s st o st' k' ∧ k' ≤ k + d) :
    Tri w p (fun ρ => $ (d : ℤ) * P ρ) s Q := by
  intro st ω h₀ hf c hpre hd hin hok hw
  obtain ⟨o, st', k, h', c', hr, hq, hd', hin', hok', hk⟩ :=
    h st ω h₀ hf (c - d) (Assn.credits_mul_apply.mp hpre) hd hin hok hw
  obtain ⟨k', hr', hk'⟩ := hrun ω st o st' k hr
  exact ⟨o, st', k', h', c', hr', hq, hd', hin', hok', by omega⟩

/-- Reassociate a sequence: `(a;; b);; t` from `a;; (b;; t)`, for one more credit (an early
return of `(a;; b);; t` takes one more step). -/
theorem seq_assoc {a b t : Stmt} {P : Regs → Assn} {Q : Outcome → Regs → Assn}
    (h : Tri w p P (.seq a (.seq b t)) Q) :
    Tri w p (fun ρ => $ ((1 : ℕ) : ℤ) * P ρ) (.seq (.seq a b) t) Q := by
  refine of_runs_le 1 h fun ω st o st' k hr => ?_
  rcases runs_seq_iff.mp hr with ⟨v, c₁, hr₁, rfl, rfl⟩ | ⟨st₁, c₁, c₂, hr₁, hr₂, rfl⟩
  · exact ⟨c₁ + 1 + 1, runs_seq_iff.mpr (Or.inl ⟨v, c₁ + 1,
      runs_seq_iff.mpr (Or.inl ⟨v, c₁, hr₁, rfl, rfl⟩), rfl, rfl⟩), le_rfl⟩
  · rcases runs_seq_iff.mp hr₂ with ⟨v, c₃, hr₃, rfl, rfl⟩ | ⟨st₂, c₃, c₄, hr₃, hr₄, rfl⟩
    · exact ⟨c₁ + c₃ + 1 + 1, runs_seq_iff.mpr (Or.inl ⟨v, c₁ + c₃ + 1,
        runs_seq_iff.mpr (Or.inr ⟨st₁, c₁, c₃, hr₁, hr₃, rfl⟩), rfl, rfl⟩), by omega⟩
    · exact ⟨c₁ + c₃ + 1 + c₄ + 1, runs_seq_iff.mpr (Or.inr ⟨st₂, c₁ + c₃ + 1, c₄,
        runs_seq_iff.mpr (Or.inr ⟨st₁, c₁, c₃, hr₁, hr₃, rfl⟩), hr₄, rfl⟩), by omega⟩

/-- A conditional first in a sequence: the branch chosen by the test continues with the rest. -/
theorem seq_cond {e : Expr} {s₁ s₂ t : Stmt} {ρ : Regs} {c : ℤ} {H : Assn} {v : ℕ}
    {Q : Outcome → Regs → Assn} (he : EvalsTo w ρ H e v)
    (h₁ : v ≠ 0 → Tri w p (fun ρ' => ⌜ρ' = ρ⌝ * $ (c - (e.size + 1)) * H) (.seq s₁ t) Q)
    (h₂ : v = 0 → Tri w p (fun ρ' => ⌜ρ' = ρ⌝ * $ (c - (e.size + 1)) * H) (.seq s₂ t) Q) :
    Tri w p (fun ρ' => ⌜ρ' = ρ⌝ * $ c * H) (.seq (.cond e s₁ s₂) t) Q := by
  intro st ω h hf c₀ hpre hd hin hok hw
  obtain ⟨hρ, hH⟩ := Assn.pre_apply.mp hpre
  have hev := he.eval hρ hH hin.of_union_left
  have hpre' : (⌜st.regs = ρ⌝ * $ (c - (e.size + 1)) * H) h (c₀ - (e.size + 1)) :=
    Assn.pre_apply.mpr ⟨hρ, by convert hH using 1; ring⟩
  have hbr : Tri w p (fun ρ' => ⌜ρ' = ρ⌝ * $ (c - (e.size + 1)) * H)
      (.seq (if v = 0 then s₂ else s₁) t) Q := by
    by_cases hv : v = 0
    · simpa [hv] using h₂ hv
    · simpa [hv] using h₁ hv
  obtain ⟨o, st', k, h', c', hrun, hq, hd', hin', hok', hk⟩ := hbr st ω h hf _ hpre' hd hin hok hw
  refine ⟨o, st', k + e.size + 1, h', c', ?_, hq, hd', hin', hok', by push_cast; omega⟩
  rcases runs_seq_iff.mp hrun with ⟨u, k₁, hr₁, rfl, rfl⟩ | ⟨st₁, k₁, k₂, hr₁, hr₂, rfl⟩
  · exact runs_seq_iff.mpr (Or.inl ⟨u, e.size + k₁ + 1, runs_cond_iff.mpr ⟨v, k₁, hev, hr₁, rfl⟩,
      rfl, by omega⟩)
  · exact runs_seq_iff.mpr (Or.inr ⟨st₁, e.size + k₁ + 1, k₂,
      runs_cond_iff.mpr ⟨v, k₁, hev, hr₁, rfl⟩, hr₂, by omega⟩)

/-- **The call rule, with the arguments evaluated under the caller's atoms.** The caller owns
`H`, which gives the callee's pre and a frame `F`. -/
theorem call_of_le {α : Type*} {f r : ℕ} {args : List Expr} {S : Spec α} (hf : Meets w p f S)
    {x : α} {vs : List ℕ} {ρ : Regs} {c : ℤ} {H F : Assn} (hargs : EvalsArgs w ρ H args vs)
    (hle : H ≤ S.pre x vs * F) :
    Tri w p (fun ρ' => ⌜ρ' = ρ⌝ * $ c * H) (.call r f args)
      (fun o ρ' => ⨆ v, ⌜o = .normal ∧ ρ' = Function.update ρ r v⌝ *
        $ (c - (argsSize args + 1)) * (S.post x vs v * F)) := by
  intro st ω h hf' c₀ hpre hd hin hok hw
  obtain ⟨rfl, hH⟩ := Assn.pure_credits_apply.mp hpre
  have hvs := hargs.eval rfl hH hin.of_union_left
  obtain ⟨body, hproc, ht⟩ := hf
  obtain ⟨hp, hF, cp, cF, hdpF, rfl, hc, hP, hFF⟩ := hle _ _ hH
  have hd' := Heap.disjoint_union_left.mp hd
  rw [Heap.union_assoc] at hin
  have hok' := Heap.addrOk_union.mp hok
  obtain ⟨o₁, st₁, k₁, h₁, c₁, hrun₁, hq₁, hd₁, hin₁, hok₁, hk₁⟩ :=
    ht x vs (startState vs st.mem st.pos) ω hp (hF.union hf') cp
      (Assn.pure_mul_apply.mpr ⟨rfl, hP⟩) (Heap.disjoint_union_right.mpr ⟨hdpF, hd'.1⟩) hin
      hok'.1 (wordsOk_startState (evalArgs_lt hw.1 hw.2 hvs) hw.2)
  have hd₁' := Heap.disjoint_union_right.mp hd₁
  refine ⟨.normal, { st₁ with regs := Function.update st.regs r o₁.value },
    argsSize args + k₁ + 1, h₁.union hF, c₁ + cF + (c - (argsSize args + 1)),
    runs_call_iff.mpr ⟨vs, body, o₁, st₁, k₁, hvs, hproc, hrun₁, rfl, rfl, rfl⟩, ?_,
    Heap.disjoint_union_left.mpr ⟨hd₁'.2, hd'.2⟩, by rwa [Heap.union_assoc],
    Heap.addrOk_union.mpr ⟨hok₁, hok'.2⟩, by push_cast; omega⟩
  rw [Assn.iSup_mul, Assn.iSup_apply]
  refine ⟨o₁.value, Assn.pure_credits_mul_gc_apply ⟨rfl, rfl⟩ ?_⟩
  rw [mul_right_comm]
  exact Assn.mul_intro hd₁'.1 hq₁ hFF

end Tri

/-! ### Cells of an atom -/

/-- The atom `A` owns the cell `x`, which holds `v`; after a store of `v'` at `x` it is
`upd v'`. The tactics find cells through lemmas with the attribute `@[sep_cell]`. -/
def CellAt (A : Assn) (x v : ℕ) (upd : ℕ → Assn) : Prop :=
  ∃ R, A = (x ↦ v) * R ∧ ∀ v', upd v' = (x ↦ v') * R

namespace CellAt

theorem le {A : Assn} {x v : ℕ} {upd : ℕ → Assn} (h : CellAt A x v upd) : A ≤ (x ↦ v) * ⊤ := by
  obtain ⟨R, rfl, -⟩ := h; exact Assn.mul_le_mul_of_le le_rfl le_top

theorem wordFact {w : ℕ} {A : Assn} {x v : ℕ} {upd : ℕ → Assn} (h : CellAt A x v upd) :
    WordFact w A (x < 2 ^ w ∧ v < 2 ^ w) := by
  obtain ⟨R, rfl, -⟩ := h; exact (WordFact.pointsTo x v).mul_right R

end CellAt

/-- A cell is its own cell. -/
@[sep_cell] theorem cellAt_pointsTo {y x v : ℕ} (hx : y = x) : CellAt (y ↦ v) x v (fun v' => y ↦ v') :=
  ⟨1, by subst hx; rw [mul_one], fun v' => by subst hx; rw [mul_one]⟩

/-- The element at index `j` of a list is the cell at `b + j`. -/
@[sep_cell] theorem cellAt_list {b j x : ℕ} {xs : List ℕ} (hx : b + j = x) (hj : j < xs.length) :
    CellAt (Assn.list b xs) x xs[j] (fun v' => Assn.list b (xs.set j v')) := by
  subst hx
  exact ⟨_, Assn.list_eq_mid hj, fun v' => Assn.list_set_eq_mid hj v'⟩

/-- A free cell at index `j`. -/
@[sep_cell] theorem cellAt_free {b j x r : ℕ} (hx : b + j = x) (hj : j < r) :
    CellAt (Assn.free b r) x 0 (fun v' => Assn.list b ((List.replicate r 0).set j v')) := by
  have := cellAt_list (xs := List.replicate r 0) hx (by simpa using hj)
  simpa [Assn.free] using this

/-! ### Word facts and garbage of atoms -/

/-- `φ` holds whenever the atom `A` is owned inside a triple. A user's own assertion gets word
facts by an instance. -/
class AtomWords (w : ℕ) (A : Assn) (φ : outParam Prop) : Prop where
  words : WordFact w A φ

instance AtomWords.pointsTo {w a v : ℕ} : AtomWords w (a ↦ v) (a < 2 ^ w ∧ v < 2 ^ w) :=
  ⟨WordFact.pointsTo a v⟩

instance AtomWords.list {w a : ℕ} {l : List ℕ} :
    AtomWords w (Assn.list a l) ((l ≠ [] → a + l.length ≤ 2 ^ w) ∧ ∀ x ∈ l, x < 2 ^ w) :=
  ⟨WordFact.list a l⟩

/-- The atom `A` holds no debt, so it may be thrown away. A user's own assertion gets this by
an instance. -/
class Affine (A : Assn) : Prop where
  noDebt : A.NoDebt

instance Affine.pointsTo {a v : ℕ} : Affine (a ↦ v) := ⟨Assn.noDebt_pointsTo a v⟩
instance Affine.list {a : ℕ} {l : List ℕ} : Affine (Assn.list a l) := ⟨Assn.noDebt_list a l⟩
instance Affine.free {a r : ℕ} : Affine (Assn.free a r) := ⟨Assn.noDebt_free a r⟩
instance Affine.tank {a r : ℕ} : Affine (Assn.tank a r) := ⟨Assn.noDebt_tank a r⟩
instance Affine.gc : Affine Assn.gc := ⟨Assn.noDebt_gc⟩
instance Affine.one : Affine 1 := ⟨Assn.noDebt_one⟩
instance Affine.pure {φ : Prop} : Affine ⌜φ⌝ := ⟨Assn.noDebt_pure φ⟩
instance Affine.mul {A B : Assn} [hA : Affine A] [hB : Affine B] : Affine (A * B) :=
  ⟨hA.noDebt.mul hB.noDebt⟩
instance Affine.iSup {α : Sort*} {A : α → Assn} [hA : ∀ x, Affine (A x)] : Affine (⨆ x, A x) :=
  ⟨Assn.noDebt_iSup fun x => (hA x).noDebt⟩
instance Affine.prod_nil : Affine (List.prod ([] : List Assn)) := ⟨Assn.noDebt_one⟩
instance Affine.prod_cons {A : Assn} {Hs : List Assn} [hA : Affine A] [hs : Affine Hs.prod] :
    Affine (A :: Hs).prod := by
  rw [List.prod_cons]; exact ⟨hA.noDebt.mul hs.noDebt⟩

/-! ### Word facts from `WordsOf` -/

/-- The address and the contents of a cell of an atom are words. -/
theorem WordsOf.cell {w : ℕ} {pre post : List Assn} {A : Assn} {x v : ℕ} {upd : ℕ → Assn}
    (hW : WordsOf w (pre ++ A :: post).prod) (hA : CellAt A x v upd) :
    x < 2 ^ w ∧ v < 2 ^ w :=
  hW _ (by rw [Assn.prod_mid]; exact hA.wordFact.mul_right _)

/-- The word facts of an atom. -/
theorem WordsOf.atom {w : ℕ} {pre post : List Assn} {A : Assn} {φ : Prop} [hA : AtomWords w A φ]
    (hW : WordsOf w (pre ++ A :: post).prod) : φ :=
  hW _ (by rw [Assn.prod_mid]; exact hA.words.mul_right _)

/-- **A test with word facts.** To evaluate `e` under the registers `l` and the atoms `Hs`,
the facts that the registers are words and all word facts of the atoms may be assumed. -/
theorem EvalsToW.of_regs {w : ℕ} {l : List ℕ} {H : Assn} {e : Expr} {v : ℕ}
    (he : (∀ x ∈ l, x < 2 ^ w) → WordsOf w H → EvalsTo w (argRegs l) H e v) :
    EvalsToW w (argRegs l) H e v := by
  refine EvalsToW.of_words fun hρ => he fun x hx => ?_
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have := hρ i
  rwa [argRegs, List.getD_eq_getElem _ _ hi] at this

namespace SE

variable {w : ℕ} {p : Program} {names : List String} {l : List ℕ} {c : ℤ} {Hs : List Assn}
  {s : Stmt} {Q : Outcome → Regs → Assn}

theorem tri (h : SE w p names l c Hs s Q) :
    Tri w p (fun ρ => ⌜ρ = argRegs l⌝ * $ c * Hs.prod) s Q := h

/-- The names are only for display. -/
theorem names_irrel {names' : List String} (h : SE w p names l c Hs s Q) :
    SE w p names' l c Hs s Q := h

/-! ### General forms -/

/-- A first statement that ends normally in a fixed state, then the rest. The first statement
starts with the pool less the step of the sequence. -/
theorem of_seq {s t : Stmt} {l' : List ℕ} {c' : ℤ} {Hs' : List Assn}
    (h₁ : Tri w p (fun ρ => ⌜ρ = argRegs l⌝ * $ (c - 1) * Hs.prod) s
      (fun o ρ => ⌜o = .normal ∧ ρ = argRegs l'⌝ * $ c' * Hs'.prod))
    (h₂ : SE w p names l' c' Hs' t Q) : SE w p names l c Hs (.seq s t) Q := by
  refine (Tri.seq_normal (R := fun ρ => ⌜ρ = argRegs l'⌝ * $ c' * Hs'.prod)
    (h₁.mono_post fun o ρ => ?_) h₂).mono_pre fun ρ => ?_
  · rw [Assn.pure_and, mul_assoc, mul_assoc, mul_assoc]
  · rw [Assn.pre_pay _ _ c 1]

/-- A statement alone, that ends with outcome `O` in a fixed state. -/
theorem of_last {s : Stmt} {O : Outcome} {l' : List ℕ} {c' : ℤ} {Hs' : List Assn}
    (h₁ : Tri w p (fun ρ => ⌜ρ = argRegs l⌝ * $ c * Hs.prod) s
      (fun o ρ => ⌜o = O ∧ ρ = argRegs l'⌝ * $ c' * Hs'.prod))
    (hQ : $ c' * Hs'.prod ≤ Q O (argRegs l') * Assn.gc) : SE w p names l c Hs s Q := by
  refine h₁.conseq (fun ρ => Assn.le_mul_gc _) fun o ρ => ?_
  rw [mul_assoc, Assn.pure_mul_le]
  rintro ⟨rfl, rfl⟩
  exact hQ

/-- Fewer credits. -/
theorem credits_le {c' : ℤ} (h : SE w p names l c' Hs s Q) (hc : c' ≤ c) :
    SE w p names l c Hs s Q := by
  refine (Tri.gc_pre h).mono_pre fun ρ => ?_
  rw [show c = c' + (c - c') by ring, Assn.credits_add]
  calc ⌜ρ = argRegs l⌝ * ($ c' * $ (c - c')) * Hs.prod
      = ⌜ρ = argRegs l⌝ * $ c' * Hs.prod * $ (c - c') := by ac_rfl
    _ ≤ _ := Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (by omega))


/-! ### Statements of one step -/

theorem nop_seq {t : Stmt} {n c' : ℤ} (hn : (2 : ℤ) = n) (hc : c - n = c')
    (h : SE w p names l c' Hs t Q) : SE w p names l c Hs (.seq .nop t) Q := by
  subst hn hc
  refine of_seq (Tri.nop.mono_post fun o ρ => le_of_eq ?_) h
  rw [show c - 1 - 1 = c - 2 by ring]

theorem nop {n c' : ℤ} (hn : (1 : ℤ) = n) (hc : c - n = c')
    (hQ : $ c' * Hs.prod ≤ Q .normal (argRegs l) * Assn.gc) : SE w p names l c Hs .nop Q := by
  subst hn hc
  exact of_last Tri.nop hQ

theorem assign_seq {r : ℕ} {e : Expr} {t : Stmt} {v : ℕ} {l' : List ℕ} {n c' : ℤ}
    (he : EvalsTo w (argRegs l) Hs.prod e v) (hr : r < l.length) (hl : l.set r v = l')
    (hn : ((e.size + 2 : ℕ) : ℤ) = n) (hc : c - n = c') (h : SE w p names l' c' Hs t Q) :
    SE w p names l c Hs (.seq (.assign r e) t) Q := by
  subst hl hn hc
  refine of_seq ((Tri.assign he).mono_post fun o ρ => le_of_eq ?_) h
  rw [argRegs_set hr, show c - 1 - ((e.size : ℤ) + 1) = c - ((e.size + 2 : ℕ) : ℤ) by
    push_cast; ring]

theorem assign {r : ℕ} {e : Expr} {v : ℕ} {l' : List ℕ} {n c' : ℤ}
    (he : EvalsTo w (argRegs l) Hs.prod e v) (hr : r < l.length) (hl : l.set r v = l')
    (hn : ((e.size + 1 : ℕ) : ℤ) = n) (hc : c - n = c')
    (hQ : $ c' * Hs.prod ≤ Q .normal (argRegs l') * Assn.gc) :
    SE w p names l c Hs (.assign r e) Q := by
  subst hl hn hc
  refine of_last ((Tri.assign he).mono_post fun o ρ => le_of_eq ?_) hQ
  rw [argRegs_set hr, show c - ((e.size : ℤ) + 1) = c - ((e.size + 1 : ℕ) : ℤ) by push_cast; ring]

theorem store_seq {a e : Expr} {t : Stmt} {pre post : List Assn} {A : Assn} {x v₀ v : ℕ}
    {upd : ℕ → Assn} {n c' : ℤ} (hA : CellAt A x v₀ upd)
    (ha : EvalsTo w (argRegs l) (pre ++ A :: post).prod a x)
    (he : EvalsTo w (argRegs l) (pre ++ A :: post).prod e v)
    (hn : ((a.size + e.size + 2 : ℕ) : ℤ) = n) (hc : c - n = c')
    (h : SE w p names l c' (pre ++ upd v :: post) t Q) :
    SE w p names l c (pre ++ A :: post) (.seq (.store a e) t) Q := by
  subst hn hc
  obtain ⟨R, rfl, hupd⟩ := hA
  have hH : (pre ++ (x ↦ v₀) * R :: post).prod = (x ↦ v₀) * (R * (pre ++ post).prod) := by
    rw [Assn.prod_mid, mul_assoc]
  rw [hH] at ha he
  refine of_seq ?_ h
  rw [hH]
  refine (Tri.store ha he).mono_post fun o ρ => le_of_eq ?_
  rw [hupd, Assn.prod_mid, show c - 1 - ((a.size : ℤ) + e.size + 1) =
    c - ((a.size + e.size + 2 : ℕ) : ℤ) by push_cast; ring]
  ac_rfl

theorem store {a e : Expr} {pre post : List Assn} {A : Assn} {x v₀ v : ℕ}
    {upd : ℕ → Assn} {n c' : ℤ} (hA : CellAt A x v₀ upd)
    (ha : EvalsTo w (argRegs l) (pre ++ A :: post).prod a x)
    (he : EvalsTo w (argRegs l) (pre ++ A :: post).prod e v)
    (hn : ((a.size + e.size + 1 : ℕ) : ℤ) = n) (hc : c - n = c')
    (hQ : $ c' * (pre ++ upd v :: post).prod ≤ Q .normal (argRegs l) * Assn.gc) :
    SE w p names l c (pre ++ A :: post) (.store a e) Q := by
  subst hn hc
  obtain ⟨R, rfl, hupd⟩ := hA
  have hH : (pre ++ (x ↦ v₀) * R :: post).prod = (x ↦ v₀) * (R * (pre ++ post).prod) := by
    rw [Assn.prod_mid, mul_assoc]
  rw [hH] at ha he
  refine of_last ?_ hQ
  rw [hH]
  refine (Tri.store ha he).mono_post fun o ρ => le_of_eq ?_
  rw [hupd, Assn.prod_mid, show c - ((a.size : ℤ) + e.size + 1) =
    c - ((a.size + e.size + 1 : ℕ) : ℤ) by push_cast; ring]
  ac_rfl

theorem rand_seq {r : ℕ} {t : Stmt} {n c' : ℤ} (hr : r < l.length) (hn : (2 : ℤ) = n)
    (hc : c - n = c') (h : ∀ u, u < 2 ^ w → SE w p names (l.set r u) c' Hs t Q) :
    SE w p names l c Hs (.seq (.rand r) t) Q := by
  subst hn hc
  refine (Tri.seq_normal (R := fun ρ => ⨆ u, ⌜u < 2 ^ w⌝ *
      (⌜ρ = argRegs (l.set r u)⌝ * $ (c - 2) * Hs.prod))
    ((Tri.rand (ρ := argRegs l) (c := c - 1) (H := Hs.prod)).mono_post fun o ρ => ?_)
    (Tri.exists_pre fun u => Tri.pure_pre fun hu => h u hu)).mono_pre fun ρ => ?_
  · intro h₀ c₀ hx
    simp only [Assn.iSup_apply, Assn.pure_credits_apply] at hx
    obtain ⟨u, ⟨rfl, hu, rfl⟩, hH⟩ := hx
    refine Assn.pure_mul_apply.mpr ⟨rfl, (Assn.iSup_apply _ _ _).mpr ⟨u,
      Assn.pure_mul_apply.mpr ⟨hu, Assn.pre_apply.mpr ⟨argRegs_set hr u, ?_⟩⟩⟩⟩
    convert hH using 1; ring
  · rw [Assn.pre_pay _ _ c 1]

theorem rand {r : ℕ} {n c' : ℤ} (hr : r < l.length) (hn : (1 : ℤ) = n) (hc : c - n = c')
    (hQ : ∀ u, u < 2 ^ w → $ c' * Hs.prod ≤ Q .normal (argRegs (l.set r u)) * Assn.gc) :
    SE w p names l c Hs (.rand r) Q := by
  subst hn hc
  refine Tri.rand.conseq (fun ρ => Assn.le_mul_gc _) fun o ρ => ?_
  refine Assn.iSup_le_iff'.mpr fun u => ?_
  rw [mul_assoc, Assn.pure_mul_le]
  rintro ⟨rfl, hu, rfl⟩
  rw [argRegs_set hr]
  exact hQ u hu

theorem ret {e : Expr} {v : ℕ} {n c' : ℤ} (he : EvalsTo w (argRegs l) Hs.prod e v)
    (hn : ((e.size + 1 : ℕ) : ℤ) = n) (hc : c - n = c')
    (hQ : $ c' * Hs.prod ≤ Q (.returned v) (argRegs l) * Assn.gc) :
    SE w p names l c Hs (.ret e) Q := by
  subst hn hc
  refine of_last ((Tri.ret he).mono_post fun o ρ => le_of_eq ?_) hQ
  rw [show c - ((e.size : ℤ) + 1) = c - ((e.size + 1 : ℕ) : ℤ) by push_cast; ring]

/-- A return first in a sequence: the rest never runs. -/
theorem ret_seq {e : Expr} {t : Stmt} {v : ℕ} {n c' : ℤ} (he : EvalsTo w (argRegs l) Hs.prod e v)
    (hn : ((e.size + 2 : ℕ) : ℤ) = n) (hc : c - n = c')
    (hQ : $ c' * Hs.prod ≤ Q (.returned v) (argRegs l) * Assn.gc) :
    SE w p names l c Hs (.seq (.ret e) t) Q := by
  subst hn hc
  refine (Tri.seq (Tri.ret (c := c - 1) he) ?_ fun u ρ => ?_).mono_pre fun ρ => ?_
  · refine Tri.mono_pre Tri.of_bot fun ρ => ?_
    rw [mul_assoc, Assn.pure_mul_le]; rintro ⟨h, -⟩; cases h
  · rw [mul_assoc, Assn.pure_mul_le]; rintro ⟨h, rfl⟩; cases h
    rw [show c - 1 - ((e.size : ℤ) + 1) = c - ((e.size + 2 : ℕ) : ℤ) by push_cast; ring]
    exact hQ
  · rw [Assn.pre_pay _ _ c 1]

/-! ### Sequences and conditionals -/

/-- A sequence whose first part is a sequence. -/
theorem seq_assoc {a b t : Stmt} {c' : ℤ} (hc : c - 1 = c')
    (h : SE w p names l c' Hs (.seq a (.seq b t)) Q) :
    SE w p names l c Hs (.seq (.seq a b) t) Q := by
  subst hc
  refine (Tri.seq_assoc h).mono_pre fun ρ => le_of_eq ?_
  rw [Nat.cast_one, ← Assn.pre_pay]

theorem cond_seq {e : Expr} {s₁ s₂ t : Stmt} {v : ℕ} {n c' : ℤ}
    (he : EvalsTo w (argRegs l) Hs.prod e v) (hn : ((e.size + 1 : ℕ) : ℤ) = n) (hc : c - n = c')
    (h₁ : v ≠ 0 → SE w p names l c' Hs (.seq s₁ t) Q)
    (h₂ : v = 0 → SE w p names l c' Hs (.seq s₂ t) Q) :
    SE w p names l c Hs (.seq (.cond e s₁ s₂) t) Q := by
  subst hn hc
  have e₁ : c - ((e.size : ℤ) + 1) = c - ((e.size + 1 : ℕ) : ℤ) := by push_cast; ring
  refine Tri.seq_cond he (fun hv => ?_) (fun hv => ?_)
  · rw [e₁]; exact h₁ hv
  · rw [e₁]; exact h₂ hv

theorem cond {e : Expr} {s₁ s₂ : Stmt} {v : ℕ} {n c' : ℤ}
    (he : EvalsTo w (argRegs l) Hs.prod e v) (hn : ((e.size + 1 : ℕ) : ℤ) = n) (hc : c - n = c')
    (h₁ : v ≠ 0 → SE w p names l c' Hs s₁ Q) (h₂ : v = 0 → SE w p names l c' Hs s₂ Q) :
    SE w p names l c Hs (.cond e s₁ s₂) Q := by
  subst hn hc
  have e₁ : c - ((e.size : ℤ) + 1) = c - ((e.size + 1 : ℕ) : ℤ) := by push_cast; ring
  refine Tri.cond he (fun hv => ?_) (fun hv => ?_)
  · rw [e₁]; exact h₁ hv
  · rw [e₁]; exact h₂ hv

/-! ### Calls -/

/-- A call first in a sequence. The pool and the atoms give the callee's pre and a frame
`$ c₁ * Hs₁.prod`; after the call, the frame and the callee's post are owned, and register `r`
holds the returned value. -/
theorem call_seq {α : Type*} {S : Spec α} {f r : ℕ} {args : List Expr} {t : Stmt}
    (hf : Meets w p f S) (x : α) {vs : List ℕ} {c₁ : ℤ} {Hs₁ : List Assn} {n : ℤ}
    (hargs : EvalsArgs w (argRegs l) Hs.prod args vs)
    (hle : $ c * Hs.prod ≤ S.pre x vs * ($ c₁ * Hs₁.prod))
    (hr : r < l.length) (hn : ((argsSize args + 2 : ℕ) : ℤ) = n)
    (h : ∀ v, SE w p names (l.set r v) (c₁ - n) (Hs₁ ++ [S.post x vs v]) t Q) :
    SE w p names l c Hs (.seq (.call r f args) t) Q := by
  subst hn
  have hargs' : EvalsArgs w (argRegs l) ($ c * Hs.prod) args vs :=
    hargs.of_le (le_of_le_of_eq (Assn.mul_le_mul_of_le le_top le_rfl) (mul_comm _ _))
  refine (Tri.seq_normal (R := fun ρ => ⨆ v, ⌜ρ = argRegs (l.set r v)⌝ *
      $ (c₁ - ((argsSize args + 2 : ℕ) : ℤ)) * (Hs₁ ++ [S.post x vs v]).prod)
    ((Tri.call_of_le (c := -1) hf hargs' hle).mono_post fun o ρ => ?_)
    (Tri.exists_pre fun v => h v)).mono_pre fun ρ => ?_
  · intro h₀ c₀ hx
    rw [Assn.iSup_apply] at hx
    obtain ⟨v, hx⟩ := hx
    rw [Assn.pure_credits_apply] at hx
    obtain ⟨⟨rfl, rfl⟩, hH⟩ := hx
    refine Assn.pure_mul_apply.mpr ⟨rfl, (Assn.iSup_apply _ _ _).mpr
      ⟨v, Assn.pre_apply.mpr ⟨argRegs_set hr v, ?_⟩⟩⟩
    have e : S.post x vs v * ($ c₁ * Hs₁.prod) = $ c₁ * (Hs₁ ++ [S.post x vs v]).prod := by
      simp only [List.prod_append, List.prod_cons, List.prod_nil, mul_one]; ac_rfl
    rw [e, Assn.credits_mul_apply] at hH
    convert hH using 1; push_cast; ring
  · rw [Assn.pre_credits, Assn.pre_pay _ _ c 1, show c - 1 = -1 + c by ring]

/-- A call alone. -/
theorem call {α : Type*} {S : Spec α} {f r : ℕ} {args : List Expr}
    (hf : Meets w p f S) (x : α) {vs : List ℕ} {c₁ : ℤ} {Hs₁ : List Assn} {n : ℤ}
    (hargs : EvalsArgs w (argRegs l) Hs.prod args vs)
    (hle : $ c * Hs.prod ≤ S.pre x vs * ($ c₁ * Hs₁.prod))
    (hr : r < l.length) (hn : ((argsSize args + 1 : ℕ) : ℤ) = n)
    (hQ : ∀ v, $ (c₁ - n) * (Hs₁ ++ [S.post x vs v]).prod ≤
      Q .normal (argRegs (l.set r v)) * Assn.gc) :
    SE w p names l c Hs (.call r f args) Q := by
  subst hn
  have hargs' : EvalsArgs w (argRegs l) ($ c * Hs.prod) args vs :=
    hargs.of_le (le_of_le_of_eq (Assn.mul_le_mul_of_le le_top le_rfl) (mul_comm _ _))
  refine (Tri.call_of_le (c := 0) hf hargs' hle).conseq (fun ρ => ?_) fun o ρ => ?_
  · rw [Assn.pre_credits, zero_add]; exact Assn.le_mul_gc _
  · refine Assn.iSup_le_iff'.mpr fun v => ?_
    rw [mul_assoc, Assn.pure_mul_le]
    rintro ⟨rfl, rfl⟩
    rw [argRegs_set hr]
    refine le_trans (le_of_eq ?_) (hQ v)
    simp only [List.prod_append, List.prod_cons, List.prod_nil, mul_one]
    rw [show c₁ - ((argsSize args + 1 : ℕ) : ℤ) = (0 - ((argsSize args : ℤ) + 1)) + c₁ by
      push_cast; ring, Assn.credits_add]
    ac_rfl


/-! ### Normal form of the atoms -/

section Norm

variable {pre post : List Assn}

theorem norm_mul {A B : Assn} (h : SE w p names l c (pre ++ A :: B :: post) s Q) :
    SE w p names l c (pre ++ (A * B) :: post) s Q := by
  unfold SE at h ⊢; rwa [← Assn.prod_mid_two]

theorem norm_one (h : SE w p names l c (pre ++ post) s Q) :
    SE w p names l c (pre ++ 1 :: post) s Q := by
  unfold SE at h ⊢; rwa [Assn.prod_mid, one_mul]

theorem norm_pure {φ : Prop} (h : φ → SE w p names l c (pre ++ post) s Q) :
    SE w p names l c (pre ++ ⌜φ⌝ :: post) s Q := by
  refine (Tri.pure_pre (P := fun ρ => ⌜ρ = argRegs l⌝ * $ c * (pre ++ post).prod) h).mono_pre
    fun ρ => le_of_eq ?_
  rw [Assn.prod_mid]; ac_rfl

theorem norm_pure_and {φ ψ : Prop} (h : SE w p names l c (pre ++ ⌜φ⌝ :: ⌜ψ⌝ :: post) s Q) :
    SE w p names l c (pre ++ ⌜φ ∧ ψ⌝ :: post) s Q := by
  rw [Assn.pure_and]; exact norm_mul h

theorem norm_credits {z : ℤ} (h : SE w p names l (c + z) (pre ++ post) s Q) :
    SE w p names l c (pre ++ $ z :: post) s Q := by
  unfold SE at h ⊢; simp only [Assn.prod_mid, Assn.pre_credits]; exact h

theorem norm_iSup {α : Sort*} {R : α → Assn} (h : ∀ x, SE w p names l c (pre ++ R x :: post) s Q) :
    SE w p names l c (pre ++ (⨆ x, R x) :: post) s Q := by
  refine (Tri.exists_pre (P := fun x ρ => ⌜ρ = argRegs l⌝ * $ c * (pre ++ R x :: post).prod)
    h).mono_pre fun ρ => le_of_eq ?_
  simp only [Assn.prod_mid, Assn.iSup_mul, Assn.mul_iSup]

theorem norm_prod {L : List Assn} (h : SE w p names l c (pre ++ L ++ post) s Q) :
    SE w p names l c (pre ++ L.prod :: post) s Q := by
  unfold SE at h ⊢; rwa [← Assn.prod_mid_list]

/-- Throw away an atom without debt. -/
theorem norm_drop {A : Assn} [hA : Affine A] (h : SE w p names l c (pre ++ post) s Q) :
    SE w p names l c (pre ++ A :: post) s Q := by
  refine (Tri.drop h hA.noDebt).mono_pre fun ρ => le_of_eq ?_
  rw [Assn.prod_mid]; ac_rfl

theorem norm_bot : SE w p names l c (pre ++ ⊥ :: post) s Q := by
  refine Tri.mono_pre Tri.of_bot fun ρ => le_of_eq ?_
  rw [Assn.prod_mid, Assn.bot_mul, Assn.mul_bot]

/-- Replace an atom by a weaker one (up to garbage). -/
theorem weaken {A B : Assn} (hAB : A ≤ B * Assn.gc) (h : SE w p names l c (pre ++ B :: post) s Q) :
    SE w p names l c (pre ++ A :: post) s Q := by
  refine (Tri.gc_pre h).mono_pre fun ρ => ?_
  rw [Assn.prod_mid, Assn.prod_mid]
  calc ⌜ρ = argRegs l⌝ * $ c * (A * (pre ++ post).prod)
      ≤ ⌜ρ = argRegs l⌝ * $ c * (B * Assn.gc * (pre ++ post).prod) :=
        Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le hAB le_rfl)
    _ = _ := by ac_rfl

/-- Replace an atom by an equal one. -/
theorem rewrite {A B : Assn} (hAB : A = B) (h : SE w p names l c (pre ++ B :: post) s Q) :
    SE w p names l c (pre ++ A :: post) s Q := hAB ▸ h

end Norm

/-! ### Word facts -/

/-- The registers hold words. -/
theorem regs_words (h : (∀ v ∈ l, v < 2 ^ w) → SE w p names l c Hs s Q) :
    SE w p names l c Hs s Q := by
  refine Tri.of_regs fun ρ₀ hρ₀ => ?_
  by_cases hρ : ρ₀ = argRegs l
  · subst hρ
    have hw : ∀ v ∈ l, v < 2 ^ w := by
      intro v hv
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
      have := hρ₀ i
      rwa [argRegs, List.getD_eq_getElem _ _ hi] at this
    exact (h hw).mono_pre fun ρ => Assn.pure_mul_le.mpr fun _ => le_rfl
  · refine Tri.mono_pre Tri.of_bot fun ρ => ?_
    rw [Assn.pure_mul_le]
    rintro rfl h c hx
    exact hρ (Assn.pre_apply.mp hx).1

/-- A register holds a word (the `i`-th element of the list). -/
theorem reg_word (hl : ∀ v ∈ l, v < 2 ^ w) {i : ℕ} (hi : i < l.length) : l[i] < 2 ^ w :=
  hl _ (List.getElem_mem hi)

/-- The address and the contents of a cell are words. -/
theorem cell_words {pre post : List Assn} {A : Assn} {x v : ℕ} {upd : ℕ → Assn}
    (hA : CellAt A x v upd)
    (h : x < 2 ^ w → v < 2 ^ w → SE w p names l c (pre ++ A :: post) s Q) :
    SE w p names l c (pre ++ A :: post) s Q :=
  Tri.of_wordFact (φ := x < 2 ^ w ∧ v < 2 ^ w)
    (fun ρ => by rw [Assn.prod_mid]; exact (hA.wordFact.mul_right _).mul_left _)
    fun h' => h h'.1 h'.2

/-- The word facts of an atom. -/
theorem atom_words {pre post : List Assn} {A : Assn} {φ : Prop} [hA : AtomWords w A φ]
    (h : φ → SE w p names l c (pre ++ A :: post) s Q) :
    SE w p names l c (pre ++ A :: post) s Q :=
  Tri.of_wordFact (fun ρ => by rw [Assn.prod_mid]; exact (hA.words.mul_right _).mul_left _) h

/-- **All word facts in a step.** The registers hold words, and every word fact of the atoms
holds (`WordsOf.cell`, `WordsOf.atom`). -/
theorem words (h : (∀ v ∈ l, v < 2 ^ w) → WordsOf w Hs.prod → SE w p names l c Hs s Q) :
    SE w p names l c Hs s Q :=
  regs_words fun hl => Tri.of_wordFact (fun _ => (WordsOf.wordFact _).mul_left _) (h hl)

/-! ### Entry -/

/-- Pad the register list with zeros. -/
theorem pad (k : ℕ) {l' : List ℕ} (hl : l ++ List.replicate k 0 = l')
    (h : SE w p names l' c Hs s Q) : SE w p names l c Hs s Q := by
  subst hl; unfold SE at h ⊢; rwa [argRegs_append_zeros] at h

/-- Fix the register list from an equation on the list. -/
theorem regs_eq {l' : List ℕ} (hl : l = l') (h : SE w p names l' c Hs s Q) :
    SE w p names l c Hs s Q := hl ▸ h

/-- **Entry from `Meets`.** The body starts with the arguments as registers, no credits in the
pool, and the pre of the specification as its one atom. -/
theorem meets {α : Type*} {S : Spec α} {f : ℕ} {body : Stmt} (hp : p.procs[f]? = some body)
    (h : ∀ x args, SE w p names args 0 [S.pre x args] body (fun o _ => S.post x args o.value)) :
    Meets w p f S :=
  ⟨body, hp, fun x args => (h x args).tri.mono_pre fun ρ => le_of_eq (by
    rw [Assn.credits_zero, mul_one, List.prod_cons, List.prod_nil, mul_one])⟩

/-- **Entry from a triple** whose pre fixes the registers. -/
theorem of_tri {P : Assn} (h : SE w p names l 0 [P] s Q) :
    Tri w p (fun ρ => ⌜ρ = argRegs l⌝ * P) s Q :=
  h.tri.mono_pre fun ρ => le_of_eq (by
    rw [Assn.credits_zero, mul_one, List.prod_cons, List.prod_nil, mul_one])

end SE

end WordRAM
