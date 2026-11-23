module

public import WordRAM.Sep.Record
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

/-!
# Examples of the layouts

* How a user declares a record type with named fields, in a few lines, and reads and writes a
  field.
* A write to a table, and a push on a list with a capacity, as chains of the lemmas of
  `WordRAM/Sep/Layouts.lean`.

The definitions are in the namespace `WordRAM.Sep.Examples`.
-/

@[expose] public section

open WordRAM.Sep

namespace WordRAM.Sep.Examples

open WordRAM

/-! ### A record type: an arc of a residual graph -/

/-- An arc: its head, the next arc in a list, and its capacity. -/
structure Arc where
  head : ℕ
  next : ℕ
  cap : ℕ

/-- The layout of an arc: three fields, in this order. -/
def Arc.layout : RecordType Arc 3 where
  fields :=
    { toFun := fun r => ![r.head, r.next, r.cap]
      invFun := fun v => ⟨v 0, v 1, v 2⟩
      left_inv := fun _ => rfl
      right_inv := fun v => by funext i; fin_cases i <;> rfl }

/-- The field names are offsets. -/
abbrev Arc.headF : Fin 3 := 0
abbrev Arc.nextF : Fin 3 := 1
abbrev Arc.capF : Fin 3 := 2

/-- Reading the capacity of an arc at `a`: the cell `a + 2`. -/
example (a : ℕ) (r : Arc) : Assn.recordOf Arc.layout a r ≤ (a + 2 ↦ r.cap) * ⊤ :=
  Assn.recordOf_le_pointsTo Arc.layout a r Arc.capF

/-- Writing the capacity of an arc keeps the other fields. -/
example (a : ℕ) (r : Arc) (x : ℕ) :
    (a + 2 ↦ x) * Assn.recordExcept a (Arc.layout.fields r) Arc.capF =
      Assn.recordOf Arc.layout a { r with cap := x } :=
  Assn.recordOf_update Arc.layout a (r := r) (i := Arc.capF)
    (by funext j; fin_cases j <;> rfl)

/-! ### Tables and lists with a capacity -/

/-- Write entry `i` of a table: take it out, change it, put it back. The rest is the same term
before and after. -/
example (a n i v : ℕ) (f : ℕ → ℕ) (hi : i < n) :
    Assn.table a n f = (a + i ↦ f i) * Assn.tableExcept a n f i ∧
    (a + i ↦ v) * Assn.tableExcept a n f i = Assn.table a n (Function.update f i v) :=
  ⟨Assn.table_eq_mid hi f, Assn.table_update hi f v⟩

/-- Push `x` on a list with a capacity: the next cell is owned; after the two writes, the list
with `x` at the end. -/
example (a cap x : ℕ) (l : List ℕ) (hl : l.length < cap) :
    (∃ y, Assn.vec a cap l ≥ (a ↦ l.length) * (a + 1 + l.length ↦ y) * Assn.vecRest a cap l) ∧
    (a ↦ l.length + 1) * (a + 1 + l.length ↦ x) * Assn.vecRest a cap l =
      Assn.vec a cap (l ++ [x]) :=
  ⟨⟨0, Assn.vec_le_of_parts hl 0⟩, (Assn.vec_concat hl x).symm⟩

end WordRAM.Sep.Examples
