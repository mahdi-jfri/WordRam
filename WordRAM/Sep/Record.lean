module

public import WordRAM.Sep.Layouts
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Logic.Equiv.Defs

/-!
# Records: blocks of cells with named fields

A record of `n` fields is a function `v : Fin n → ℕ`, stored at `a, …, a + n - 1`. A field name
is a constant of type `Fin n`, its offset. Reading a field is `record_le_pointsTo`. Writing a field
is `record_eq_mid`, then `record_update`; the other fields are in `recordExcept a v i`, which is the
same term before and after the write (`recordExcept_update`).

A user who wants a Lean structure for the record declares a `RecordType ρ n`: an equivalence
between the structure and its fields. Then `Assn.recordOf R a r` is the record of `r`, and a write
is `recordOf_update`, whose side condition (that the new structure has the updated fields) is
usually `funext j; fin_cases j <;> rfl`. An example is in `WordRAM/Sep/LayoutsExamples.lean`.
-/

@[expose] public section

open WordRAM.Sep

namespace WordRAM

namespace Assn

variable {n : ℕ}

/-- The fields `v 0, …, v (n - 1)` at `a, …, a + n - 1`. -/
def record (a : ℕ) (v : Fin n → ℕ) : Assn := ∏ i : Fin n, (a + (i : ℕ) ↦ v i)

/-- The record without its field `i`. -/
def recordExcept (a : ℕ) (v : Fin n → ℕ) (i : Fin n) : Assn :=
  ∏ j ∈ Finset.univ.erase i, (a + (j : ℕ) ↦ v j)

/-- Take field `i` out. -/
theorem record_eq_mid (a : ℕ) (v : Fin n → ℕ) (i : Fin n) :
    record a v = (a + i ↦ v i) * recordExcept a v i :=
  prod_eq_mul_erase (Finset.mem_univ i) _

theorem recordExcept_update (a : ℕ) (v : Fin n → ℕ) (i : Fin n) (x : ℕ) :
    recordExcept a (Function.update v i x) i = recordExcept a v i :=
  Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- **Write** field `i`: the other fields are kept. -/
theorem record_update (a : ℕ) (v : Fin n → ℕ) (i : Fin n) (x : ℕ) :
    (a + i ↦ x) * recordExcept a v i = record a (Function.update v i x) := by
  rw [record_eq_mid a _ i, recordExcept_update, Function.update_self]

/-- **Read** field `i`. -/
theorem record_le_pointsTo (a : ℕ) (v : Fin n → ℕ) (i : Fin n) :
    record a v ≤ (a + i ↦ v i) * ⊤ := by
  rw [record_eq_mid a v i]; exact mul_le_mul_of_le le_rfl le_top

/-- A record is a table. -/
theorem record_eq_table (a : ℕ) (v : Fin n → ℕ) :
    record a v = table a n (fun j => if h : j < n then v ⟨j, h⟩ else 0) := by
  rw [table, ← Fin.prod_univ_eq_prod_range (fun j => (a + j ↦ if h : j < n then v ⟨j, h⟩ else 0))]
  exact Finset.prod_congr rfl fun i _ => by simp

/-- A record is the list of its fields. -/
theorem record_eq_list (a : ℕ) (v : Fin n → ℕ) : record a v = list a (List.ofFn v) := by
  rw [record_eq_table, table_eq_list]
  congr 1
  refine List.ext_getElem (by simp [tab]) fun i h₁ h₂ => ?_
  simp only [tab, List.length_map, List.length_range] at h₁
  simp [tab, h₁]

theorem noDebt_record (a : ℕ) (v : Fin n → ℕ) : NoDebt (record a v) :=
  noDebt_prod _ fun _ _ => noDebt_pointsTo _ _

theorem noDebt_recordExcept (a : ℕ) (v : Fin n → ℕ) (i : Fin n) : NoDebt (recordExcept a v i) :=
  noDebt_prod _ fun _ _ => noDebt_pointsTo _ _

end Assn

/-- A record at word addresses: if it has a field, it ends at most at `2 ^ w`; and each field
is a word. -/
theorem WordFact.record {w n : ℕ} (a : ℕ) (v : Fin n → ℕ) :
    WordFact w (Assn.record a v) ((0 < n → a + n ≤ 2 ^ w) ∧ ∀ i, v i < 2 ^ w) := by
  rw [Assn.record_eq_table]
  refine (WordFact.table a n _).mono ?_
  rintro ⟨h₁, h₂⟩
  exact ⟨h₁, fun i => by simpa using h₂ i i.isLt⟩

/-! ### Record types -/

/-- A record type: a type `ρ` whose values are stored as `n` fields. -/
structure RecordType (ρ : Type*) (n : ℕ) where
  /-- The fields of a value, and the value of given fields. -/
  fields : ρ ≃ (Fin n → ℕ)

namespace Assn

variable {ρ : Type*} {n : ℕ}

/-- The record of the value `r` at `a`. -/
def recordOf (R : RecordType ρ n) (a : ℕ) (r : ρ) : Assn := record a (R.fields r)

/-- **Read** field `i` of a value. -/
theorem recordOf_le_pointsTo (R : RecordType ρ n) (a : ℕ) (r : ρ) (i : Fin n) :
    recordOf R a r ≤ (a + i ↦ R.fields r i) * ⊤ :=
  record_le_pointsTo a _ i

/-- Take field `i` of a value out. -/
theorem recordOf_eq_mid (R : RecordType ρ n) (a : ℕ) (r : ρ) (i : Fin n) :
    recordOf R a r = (a + i ↦ R.fields r i) * recordExcept a (R.fields r) i :=
  record_eq_mid a _ i

/-- **Write** field `i` of a value: the result is the record of any value `r'` whose fields are
those of `r` with field `i` changed to `x`. -/
theorem recordOf_update (R : RecordType ρ n) (a : ℕ) {r r' : ρ} {i : Fin n} {x : ℕ}
    (h : R.fields r' = Function.update (R.fields r) i x) :
    (a + i ↦ x) * recordExcept a (R.fields r) i = recordOf R a r' := by
  rw [recordOf, h, record_update]

theorem noDebt_recordOf (R : RecordType ρ n) (a : ℕ) (r : ρ) : NoDebt (recordOf R a r) :=
  noDebt_record _ _

end Assn

theorem WordFact.recordOf {w n : ℕ} {ρ : Type*} (R : RecordType ρ n) (a : ℕ) (r : ρ) :
    WordFact w (Assn.recordOf R a r) ((0 < n → a + n ≤ 2 ^ w) ∧ ∀ i, R.fields r i < 2 ^ w) :=
  WordFact.record a _

end WordRAM
