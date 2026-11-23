module

public import Lean.LabelAttribute
public meta import Lean.LabelAttribute
public import Lean.Meta.Tactic.Simp.RegisterCommand
public meta import Lean.Meta.Tactic.Simp.RegisterCommand

/-!
# The attributes `sep_cell` and `sep_len`

A lemma with the attribute `@[sep_cell]` says that an atom owns a cell: its conclusion is
`CellAt A x v upd` (`WordRAM/Sep/Exec.lean`). The tactics of `WordRAM/Sep/Tactic.lean` use these
lemmas to find the atom that owns an address.

The simp set `sep_len` holds equations for the lengths of lists (`(l₁ ++ l₂).length = …`). The
side condition discharger of the tactics rewrites with it before `omega`, so an index in range
or a length equation of a list built by a user's function is proved once the user adds the
length lemma of that function: `attribute [sep_len] length_foo`.

An attribute must be declared in a file before the one that uses it, hence this file.
-/

public meta section

/-- Lemmas `CellAt A x v upd`: the atom `A` owns the cell `x`. -/
register_label_attr sep_cell

/-- Equations for the lengths of lists, used by the side condition discharger before `omega`. -/
register_simp_attr sep_len
