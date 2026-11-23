module

public import WordRAM.Sep.CostSpec
public import WordRAM.Sep.Examples

/-!
# An example of a cost up to a constant

`fillZero` of `WordRAM/Sep/Examples.lean` costs `14 * len + 12`. Here its specification without
credits, `fillZeroSpecO`, is met with a cost up to a constant times `len + 1`
(`fillZero_meetsO`): the explicit proof gives the cost, and `MeetsO.of_meets` hides the constant.
-/

@[expose] public section

open WordRAM.Sep

namespace WordRAM.Sep.Examples

open WordRAM

/-- The specification of `fillZero`, with no credits. -/
def fillZeroSpecO (w : ℕ) : Spec (ℕ × List ℕ) where
  pre x args := ⌜args = [x.1, x.2.length] ∧ 1 < 2 ^ w ∧ x.1 + x.2.length < 2 ^ w⌝ *
    Assn.list x.1 x.2
  post := (fillZeroSpec w).post

theorem fillZero_meetsO {w : ℕ} {p : Program} {b : ℕ} (hp : p.procs[b]? = some fillZero) :
    MeetsO w p b (fillZeroSpecO w) fun x _ => x.2.length + 1 := by
  refine MeetsO.of_meets (T := fun x _ => 14 * x.2.length + 12) ?_ ⟨26, fun _ => by dsimp only; omega⟩
  refine (fillZero_meets hp).conseq (fun x args => ?_) (fun _ _ _ => Assn.le_mul_gc _)
  refine le_trans (le_of_eq ?_) (Assn.le_mul_gc _)
  simp only [Spec.withCost, fillZeroSpecO, fillZeroSpec, mul_right_comm]
