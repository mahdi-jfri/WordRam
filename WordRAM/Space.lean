module

public import WordRAM.Model

/-!
# Space: words of linear reach, and programs without recursion

A run of the model uses memory cells and a call stack, and the model counts neither. A statement
can still bound both, with the two definitions of this file, and without a change to the model.

* **Memory.** Every address is a word, so a run at word size `w` reaches only the `2 ^ w` cells
  `0, …, 2 ^ w - 1`. The word size `linearWordSize c input` is the number of bits of
  `N = len + max + 2` (the length of the input, plus its largest number, plus two), plus `c`. So a
  run at this word size reaches at most `2 ^ (c + 1) * N` cells, which is linear in the size of
  the input for a constant `c`. The words still have `Θ(log N)` bits, as in the standard word RAM:
  the constant `c` is added to the number of bits of `N`, where `wordSize c input` multiplies it.
* **Stack.** Each running procedure has its own registers, which the model keeps on a call stack
  outside memory. A procedure names its registers by constants of the program text, and a call
  fills only as many registers as it has arguments in the program text, so every frame holds a
  number of registers fixed by the program. A program without recursion
  (`Program.IsNonRecursive`: procedure `i` calls only procedures `j` with `i < j`) never has two
  frames of the same procedure on the stack, so the stack holds at most one frame per procedure,
  and its size is a constant of the program.

So a statement that a program `P` with `P.IsNonRecursive` halts at word size
`linearWordSize c input` says that `P` runs in space `O(N)`: memory and stack together. The
library `WordRAM/Derec/` turns a program written with recursion of logarithmic depth into such a
program.
-/

@[expose] public section

namespace WordRAM

/-- The word size for `input` with constant `c`, for runs in linear space: the number of bits of
`len + max + 2`, plus `c`, where `len` is the length of the input and `max` is its largest number.
A run at this word size reaches at most `2 ^ (c + 1) * (len + max + 2)` memory cells, since every
address is a word. -/
def linearWordSize (c : ℕ) (input : List ℕ) : ℕ :=
  Nat.log 2 (input.length + input.foldr max 0 + 2) + 1 + c

/-- The statement `s` contains a call of procedure `f`. -/
def Stmt.Calls (f : ℕ) : Stmt → Prop
  | .call _ g _ => g = f
  | .seq s t => s.Calls f ∨ t.Calls f
  | .cond _ s t => s.Calls f ∨ t.Calls f
  | .loop _ body => body.Calls f
  | _ => False

/-- The program `p` has no recursion: procedure `i` calls only procedures `j` with `i < j`. Along
the call stack the procedures then have increasing indices, so the stack holds at most one frame
of each procedure. -/
def Program.IsNonRecursive (p : Program) : Prop :=
  ∀ (i : ℕ) (s : Stmt), p.procs[i]? = some s → ∀ j, s.Calls j → i < j

end WordRAM
