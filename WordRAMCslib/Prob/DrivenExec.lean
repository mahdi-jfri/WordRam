module

public import WordRAMCslib.Defs
public import CslibFrontier.Computability.WordRAM.Structured

/-!
# Structured runs of cslib-frontier programs driven by random bits

`DrivenExec` extends `Cslib.WordRAM.Exec` with rejection-sampled `rand` on `ω`, matching
`drivenStep`.
-/

@[expose] public section

namespace WordRAMCslib

open Cslib.WordRAM

variable {B : Basis} {r : ℕ}

/-- `DrivenExec w ω c (x, q) (y, q') n`: `c` leads from `(x, q)` to `(y, q')` in `n` instructions
at word size `w`, answering `rand` by rejection sampling on `ω`. -/
inductive DrivenExec (w : ℕ) (ω : ℕ → Bool) :
    Code B r → Data r × ℕ → Data r × ℕ → ℕ → Prop where
  /-- A deterministic basis operation takes 1 instruction and leaves the bit position unchanged. -/
  | op {o : Op B r} {x y : Data r} {q : ℕ} :
      o.eval w x = some y → DrivenExec w ω (.op o) (x, q) (y, q) 1
  /-- A `rand` instruction draws from `[0, x.regs src]` via `rejIndex` and advances the position. -/
  | rand {dst src : Fin r} {x : Data r} {q j : ℕ} :
      Fits w (x.regs src) → rejIndex w (x.regs src) ω q = some j →
      DrivenExec w ω (.rand dst src) (x, q)
        (x.set dst (WordRAM.readWord ω (q + j * w) w % (x.regs src + 1)), q + (j + 1) * w) 1
  /-- Sequential composition adds the instruction counts of its two parts. -/
  | seq {c₁ c₂ : Code B r} {x y z : Data r × ℕ} {m n : ℕ} :
      DrivenExec w ω c₁ x y m → DrivenExec w ω c₂ y z n →
      DrivenExec w ω (.seq c₁ c₂) x z (m + n)
  /-- A taken branch runs `pos` after 1 branch instruction. -/
  | branch_pos {c : Cond r} {pos neg : Code B r} {x y : Data r × ℕ} {n : ℕ} :
      c.Holds x.1 → DrivenExec w ω pos x y n → DrivenExec w ω (.branch c pos neg) x y (n + 1)
  /-- An untaken branch runs `neg` plus 1 branch and 1 jump instruction. -/
  | branch_neg {c : Cond r} {pos neg : Code B r} {x y : Data r × ℕ} {n : ℕ} :
      ¬c.Holds x.1 → DrivenExec w ω neg x y n → DrivenExec w ω (.branch c pos neg) x y (n + 2)
  /-- A loop whose condition fails exits in 2 instructions (branch and jump). -/
  | loop_exit {c : Cond r} {body : Code B r} {x : Data r × ℕ} :
      ¬c.Holds x.1 → DrivenExec w ω (.loop c body) x x 2
  /-- A loop whose condition holds runs `body`, jumps back, and continues. -/
  | loop_iter {c : Cond r} {body : Code B r} {x y z : Data r × ℕ} {m n : ℕ} :
      c.Holds x.1 → DrivenExec w ω body x y m → DrivenExec w ω (.loop c body) y z n →
      DrivenExec w ω (.loop c body) x z (m + n + 2)

end WordRAMCslib
