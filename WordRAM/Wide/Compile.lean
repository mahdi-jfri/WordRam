module

public import WordRAM.Wide.Frame
public import WordRAM.LinkDefs

/-!
# The compiler

`Cfg` holds the sizes and the indices of the host procedures that the compiled code calls. The
compiler is a Lean function on `Stmt`: `Cfg.expr`, `Cfg.stmt` and `Cfg.proc`.

**Sizes.** A wide value has `L` limbs of `h` bits. A guest word has `D` limbs, the last one of
`top` bits, so `w' = (D - 1) * h + top`; `D` is also the depth of the trie, since the key of a
cell is its guest address. A frame has `N` slots: slot `i < R` is guest register `i`, slot `R`
holds the value of the expression being computed (and the returned value), and the slots from
`R + 1` on are temporaries.

**Host registers** of a compiled procedure: `0` the frame `F`, `1` the heap pointer `hp`, `2` the
root of the trie, `3` the result of a call to a host procedure, `4` the frame of a callee, `5` a
random word. A compiled procedure takes `[F, hp, root]` and returns the new `hp`.

**Expressions.** `expr dst tmp e` puts the value of `e` into slot `dst`, with temporaries from
slot `tmp` on. A constant is `L` stores of its limbs; a register is a copy of its slot; a load
reads the trie at the first `D` limbs of the address; an operation computes its operands into
`tmp` and `tmp + 1` and calls the procedure of the operation, which may use slots `tmp + 2` and
`tmp + 3` as scratch.

**Statements.** An assignment computes into slot `R` and copies; a store computes the address and
the value into slots `R` and `R + 1` and writes the trie; `rand` reads `D` host words and keeps
the low bits of each; a test computes into slot `R` and calls the test procedure; a call takes a
new frame from the heap, puts the arguments in its slots, calls the compiled callee and copies
slot `R` of the callee's frame back; `ret` computes into slot `R` and returns `hp`.

**Arithmetic.** The procedures of the operations and of the test are parameters; their
specifications are `wideOpSpec` and `wideTestSpec`.
-/

@[expose] public section

open WordRAM.Sep

namespace WordRAM.Wide

/-! ### The arithmetic that the compiled code calls -/

/-- The procedure of operation `op` writes `op.eval x y` over the slot at `pc`, from the wide
values `x` at `pa` and `y` at `pb`. It is asked only when the result fits in `L` limbs. It may
use the `2 L` cells at `ps` as scratch, and leaves them zero. -/
def wideOpSpec (L h : ℕ) (op : BinOp) : Spec (ℕ × ℕ × ℕ × List ℕ × List ℕ) where
  pre := fun (x, y, z, s₁, s₂) args => ⨆ (pa : ℕ) (pb : ℕ) (pc : ℕ) (ps : ℕ),
    ⌜args = [pa, pb, pc, ps, L, h] ∧ s₁.length = L ∧ s₂.length = L ∧
    x < 2 ^ (h * L) ∧ y < 2 ^ (h * L) ∧ op.eval x y < 2 ^ (h * L)⌝ *
    Assn.list pa (limbsOf L h x) * Assn.list pb (limbsOf L h y) * Assn.list pc (limbsOf L h z) *
    Assn.list ps s₁ * Assn.list (ps + L) s₂
  post := fun (x, y, _, _, _) args _ => ⨆ (pa : ℕ) (pb : ℕ) (pc : ℕ) (ps : ℕ),
    ⌜args = [pa, pb, pc, ps, L, h]⌝ *
    Assn.list pa (limbsOf L h x) * Assn.list pb (limbsOf L h y) *
    Assn.list pc (limbsOf L h (op.eval x y)) * Assn.list ps (List.replicate L 0) *
    Assn.list (ps + L) (List.replicate L 0)

/-- The test procedure returns `0` exactly when the wide value at `pa` is `0`. -/
def wideTestSpec (L h : ℕ) : Spec ℕ where
  pre := fun x args => ⨆ pa : ℕ, ⌜args = [pa, L, h] ∧ x < 2 ^ (h * L)⌝ *
    Assn.list pa (limbsOf L h x)
  post := fun x args v => ⨆ pa : ℕ, ⌜args = [pa, L, h] ∧ (v = 0 ↔ x = 0)⌝ *
    Assn.list pa (limbsOf L h x)

/-! ### The configuration -/

/-- The sizes of the compiled code, and the indices of the host procedures it calls. -/
structure Cfg where
  L : ℕ
  h : ℕ
  D : ℕ
  top : ℕ
  R : ℕ
  N : ℕ
  cp : ℕ
  fl : ℕ
  rd : ℕ
  wr : ℕ
  test : ℕ
  ops : BinOp → ℕ
  base : ℕ

namespace Cfg

variable (c : Cfg)

/-- The address of slot `s` of the frame in register `fr`. -/
def slot (fr s : ℕ) : Expr := .bin .add (.reg fr) (.const (s * c.L))

/-- Copy slot `s` of the frame in register `fr` to slot `s'` of the frame in register `fr'`. -/
def copyS (fr s fr' s' : ℕ) : Stmt := .call 3 c.cp [c.slot fr s, c.slot fr' s', .const c.L]

/-- The code of an expression: its value into slot `dst`, with temporaries from `tmp` on. -/
def expr : ℕ → ℕ → Expr → Stmt
  | dst, _, .const k => storesAt c.L dst 0 (limbsOf c.L c.h k)
  | dst, _, .reg r => c.copyS 0 r 0 dst
  | dst, tmp, .load a => .seq (expr tmp (tmp + 1) a)
      (.call 3 c.rd [.reg 2, .const c.D, c.slot 0 tmp, c.slot 0 dst])
  | dst, tmp, .bin op a b => .seq (expr tmp (tmp + 1) a) (.seq (expr (tmp + 1) (tmp + 2) b)
      (.call 3 (c.ops op) [c.slot 0 tmp, c.slot 0 (tmp + 1), c.slot 0 dst, c.slot 0 (tmp + 2),
        .const c.L, .const c.h]))

/-- The number of bits of limb `j` of a guest word. -/
def bits (j : ℕ) : ℕ := if j + 1 = c.D then c.top else c.h

/-- Limbs `j, …, j + n - 1` of slot `r` from random host words. -/
def randFrom (r : ℕ) : ℕ → ℕ → Stmt
  | _, 0 => .nop
  | j, n + 1 => .seq (.seq (.rand 5)
      (.store (.bin .add (.reg 0) (.const (r * c.L + j)))
        (.bin .mod (.reg 5) (.const (2 ^ c.bits j)))))
      (randFrom r (j + 1) n)

/-- A random guest word into slot `r`: `D` limbs from host words, then zeros. -/
def randCode (r : ℕ) : Stmt :=
  .seq (c.randFrom r 0 c.D) (storesAt c.L r c.D (List.replicate (c.L - c.D) 0))

/-- The test of `e`: its value into slot `R`, and register `3` nonzero exactly when it is. -/
def testE (e : Expr) : Stmt :=
  .seq (c.expr c.R (c.R + 1) e) (.call 3 c.test [c.slot 0 c.R, .const c.L, .const c.h])

/-- The arguments of a call into the slots `i, i + 1, …` of the frame in register `4`. -/
def argsCode : ℕ → List Expr → Stmt
  | _, [] => .nop
  | i, a :: as => .seq (.seq (c.expr c.R (c.R + 1) a) (c.copyS 0 c.R 4 i)) (argsCode (i + 1) as)

/-- The code of a statement. -/
def stmt : Stmt → Stmt
  | .nop => .nop
  | .assign r e => .seq (c.expr c.R (c.R + 1) e) (c.copyS 0 c.R 0 r)
  | .store a e => .seq (c.expr c.R (c.R + 2) a) (.seq (c.expr (c.R + 1) (c.R + 2) e)
      (.call 1 c.wr [.reg 2, .const c.D, c.slot 0 c.R, c.slot 0 (c.R + 1), .reg 1]))
  | .rand r => c.randCode r
  | .seq s t => .seq (stmt s) (stmt t)
  | .cond e s t => .seq (c.testE e) (.cond (.reg 3) (stmt s) (stmt t))
  | .loop e b => .seq (c.testE e) (.loop (.reg 3) (.seq (stmt b) (c.testE e)))
  | .call r f args => .seq (.assign 4 (.reg 1))
      (.seq (.assign 1 (.bin .add (.reg 1) (.const (c.N * c.L))))
      (.seq (c.argsCode 0 args)
      (.seq (.call 1 (c.base + f) [.reg 4, .reg 1, .reg 2]) (c.copyS 4 c.R 0 r))))
  | .ret e => .seq (c.expr c.R (c.R + 1) e) (.ret (.reg 1))

/-- The code of a procedure: the body, then `0` into slot `R` (the value of a normal end), and
the heap pointer is returned. -/
def proc (body : Stmt) : Stmt :=
  .seq (c.stmt body) (.seq (.call 3 c.fl [c.slot 0 c.R, .const c.L, .const 0]) (.ret (.reg 1)))

end Cfg

/-! ### Frame sizes -/

/-- The number of temporaries above `tmp` that `Cfg.expr dst tmp e` uses. -/
def exprDepth : Expr → ℕ
  | .const _ => 0
  | .reg _ => 0
  | .load a => exprDepth a + 1
  | .bin _ a b => max (max (exprDepth a + 1) (exprDepth b + 2)) 4

/-- The largest depth of the expressions of a list. -/
def argsDepth : List Expr → ℕ
  | [] => 0
  | e :: es => max (exprDepth e) (argsDepth es)

/-- The largest depth of the expressions of a statement. -/
def stmtDepth : Stmt → ℕ
  | .nop => 0
  | .assign _ e => exprDepth e
  | .store a e => max (exprDepth a) (exprDepth e)
  | .rand _ => 0
  | .seq s t => max (stmtDepth s) (stmtDepth t)
  | .cond e s t => max (exprDepth e) (max (stmtDepth s) (stmtDepth t))
  | .loop e b => max (exprDepth e) (stmtDepth b)
  | .call _ _ args => argsDepth args
  | .ret e => exprDepth e

/-- The largest depth of the expressions of a program. -/
def Program.depth (Q : Program) : ℕ := Q.procs.foldr (fun s acc => max (stmtDepth s) acc) 0

/-! ### The random bits of the guest -/

/-- The host bit that gives guest bit `i`: guest word `k` is made of the host words
`k * D, …, k * D + D - 1`, and its limb `j` is the low bits of host word `k * D + j`. -/
def wideBit (w w' h D i : ℕ) : ℕ := (i / w') * (D * w) + ((i % w') / h) * w + (i % w') % h

/-- The random bits of the guest, read off the bits `ω` of the host. -/
def wideBits (w w' h D : ℕ) (ω : ℕ → Bool) : ℕ → Bool := fun i => ω (wideBit w w' h D i)

end WordRAM.Wide
