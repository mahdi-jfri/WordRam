module

public import WordRAM.Logic
public import WordRAM.CopyWords

/-!
# Programs with named variables

Bodies written with `Stmt` name registers by numbers, which makes them hard to read and to
change. This file gives a surface syntax with named variables. It is only notation: the command
`wram_def` expands to a plain `Stmt` term, so `#print` shows the `Stmt`, and nothing new is
trusted.

```lean
wram_def fillZero' (a, len) {
  for i in 0 .. len {
    mem[a + i] := 0
  }
  return a + len
}
```

defines `fillZero' : Stmt` and `fillZero'.vars : List String`, here `["a", "len", "i"]`, the
name of each register in order.

* **Registers.** The parameters get registers `0, 1, …`, in the order of the list. Each other
  name that is assigned somewhere (by `:=`, as a `for` variable, or as the result of a call)
  gets the next register, in the order of first appearance in the text. A name that is never
  assigned and is not a parameter is a Lean term of type `ℕ`, such as a constant or the index
  of a procedure, and becomes `.const name`. `{t}` is any Lean term of type `ℕ`.
* **Statements.** `x := e`; `mem[e] := e`; `x := f(e, …)`, a call of the procedure with index
  `f` (a name or `{t}`), with its result in `x`; `x := rand()`, a random word; `if e { … }`,
  with an optional `else { … }`; `while e { … }`; `for i in lo .. hi { … }`, which is
  `forRange` of `WordRAM/Logic.lean`; `return e`; `skip`. Statements are separated by new lines
  or by `;`. A list of statements is a right-nested `Stmt.seq`, as `;;` is, and the empty list
  is `nop`.
* **Expressions.** Numerals, names, `{t}`, `mem[e]`, parentheses, and the operations of
  `BinOp`: `+ - * / % &&& ||| ^^^ <<< >>>`, `<`, `==`, with Lean's precedences. `a > b` is
  `b < a`.
* **Binders.** Lean binders may come before the parameters: `wram_def caller (f : ℕ) (x) { … }`
  defines `caller (f : ℕ) : Stmt`.

`fillZero'` and `copyWords'` at the end of the file are the bodies of `WordRAM/Logic.lean` (its
header) and `WordRAM/CopyWords.lean`, written in this syntax, and `rfl` proves that they are the
same `Stmt` terms.
-/

public section

namespace WordRAM

/-! ### Syntax -/

/-- Expressions of the surface syntax. -/
declare_syntax_cat wexpr
/-- Statements of the surface syntax. -/
declare_syntax_cat wstmt
/-- A block of statements in braces. -/
declare_syntax_cat wblock

syntax num : wexpr
syntax ident : wexpr
syntax "{" term "}" : wexpr
syntax "(" wexpr ")" : wexpr
syntax "mem[" wexpr "]" : wexpr
syntax ident noWs "(" wexpr,* ")" : wexpr
syntax "{" term "}" noWs "(" wexpr,* ")" : wexpr
syntax:75 wexpr:75 " <<< " wexpr:76 : wexpr
syntax:75 wexpr:75 " >>> " wexpr:76 : wexpr
syntax:70 wexpr:70 " * " wexpr:71 : wexpr
syntax:70 wexpr:70 " / " wexpr:71 : wexpr
syntax:70 wexpr:70 " % " wexpr:71 : wexpr
syntax:65 wexpr:65 " + " wexpr:66 : wexpr
syntax:65 wexpr:65 " - " wexpr:66 : wexpr
syntax:60 wexpr:60 " &&& " wexpr:61 : wexpr
syntax:58 wexpr:58 " ^^^ " wexpr:59 : wexpr
syntax:55 wexpr:55 " ||| " wexpr:56 : wexpr
syntax:50 wexpr:51 " < " wexpr:51 : wexpr
syntax:50 wexpr:51 " > " wexpr:51 : wexpr
syntax:50 wexpr:51 " == " wexpr:51 : wexpr

syntax "{" wstmt* "}" : wblock

syntax ident " := " wexpr : wstmt
syntax "mem[" wexpr "]" " := " wexpr : wstmt
syntax "if " wexpr wblock (" else " wblock)? : wstmt
syntax "while " wexpr wblock : wstmt
syntax "for " ident " in " wexpr " .. " wexpr wblock : wstmt
syntax "return " wexpr : wstmt
syntax "skip" : wstmt
syntax ";" : wstmt

/-- A Lean binder of `wram_def`, with a type: `(f : ℕ)` or `{f : ℕ}`. -/
declare_syntax_cat wbinder
syntax "(" ident+ " : " term ")" : wbinder
syntax "{" ident+ " : " term "}" : wbinder

/-- `wram_def name binders (params) { statements }` defines `name binders : Stmt`, the body
written with named variables, and `name.vars : List String`, the name of each register. -/
syntax (docComment)? "wram_def " ident (ppSpace atomic(wbinder))* " (" ident,* ")"
  wblock : command

/-! ### Expansion -/

namespace SyntaxImpl

open Lean

/-- The register of a name, if it is a variable. -/
meta def regOf (env : List (Name × Nat)) (n : Name) : Option Nat :=
  (env.find? (·.1 == n)).map (·.2)

/-- Add a name to the list of variables, if it is not there yet. -/
meta def addVar (vs : Array Name) (n : Name) : Array Name :=
  if vs.contains n then vs else vs.push n

mutual
/-- The names assigned in a statement, in order of first appearance. -/
meta partial def assignedStmt (vs : Array Name) (s : TSyntax `wstmt) : Array Name :=
  match s with
  | `(wstmt| $x:ident := $_:wexpr) => addVar vs x.getId
  | `(wstmt| if $_:wexpr $b:wblock $[else $c:wblock]?) =>
    let vs := assignedBlock vs b
    match c with
    | some c => assignedBlock vs c
    | none => vs
  | `(wstmt| while $_:wexpr $b:wblock) => assignedBlock vs b
  | `(wstmt| for $i:ident in $_:wexpr .. $_:wexpr $b:wblock) =>
    assignedBlock (addVar vs i.getId) b
  | _ => vs

/-- The names assigned in a block, in order of first appearance. -/
meta partial def assignedBlock (vs : Array Name) (b : TSyntax `wblock) : Array Name :=
  match b with
  | `(wblock| { $ss:wstmt* }) => ss.foldl assignedStmt vs
  | _ => vs
end

/-- A register number as a term. -/
meta def regLit (r : Nat) : Term := Syntax.mkNumLit (toString r)

mutual
/-- The `Expr` term of an expression. -/
meta partial def transExpr (env : List (Name × Nat)) (e : TSyntax `wexpr) : MacroM Term := do
  match e with
  | `(wexpr| $n:num) => `(WordRAM.Expr.const $n)
  | `(wexpr| $x:ident) =>
    match regOf env x.getId with
    | some r => `(WordRAM.Expr.reg $(regLit r))
    | none => `(WordRAM.Expr.const $x)
  | `(wexpr| {$t:term}) => `(WordRAM.Expr.const $t)
  | `(wexpr| ($e:wexpr)) => transExpr env e
  | `(wexpr| mem[$a:wexpr]) => do `(WordRAM.Expr.load $(← transExpr env a))
  | `(wexpr| $a:wexpr <<< $b:wexpr) => transBin env (mkIdent ``BinOp.shiftLeft) a b
  | `(wexpr| $a:wexpr >>> $b:wexpr) => transBin env (mkIdent ``BinOp.shiftRight) a b
  | `(wexpr| $a:wexpr * $b:wexpr) => transBin env (mkIdent ``BinOp.mul) a b
  | `(wexpr| $a:wexpr / $b:wexpr) => transBin env (mkIdent ``BinOp.div) a b
  | `(wexpr| $a:wexpr % $b:wexpr) => transBin env (mkIdent ``BinOp.mod) a b
  | `(wexpr| $a:wexpr + $b:wexpr) => transBin env (mkIdent ``BinOp.add) a b
  | `(wexpr| $a:wexpr - $b:wexpr) => transBin env (mkIdent ``BinOp.sub) a b
  | `(wexpr| $a:wexpr &&& $b:wexpr) => transBin env (mkIdent ``BinOp.and) a b
  | `(wexpr| $a:wexpr ^^^ $b:wexpr) => transBin env (mkIdent ``BinOp.xor) a b
  | `(wexpr| $a:wexpr ||| $b:wexpr) => transBin env (mkIdent ``BinOp.or) a b
  | `(wexpr| $a:wexpr < $b:wexpr) => transBin env (mkIdent ``BinOp.lt) a b
  | `(wexpr| $a:wexpr > $b:wexpr) => transBin env (mkIdent ``BinOp.lt) b a
  | `(wexpr| $a:wexpr == $b:wexpr) => transBin env (mkIdent ``BinOp.eq) a b
  | _ => Macro.throwErrorAt e "a call may only be the whole right side of an assignment"

/-- The `Expr` term of a binary operation. -/
meta partial def transBin (env : List (Name × Nat)) (op : Ident) (a b : TSyntax `wexpr) :
    MacroM Term := do
  `(WordRAM.Expr.bin $op $(← transExpr env a) $(← transExpr env b))
end

/-- The terms of a list of expressions. -/
meta def transArgs (env : List (Name × Nat)) (as : Array (TSyntax `wexpr)) :
    MacroM Term := do
  let ts ← as.mapM (transExpr env)
  `([$ts,*])

/-- The `Stmt` term of a call `x := f(args)`, with the index `f` as a term. -/
meta def transCall (env : List (Name × Nat)) (x : Ident) (f : Term)
    (as : Array (TSyntax `wexpr)) : MacroM Term := do
  let some r := regOf env x.getId | Macro.throwErrorAt x "not a variable"
  `(WordRAM.Stmt.call $(regLit r) $f $(← transArgs env as))

mutual
/-- The `Stmt` term of a statement, or `none` for an empty statement `;`. -/
meta partial def transStmt (env : List (Name × Nat)) (s : TSyntax `wstmt) :
    MacroM (Option Term) :=
  do match s with
  | `(wstmt| $x:ident := $f:ident($as:wexpr,*)) => do
    if f.getId == `rand && as.getElems.isEmpty then
      let some r := regOf env x.getId | Macro.throwErrorAt x "not a variable"
      return some (← `(WordRAM.Stmt.rand $(regLit r)))
    let fTerm : Term ← match regOf env f.getId with
      | some _ => Macro.throwErrorAt f "the index of a called procedure must not be a variable"
      | none => pure f
    return some (← transCall env x fTerm as.getElems)
  | `(wstmt| $x:ident := {$f:term}($as:wexpr,*)) => do
    return some (← transCall env x f as.getElems)
  | `(wstmt| $x:ident := $e:wexpr) => do
    let some r := regOf env x.getId | Macro.throwErrorAt x "not a variable"
    return some (← `(WordRAM.Stmt.assign $(regLit r) $(← transExpr env e)))
  | `(wstmt| mem[$a:wexpr] := $e:wexpr) => do
    return some (← `(WordRAM.Stmt.store $(← transExpr env a) $(← transExpr env e)))
  | `(wstmt| if $c:wexpr $b:wblock $[else $d:wblock]?) => do
    let t ← transBlock env b
    let f ← match d with
      | some d => transBlock env d
      | none => `(WordRAM.Stmt.nop)
    return some (← `(WordRAM.Stmt.cond $(← transExpr env c) $t $f))
  | `(wstmt| while $c:wexpr $b:wblock) => do
    return some (← `(WordRAM.Stmt.loop $(← transExpr env c) $(← transBlock env b)))
  | `(wstmt| for $i:ident in $lo:wexpr .. $hi:wexpr $b:wblock) => do
    let some r := regOf env i.getId | Macro.throwErrorAt i "not a variable"
    return some (← `(WordRAM.forRange $(regLit r) $(← transExpr env lo) $(← transExpr env hi)
      $(← transBlock env b)))
  | `(wstmt| return $e:wexpr) => do
    return some (← `(WordRAM.Stmt.ret $(← transExpr env e)))
  | `(wstmt| skip) => do return some (← `(WordRAM.Stmt.nop))
  | `(wstmt| ;) => return none
  | _ => Macro.throwErrorAt s "unknown statement"

/-- The `Stmt` term of a block: a right-nested sequence, or `nop` if it is empty. -/
meta partial def transBlock (env : List (Name × Nat)) (b : TSyntax `wblock) : MacroM Term := do
  match b with
  | `(wblock| { $ss:wstmt* }) => do
    let ts ← ss.filterMapM (transStmt env)
    match ts.back? with
    | none => `(WordRAM.Stmt.nop)
    | some last => ts.pop.foldrM (fun t acc => `(WordRAM.Stmt.seq $t $acc)) last
  | _ => Macro.throwErrorAt b "unknown block"
end

end SyntaxImpl

open Lean SyntaxImpl in
macro_rules
  | `($[$doc:docComment]? wram_def $n:ident $ws:wbinder* ($ps:ident,*) $b:wblock) => do
    let bs : Array (TSyntax ``Lean.Parser.Term.bracketedBinder) ← ws.mapM fun w =>
      match w with
      | `(wbinder| ($xs:ident* : $t:term)) => `(bracketedBinder| ($xs* : $t))
      | `(wbinder| {$xs:ident* : $t:term}) => `(bracketedBinder| {$xs* : $t})
      | _ => Macro.throwErrorAt w "unknown binder"
    let params := ps.getElems.map (·.getId)
    let vars := assignedBlock params b
    let env := vars.toList.zipIdx
    let body ← transBlock env b
    let names : Array Term := vars.map fun v => Syntax.mkStrLit v.toString
    let varsId := mkIdentFrom n (n.getId ++ `vars)
    let d₁ ← `($[$doc:docComment]? def $n $bs:bracketedBinder* : WordRAM.Stmt := $body)
    let d₂ ← `(/-- The names of the registers of the body, in order. -/
      def $varsId : List String := [$names,*])
    return mkNullNode #[d₁, d₂]

/-! ### Tests: two bodies of the library, written with names -/

namespace SyntaxTest

/-- The body of the example in the header of `WordRAM/Logic.lean`, as written there. -/
@[expose] def fillZero : Stmt :=
  forRange 2 (.const 0) (.reg 1)
    (.store (.bin .add (.reg 0) (.reg 2)) (.const 0)) ;;
  .ret (.bin .add (.reg 0) (.reg 1))

/-- `fillZero` with names: set the `len` cells at `a` to zero, and return `a + len`. -/
wram_def fillZero' (a, len) {
  for i in 0 .. len {
    mem[a + i] := 0
  }
  return a + len
}

example : fillZero' = fillZero := rfl
example : fillZero'.vars = ["a", "len", "i"] := rfl

/-- `copyWords` with names: copy the `len` words at `src` to `dst`, and return `0`. -/
wram_def copyWords' (src, dst, len) {
  for i in 0 .. len {
    mem[dst + i] := mem[src + i]
  }
  return 0
}

example : copyWords' = copyWords := rfl
example : copyWords'.vars = ["src", "dst", "len", "i"] := rfl

/-- A body with a Lean parameter, a call, a conditional, a loop and a random word. -/
wram_def caller (f : ℕ) (x) {
  y := f(x, x + 1)
  if y < 3 { z := rand() } else { z := mem[y] }
  while z > 0 { z := z - 1; y := y * 2 }
  return y
}

example (f : ℕ) : caller f =
    .seq (.call 1 f [.reg 0, .bin .add (.reg 0) (.const 1)])
      (.seq (.cond (.bin .lt (.reg 1) (.const 3)) (.rand 2) (.assign 2 (.load (.reg 1))))
        (.seq (.loop (.bin .lt (.const 0) (.reg 2))
            (.seq (.assign 2 (.bin .sub (.reg 2) (.const 1)))
              (.assign 1 (.bin .mul (.reg 1) (.const 2)))))
          (.ret (.reg 1)))) := rfl

example : caller.vars = ["x", "y", "z"] := rfl

/-- A body of a module: it calls a procedure by name, through the index function. -/
wram_def viaName (idx : String → ℕ) (a, len) {
  r := {idx "copy"}(a, a + len, len)
  return r
}

example (idx : String → ℕ) : viaName idx =
    .seq (.call 2 (idx "copy") [.reg 0, .bin .add (.reg 0) (.reg 1), .reg 1]) (.ret (.reg 2)) :=
  rfl

end SyntaxTest

end WordRAM
