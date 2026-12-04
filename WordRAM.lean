module

-- The model: syntax, semantics, cost and random bits.
public import WordRAM.Model

-- Contracts of procedures, execution lemmas and the program logic.
public import WordRAM.Contract
public import WordRAM.Exec
public import WordRAM.Expr
public import WordRAM.Memory
public import WordRAM.Logic
public import WordRAM.Layout
public import WordRAM.CopyWords
public import WordRAM.Entry
public import WordRAM.Tactic

-- Data structures: procedures that keep a state in memory between calls.
public import WordRAM.DataStructure

-- Running a whole program inside another one.
public import WordRAM.LinkDefs
public import WordRAM.Link

-- Probability over the random bits.
public import WordRAM.Coins
public import WordRAM.CoinsFresh
public import WordRAM.ProbRuns
public import WordRAM.Prob
public import WordRAM.ProbBridge

-- Tools: modules and linking, cost classes, program syntax, word-size bounds.
public import WordRAM.Module
public import WordRAM.ModuleExample
public import WordRAM.Cost.Dominated
public import WordRAM.Syntax
public import WordRAM.Fit

-- Oracle operational semantics and measurability.
public import WordRAM.Oracle
public import WordRAM.OracleExec
public import WordRAM.OracleProb

-- The second layer: a separation logic with time credits.
public import WordRAM.Sep.Heap
public import WordRAM.Sep.Assn
public import WordRAM.Sep.Tri
public import WordRAM.Sep.Eval
public import WordRAM.Sep.Rules
public import WordRAM.Sep.Spec
public import WordRAM.Sep.Adequacy
public import WordRAM.Sep.Layout
public import WordRAM.Sep.Entry
public import WordRAM.Sep.Examples

-- The second layer: general layouts, bridges from the first layer, costs up to a constant.
public import WordRAM.Sep.Layouts
public import WordRAM.Sep.Record
public import WordRAM.Sep.LayoutsExamples
public import WordRAM.Sep.Bridge
public import WordRAM.Sep.BridgeExamples
public import WordRAM.Sep.HighMem
public import WordRAM.Sep.BridgeHeap
public import WordRAM.Sep.BridgeDS
public import WordRAM.Sep.BridgeRunner
public import WordRAM.Sep.CostSpec
public import WordRAM.Sep.CostSpecExamples
public import WordRAM.Sep.Prob
public import WordRAM.Sep.ProbLoop
public import WordRAM.Sep.ProbSpec
public import WordRAM.Sep.ProbExamples

-- Oracle procedures in the second layer (separation logic, probability, symbolic executor).
public import WordRAM.Sep.OracleTri
public import WordRAM.Sep.OracleSpec
public import WordRAM.Sep.OracleExec
public import WordRAM.Sep.OracleExecLoop
public import WordRAM.Sep.OracleProb
public import WordRAM.Sep.OracleProbLoop
public import WordRAM.Sep.OracleProbSpec

-- The symbolic executor of the second layer.
public import WordRAM.Sep.ExecAttr
public import WordRAM.Sep.Exec
public import WordRAM.Sep.ExecLoop
public import WordRAM.Sep.ExecLoopAny
public import WordRAM.Sep.EntailRules
public import WordRAM.Sep.TacticBase
public import WordRAM.Sep.Entail
public import WordRAM.Sep.TacticStep
public import WordRAM.Sep.TacticName
public import WordRAM.Sep.TacticRun
public import WordRAM.Sep.TacticApply
public import WordRAM.Sep.Tactic
public import WordRAM.Sep.ExecTests
public import WordRAM.Sep.ExecTests2
public import WordRAM.Sep.ExecTests5
public import WordRAM.Sep.GuideExamples
public import WordRAM.Sep.OracleExamples

-- The standard library: procedures on arrays.
public import WordRAM.Std.ListFacts
public import WordRAM.Std.Array
public import WordRAM.Std.Search
public import WordRAM.Std.Bits
public import WordRAM.Std.Sort
public import WordRAM.Std.SortRec
-- The standard library: stacks and queues, union-find, graphs, long numbers.
public import WordRAM.Std.Stack
public import WordRAM.Std.UnionFind
public import WordRAM.Std.Adjacency
public import WordRAM.Std.Bfs
public import WordRAM.Std.Limbs
public import WordRAM.Std.ExecTests4
public import WordRAM.Std.LimbsMul
-- Programs with wide words on the machine with narrow words.
public import WordRAM.Wide.Trie
public import WordRAM.Wide.Pos
public import WordRAM.Wide.Prob
public import WordRAM.Wide.WordSize
public import WordRAM.Wide.Frame
public import WordRAM.Wide.Compile
public import WordRAM.Wide.SimulateExpr
public import WordRAM.Wide.SimulateRand
public import WordRAM.Wide.SimulateStmt
public import WordRAM.Wide.SimulateCall
public import WordRAM.Wide.SimulateMain
public import WordRAM.Wide.SimulateCallStmt
public import WordRAM.Wide.EntryProcs
public import WordRAM.Wide.Theorem
public import WordRAM.Wide.Ops
public import WordRAM.Wide.Link
public import WordRAM.Wide.Main
public import WordRAM.Wide.Example

-- The standard library: bitwise operations, shifts and division of long numbers.
public import WordRAM.Std.LimbsBits
public import WordRAM.Std.LimbsShift
public import WordRAM.Std.LimbsDiv

-- Space: the linear word size, programs without recursion, and the compiler of guarded recursion.
public import WordRAM.Space
public import WordRAM.Derec.WordSize
public import WordRAM.Derec.Depth
public import WordRAM.Derec.Guard
public import WordRAM.Derec.Compile
public import WordRAM.Derec.SimBase
public import WordRAM.Derec.SimInstr
public import WordRAM.Derec.SimExec
public import WordRAM.Derec.Simulate
public import WordRAM.Derec.Main
public import WordRAM.Derec.Examples

/-!
# WordRAM

The root file: it imports every file of the library, so `import WordRAM` gives all of it.

* The model is `WordRAM/Model.lean`, the only file a reader has to trust. A statement in linear
  space also uses the two definitions of `WordRAM/Space.lean`.
* The first layer (`Contract`, `Logic`, `Tactic`, `DataStructure`, `Link`, `Prob…`) proves
  procedures with contracts and Hoare triples with cost bounds.
* The tools (`Module`, `Cost/Dominated`, `Syntax`, `Fit`) give modules and linking, costs up to
  a constant, programs with named variables, and word-size bounds.
* The second layer (`WordRAM/Sep/`) is a separation logic with time credits and a symbolic
  executor. Its guide is the header of `WordRAM/Sep/Tactic.lean`, and its examples are in
  `WordRAM/Sep/GuideExamples.lean`.
* `WordRAM/Std/` is a standard library of procedures proved with the second layer, and
  `WordRAM/Wide/` a compiler from programs with wide words to programs with narrow words.
* `WordRAM/Derec/` is a compiler from programs with recursion to programs without recursion, for
  statements in linear space.
* `WordRAM/Oracle*.lean` and `WordRAM/Sep/Oracle*.lean` add oracle procedures (abstract external
  state threaded beside `State`) to the operational semantics, separation logic, probability
  triples, and symbolic executor, without changing `WordRAM/Model.lean`.

`README.md` lists the parts, and `GUIDE.md` explains how to use each.
-/
