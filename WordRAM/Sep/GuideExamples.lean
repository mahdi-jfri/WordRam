module

public import WordRAM.Sep.Tactic
public import WordRAM.Sep.Entry
public import WordRAM.Std.ListFacts
public import WordRAM.Syntax
public import WordRAM.Module
public import WordRAM.CopyWords

/-!
# The examples of `GUIDE.md`

The code blocks of `GUIDE.md` are copied from this file, so that each of them compiles.

* The first block restates `copyWords_meetsContract` of `WordRAM/CopyWords.lean`, a theorem of
  the first layer.

The main example is a whole program, from the program text to a statement about `RunsTo`:

* `parity (a, n)` replaces each of the `n` words from `a` on by its lowest bit. `paritySpec` is
  its specification, and `parity_meets` proves it with the tactics of `WordRAM/Sep/Tactic.lean`.
* `mainBody` is the entry point. It calls `parity` on the input, by name, and returns the length
  of the input. `main_meets` proves that it meets `entrySpec`, the specification of a whole
  program (`WordRAM/Sep/Entry.lean`), in the program `prog` made by the linker.
* `prog_runsTo` is the statement about the model: on every input, `prog` halts with the lowest
  bit of each input word as its output, in at most `19 * n + 18` steps for `n` input words.
  `prog_runsTo_wordSize` states it at the word size `wordSize c input` of the model.

The bodies of `wram_def` are unfolded by `sep_enter`, so this file exposes its definitions.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace WordRAM.GuideExamples

/-! ### A theorem of the first layer -/

example {w : ℕ} {p : Program} {b : ℕ} (hp : p.HasAt b [copyWords]) :
    MeetsContract w p b (copyWordsContract w) :=
  copyWords_meetsContract hp

/-! ### A procedure, its specification and its proof -/

/-- Replace each of the `n` words from `a` on by its lowest bit, and return `n`. -/
wram_def parity (a, n) {
  for i in 0 .. n {
    mem[a + i] := mem[a + i] % 2
  }
  return n
}

/-- The named value is the list `xs` at `a`. The pre owns the list and holds `19 * n + 10`
credits, for `n` the length of `xs`. The post owns the list of the lowest bits. -/
def paritySpec : Spec (List ℕ) where
  pre xs args := ⨆ a, ⌜args = [a, xs.length]⌝ * Assn.list a xs * $ (19 * xs.length + 10)
  post xs args v := ⨆ a, ⌜args = [a, xs.length] ∧ v = xs.length⌝ *
    Assn.list a (xs.map (· % 2))

theorem parity_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 2 < 2 ^ w)
    (hp : p.procs[f]? = some parity) : Meets w p f paritySpec := by
  sep_enter xs
  -- After `i` turns the first `i` cells hold their lowest bits. The invariant keeps 10 credits
  -- for each turn left (the body) and 2 for the `return`.
  sep_for fun i => ⟨[a, xs.length, i], i ≤ xs.length, 10 * (xs.length - i) + 2,
    [Assn.list a ((xs.map (· % 2)).take i ++ xs.drop i)]⟩
  · sep_run
    rw [getElem_take_append_drop (by simpa using hhi) (by simp)]
    exact set_take_append_drop (by simpa using hhi) (by simp) (by simp)
  · sep_run

/-! ### The whole program, and the statement about the model -/

/-- The entry point: `parity (0, n)` on the input, then return `n`, the output length. -/
wram_def mainBody (par : ℕ) (n) {
  r := par(0, n)
  return n
}

/-- The module of the entry point. Its body names `parity` by the index function `idx`. -/
def mainMod : Module String := ⟨[("main", fun idx => mainBody (idx "parity"))]⟩

/-- The module of `parity`. -/
def parityMod : Module String := ⟨[("parity", fun _ => parity)]⟩

/-- The modules, in order. `"main"` comes first, so it is procedure `0`. -/
def mods : List (Module String) := [mainMod, parityMod]

/-- The linked program. -/
def prog : Program := link mods

/-- `"main"` is procedure `0`. -/
theorem prog_main : prog.procs[0]? = some (mainBody (linkIndex mods "parity")) :=
  (link_hasAt [] [parityMod] mainMod).head

/-- `parity` is at the index that the linker gave to its name. -/
theorem prog_parity : prog.procs[linkIndex mods "parity"]? = some parity :=
  (link_placed (nodup_of_check (by decide)) (by unfold mods; wram_module_mem) :
    parityMod.Placed prog (linkIndex mods)).get (List.mem_cons_self ..)

/-- What the output of the whole program is. -/
def Good (input out : List ℕ) : Prop := out = input.map (· % 2)

/-- Procedure `0` meets the specification of a whole program. -/
theorem main_meets {w : ℕ} (hw : 2 < 2 ^ w) :
    Meets w prog 0 (entrySpec w (fun input => 19 * input.length + 16) Good) := by
  have hpar := parity_meets hw prog_parity
  have hp := prog_main
  sep_enter input
  sep_run

/-- **The statement about the model.** On every input of words whose length is a word, `prog`
halts with the lowest bit of each input word as its output, in at most `19 * n + 18` steps. -/
theorem prog_runsTo {w : ℕ} (hw : 2 < 2 ^ w) {input : List ℕ} (hlen : input.length < 2 ^ w)
    (hwords : ∀ x ∈ input, x < 2 ^ w) (ω : ℕ → Bool) :
    ∃ cost, RunsTo w prog input ω (input.map (· % 2)) cost ∧
      cost ≤ 19 * input.length + 18 := by
  obtain ⟨out, cost, hrun, hgood, hcost⟩ :=
    runsTo_of_meets_entry (main_meets hw) hlen hwords ω
  rw [hgood] at hrun
  exact ⟨cost, hrun, by wr_omega⟩

/-- The same at the word size of the model, `wordSize c input`, for any constant `c ≥ 1`. -/
theorem prog_runsTo_wordSize {c : ℕ} (hc : 1 ≤ c) (input : List ℕ) (ω : ℕ → Bool) :
    ∃ cost, RunsTo (wordSize c input) prog input ω (input.map (· % 2)) cost ∧
      cost ≤ 19 * input.length + 18 := by
  have h2 : 2 < 2 ^ wordSize c input :=
    lt_of_le_of_lt (le_trans (by wr_omega) (Nat.le_self_pow (by wr_omega) _))
      (pow_lt_two_pow_wordSize hc input)
  exact prog_runsTo h2 (length_lt_two_pow_wordSize hc input)
    (fun _ hx => lt_two_pow_wordSize_of_mem hc hx) ω

end WordRAM.GuideExamples
