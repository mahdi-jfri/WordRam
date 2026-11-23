module

public import WordRAM.Sep.Adequacy
public import WordRAM.Sep.Layout
public import WordRAM.Entry

/-!
# The entry theorem: from a specification of procedure `0` to `RunsTo`

A whole program starts with the input at address `0` and zero everywhere else, and calls
procedure `0` with the length of the input. `entrySpec` is the specification of procedure `0`
that matches this: it owns the input list at `0`, every other cell below `2 ^ w` (all zero), and
`T input` credits; at the end the output list is at `0`, the returned value is its length, and
it satisfies `Good input`. `runsTo_of_meets_entry` turns this into the statement of the model.
-/

@[expose] public section

open WordRAM.Sep

namespace WordRAM

/-- The specification of procedure `0` for a time bound `T` and a property `Good input out` of
the output. The named value is the input. -/
def entrySpec (w : ℕ) (T : List ℕ → ℕ) (Good : List ℕ → List ℕ → Prop) : Spec (List ℕ) where
  pre input args := ⌜args = [input.length]⌝ * $ (T input : ℤ) *
    (Assn.list 0 input * Assn.free input.length (2 ^ w - input.length))
  post input _ v := ⨆ out : List ℕ, ⌜v = out.length ∧ Good input out⌝ * Assn.list 0 out

/-- **The entry theorem.** If procedure `0` meets `entrySpec w T Good`, then on every input of
words whose length is a word, and for every sequence of random bits, the program halts with an
output that satisfies `Good`, in at most `T input + 2` steps. The `2` is the cost of the entry
call: one for its argument and one for the call. -/
theorem runsTo_of_meets_entry {w : ℕ} {p : Program} {T : List ℕ → ℕ}
    {Good : List ℕ → List ℕ → Prop} (hp : Meets w p 0 (entrySpec w T Good)) {input : List ℕ}
    (hlen : input.length < 2 ^ w) (hwords : ∀ x ∈ input, x < 2 ^ w) (ω : ℕ → Bool) :
    ∃ out cost, RunsTo w p input ω out cost ∧ Good input out ∧ cost ≤ T input + 2 := by
  obtain ⟨body, hproc, ht⟩ := hp
  -- The start memory holds the input and then zeros, up to `2 ^ w`.
  have hlist : ListAt (initMem input) 0 (input ++ List.replicate (2 ^ w - input.length) 0) :=
    listAt_append.mpr ⟨listAt_initMem input,
      (zeroFrom_initMem input).listAt_replicate (by omega)⟩
  obtain ⟨h, hl, hin, hok⟩ := Assn.exists_list_of_listAt (w := w) hlist (by simp; omega)
  rw [Assn.list_append, zero_add] at hl
  have hmem : ∀ a, initMem input a < 2 ^ w := by
    intro a
    simp only [initMem]
    rcases Nat.lt_or_ge a input.length with ha | ha
    · rw [List.getD_eq_getElem _ _ ha]; exact hwords _ (List.getElem_mem ha)
    · rw [List.getD_eq_default _ _ ha]; exact Nat.two_pow_pos w
  have hpre : (⌜argRegs [input.length] = argRegs [input.length]⌝ *
      (entrySpec w T Good).pre input [input.length]) h (T input) :=
    Assn.pure_mul_apply.mpr ⟨rfl, Assn.pure_credits_apply.mpr ⟨rfl, by rw [sub_self]; exact hl⟩⟩
  obtain ⟨o, st', k, h', hrun, ⟨c', hq⟩, hin', -, -, -, hk⟩ :=
    (ht input [input.length]).runs
      (fun _ _ => Assn.noDebt_iSup fun _ => (Assn.noDebt_pure _).mul (Assn.noDebt_list _ _))
      (st := startState [input.length] (initMem input) 0) hpre hin hok
      (wordsOk_startState (by simpa using hlen) hmem) ω
  -- Read the output off the post.
  obtain ⟨h₁, h₂, c₁, c₂, hd, rfl, -, hpost, -⟩ := hq
  obtain ⟨out, hout⟩ := (Assn.iSup_apply _ _ _).mp hpost
  obtain ⟨⟨hv, hgood⟩, hlo⟩ := Assn.pure_mul_apply.mp hout
  have hat : ListAt st'.mem 0 out := Assn.listAt_of_list hlo ((Heap.in_union hd).mp hin').1
  refine ⟨out, argsSize [.const input.length] + k + 1, ?_, hgood, ?_⟩
  · refine runsTo_iff_exists_runs.mpr ⟨.normal,
      { st' with regs := Function.update (fun _ => 0) 0 o.value },
      runs_call_iff.mpr ⟨[input.length], body, o, st', k, by simp [evalArgs, Expr.eval, hlen],
        hproc, hrun, rfl, rfl, rfl⟩, ?_⟩
    simp only [Function.update_self]
    refine List.ext_getElem (by simp [hv]) fun i hi _ => ?_
    simp only [List.getElem_map, List.getElem_range]
    simpa using hat i (by simp at hi; omega)
  · simp only [argsSize, Expr.size]
    omega

end WordRAM
