module

public import WordRAM.Module
public import WordRAM.CopyWords
public import WordRAM.Entry
public import WordRAM.Tactic

/-!
# Example: a program of three modules

The program writes its input twice. It has three modules, linked by name:

* `copyMod`: `"copy"`, the library procedure `copyWords`;
* `dupMod`: `"dup"`, with arguments `[a, len]`, copies the `len` words at `a` to `a + len`.
  It calls `"copy"` by name;
* `mainMod`: `"main"`, the entry point, calls `"dup"` on the input and returns `2 * len`.

Each module is proved for every program and index function that place it (`dup_meets`), and
the linker gives the placement in the linked program (`link_placed`). The whole program then
meets its statement (`prog_runsTo`), and it is deterministic (`prog_isDeterministic`).
-/

@[expose] public section

namespace WordRAM.ModuleExample

open WordRAM

/-- The module with the copy procedure. -/
def copyMod : Module String := ⟨[("copy", fun _ => copyWords)]⟩

/-- `dup(a, len)`: copy the `len` words at `a` to `a + len`, by a call to `copy`. -/
def dupBody (copy : ℕ) : Stmt :=
  .call 2 copy [.reg 0, .bin .add (.reg 0) (.reg 1), .reg 1] ;;
  .ret (.const 0)

/-- The module with `dup`, which imports `"copy"`. -/
def dupMod : Module String := ⟨[("dup", fun idx => dupBody (idx "copy"))]⟩

/-- The entry point: `dup(0, len)`, then return `len + len`. -/
def mainBody (dup : ℕ) : Stmt :=
  .call 1 dup [.const 0, .reg 0] ;;
  .ret (.bin .add (.reg 0) (.reg 0))

/-- The module with the entry point, which imports `"dup"`. -/
def mainMod : Module String := ⟨[("main", fun idx => mainBody (idx "dup"))]⟩

/-- The modules, in order. `"main"` comes first, so it is procedure `0`. -/
def mods : List (Module String) := [mainMod, dupMod, copyMod]

/-- The linked program. -/
def prog : Program := link mods

/-- What `dup` does. -/
def dupContract (w : ℕ) : Contract where
  pre args _ := ∃ a len, args = [a, len] ∧ 1 < 2 ^ w ∧ a + 2 * len ≤ 2 ^ w
  post args mem _ mem' := ∃ a len, args = [a, len] ∧
    (∀ i < len, mem' (a + len + i) = mem (a + i)) ∧
    (∀ x, x < a + len ∨ a + 2 * len ≤ x → mem' x = mem x)
  cost args _ := match args with
    | [_, len] => 17 * len + 20
    | _ => 0

/-- The module `dupMod` is correct in every program that places it and has `copy` at the index
of `"copy"`. -/
theorem dup_meets {w : ℕ} {p : Program} {idx : String → ℕ} (hp : dupMod.Placed p idx)
    (hcopy : MeetsContract w p (idx "copy") (copyWordsContract w)) :
    MeetsContract w p (idx "dup") (dupContract w) := by
  refine meetsContract_of_runs (hp.get (List.mem_cons_self ..))
    fun args mem pos ω hwords hpre => ?_
  rcases hpre with ⟨a, len, rfl, hw, hb⟩
  have ha : a < 2 ^ w := hwords a (by simp)
  have hal : a + len < 2 ^ w := by
    have := hwords len (by simp)
    omega
  refine runs_start_le ?_
  dsimp only [dupBody]
  refine runs_seq_call_le hcopy (by eval_expr) (by wram_words)
    ⟨a, a + len, len, rfl, hw, by omega, by omega, Or.inr le_rfl⟩ ?_
  rintro v mem' pos' ⟨src, dst, len', heq, -, hcopied, hframe⟩
  simp only [List.cons.injEq] at heq
  obtain ⟨h₁, h₂, h₃, -⟩ := heq
  subst h₁ h₂ h₃
  refine runs_ret_le (by eval_expr) ⟨a, len, rfl, hcopied, fun x hx => hframe x (by omega)⟩ ?_
  simp only [copyWordsContract, dupContract, startState]
  wram_cost

/-- `copyMod` meets the contract of `copyWords`, in every program that places it. -/
theorem copy_meets {w : ℕ} {p : Program} {idx : String → ℕ} (hp : copyMod.Placed p idx) :
    MeetsContract w p (idx "copy") (copyWordsContract w) :=
  copyWords_meetsContract (fun i hi => by
    simp only [List.length_singleton, Nat.lt_one_iff] at hi
    subst hi
    simpa using hp.get (List.mem_cons_self ..))

/-- The names of the linked program are distinct. -/
theorem mods_nodup : (linkNames mods).Nodup := nodup_of_check (by decide)

/-- Each module is placed in the linked program, by the general theorem `link_placed`. -/
theorem placed_dup : dupMod.Placed prog (linkIndex mods) :=
  link_placed mods_nodup (by unfold mods; wram_module_mem)

theorem placed_copy : copyMod.Placed prog (linkIndex mods) :=
  link_placed mods_nodup (by unfold mods; wram_module_mem)

/-- `"main"` is procedure `0`, from the offset of the first module. -/
theorem prog_entry : prog.procs[0]? = some (mainBody (linkIndex mods "dup")) :=
  (link_hasAt [] [dupMod, copyMod] mainMod).head

/-- The linked program writes its input twice, at a word size that holds twice its length. -/
theorem prog_runsTo {w : ℕ} (input : List ℕ) (ω : ℕ → Bool) (hw : 1 < 2 ^ w)
    (hlen : 2 * input.length < 2 ^ w) :
    ∃ cost, RunsTo w prog input ω (input ++ input) cost ∧
      cost ≤ 17 * input.length + 30 := by
  have hdup := dup_meets placed_dup (copy_meets placed_copy) (w := w)
  set len := input.length with hlen_def
  obtain ⟨o, st, c, hrun, ⟨hret, hout⟩, hc⟩ :
      ∃ o st c, Runs w prog ω (mainBody (linkIndex mods "dup"))
        (startState [len] (initMem input) 0) o st c ∧
        (o = .returned (len + len) ∧ ListAt st.mem 0 (input ++ input)) ∧
        0 + c ≤ 17 * len + 28 := by
    dsimp only [mainBody]
    refine runs_seq_call_le hdup (by eval_expr) (by wram_words)
      ⟨0, len, rfl, hw, by omega⟩ ?_
    rintro v mem' pos' ⟨a, len', heq, hcopied, hframe⟩
    simp only [List.cons.injEq] at heq
    obtain ⟨h₁, h₂, -⟩ := heq
    subst h₁ h₂
    refine runs_ret_le (by eval_expr) ⟨rfl, ?_⟩ ?_
    · rw [listAt_append]
      have hin := listAt_initMem input
      simp only [startState, Nat.zero_add] at hcopied hframe
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · show mem' (0 + i) = _
        rw [hframe _ (by omega)]
        exact hin i hi
      · show mem' (0 + input.length + i) = _
        rw [Nat.zero_add, hcopied i hi]
        simpa using hin i hi
    · simp only [dupContract, startState]
      wram_cost
  subst hret
  exact ⟨c + 2, runsTo_of_entry prog_entry (by omega) hrun (by simp; omega) hout, by omega⟩

/-- No module uses random bits, so the linked program is deterministic. -/
theorem prog_isDeterministic : prog.IsDeterministic := by
  have h₁ : mainMod.NoRand := by wram_no_rand
  have h₂ : dupMod.NoRand := by wram_no_rand
  have h₃ : copyMod.NoRand := by wram_no_rand
  unfold prog mods
  wram_no_rand

end WordRAM.ModuleExample
