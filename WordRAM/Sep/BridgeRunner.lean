module

public import WordRAM.Sep.BridgeDS
public import WordRAM.Link
public import WordRAM.Entry

/-!
# `runner_spec` as a `Meets`

`runner Q c b` (`WordRAM/LinkDefs.lean`) runs a whole program `Q`, proved on its own at its own
word size `w' = wordSize c x`, inside a host program. `runner_spec` (`WordRAM/Link.lean`) states
what procedure `b` does, for one run of `Q`. Here it becomes a specification of the new logic,
`runnerSpec`, and `runner_meets` proves it.

Two changes of form are needed.
* `runner_spec` takes a run of `Q` for one sequence of random bits, `subBits w w' pos ω`, which
  depends on the host's bits. A triple is for every sequence of bits, with the credits fixed
  before. So the pre asks for a bound `T x` and a property `Good x` that hold for every
  sequence: `∀ ω', ∃ out cost, RunsTo w' Q x ω' out cost ∧ cost ≤ T x ∧ Good x out`.
* The cells after the output, up to `h + 1 + 2 ^ w'`, hold the working memory of `Q`. The post
  owns them as a block with any contents.

The proof uses the lemmas of the bridge from `heapContract` (`Assn.cells_mul_free_top`,
`heap_pre_core`, `heap_post_core`) directly, not the bridge itself: the post of a `heapContract`
cannot name the returned heap pointer, and `runner_spec` says that it is `h + 1 + 2 ^ w'`, which
the post needs to own the output as a list.
-/

@[expose] public section

open WordRAM.Sep

namespace WordRAM

/-- The output of a program that halts on an input of words is shorter than `2 ^ w`. -/
theorem RunsTo.length_lt {w : ℕ} {p : Program} {input : List ℕ} {ω : ℕ → Bool} {out : List ℕ}
    {cost : ℕ} (h : RunsTo w p input ω out cost) (hwords : ∀ y ∈ input, y < 2 ^ w) :
    out.length < 2 ^ w := by
  obtain ⟨o, st, hrun, rfl⟩ := runsTo_iff_exists_runs.mp h
  have hw : WordsOk w { mem := initMem input, regs := fun _ => 0, pos := 0 } := by
    refine ⟨fun _ => Nat.two_pow_pos w, fun a => ?_⟩
    simp only [initMem]
    rcases Nat.lt_or_ge a input.length with ha | ha
    · rw [List.getD_eq_getElem _ _ ha]; exact hwords _ (List.getElem_mem ha)
    · rw [List.getD_eq_default _ _ ha]; exact Nat.two_pow_pos w
  simpa using (Runs.wordsOk hrun hw).1.1 0

/-- The specification of `runner Q c b` at host word size `w`, for a time bound `T` and a
property `Good x out` of the output of `Q`. The named value `y` is the address `y.1` of the input,
the input `y.2.1`, and the heap pointer `y.2.2`. The pre owns the input and every free cell from
the heap pointer on. The post owns the input, the output as a length-prefixed list at the heap
pointer, the working cells of `Q` after it, and the free cells from the returned pointer on. -/
def runnerSpec (w c : ℕ) (Q : Program) (T : List ℕ → ℕ) (Good : List ℕ → List ℕ → Prop) :
    Spec (ℕ × List ℕ × ℕ) where
  pre y args := ⌜args = [y.1, y.2.1.length, y.2.2] ∧ y.1 + y.2.1.length ≤ y.2.2 ∧
      y.2.2 + 2 ^ (wordSize c y.2.1 + 1) + 2 ≤ 2 ^ w ∧
      ∀ ω' : ℕ → Bool, ∃ out cost, RunsTo (wordSize c y.2.1) Q y.2.1 ω' out cost ∧
        cost ≤ T y.2.1 ∧ Good y.2.1 out⌝ *
    $ ((runnerScale Q * (T y.2.1 + y.2.1.length + wordSize c y.2.1 + 1) : ℕ) : ℤ) *
    (Assn.list y.1 y.2.1 * Assn.free y.2.2 (2 ^ w - y.2.2))
  post y _ v := ⨆ out : List ℕ, ⌜v = y.2.2 + 1 + 2 ^ wordSize c y.2.1 ∧ Good y.2.1 out⌝ *
    (Assn.list y.1 y.2.1 * (Assn.seq y.2.2 out *
      Assn.block (y.2.2 + 1 + out.length) (2 ^ wordSize c y.2.1 - out.length)) *
      Assn.free v (2 ^ w - v))

/-- **`runner_spec` in the new logic.** With `1 ≤ c` (so that the input is made of words at the
word size of `Q`), procedure `b` meets `runnerSpec`. -/
theorem runner_meets {w : ℕ} {p : Program} {Q : Program} {c b : ℕ} {T : List ℕ → ℕ}
    {Good : List ℕ → List ℕ → Prop} (hc : 1 ≤ c) (hp : p.HasAt b (runner Q c b)) :
    Meets w p b (runnerSpec w c Q T Good) := by
  refine ⟨_, hp.head, fun ⟨a, x, h⟩ args => ?_⟩
  intro st ω hh hf cr hpre hd hin hok hw
  obtain ⟨hρ, hpre⟩ := Assn.pure_mul_apply.mp hpre
  obtain ⟨⟨hargs, hpos, hbud, hgood⟩, hx⟩ := Assn.pure_credits_apply.mp hpre
  dsimp only at hargs hpos hbud hgood hx
  subst hargs
  set w' := wordSize c x with hw'
  rw [Assn.list_eq_cells] at hx
  have hpow : 1 ≤ 2 ^ w' := Nat.one_le_two_pow
  have hpow' : 2 ^ (w' + 1) = 2 * 2 ^ w' := by rw [Nat.pow_succ]; ring
  have hH : h ≤ 2 ^ w := by omega
  obtain ⟨hc0, hbelow, rfl⟩ := Assn.cells_mul_free_top hH hx hok
  obtain ⟨hagree, hzero⟩ := heap_pre_core hH hbelow hin
  set st₀ := st.withHigh w fun _ => 0 with hst₀
  have hst : ∀ y < 2 ^ w, st₀.mem y = st.mem y := fun y hy =>
    show memMix w st.mem (fun _ => 0) y = st.mem y from memMix_of_lt hy
  have hlist : ListAt st₀.mem a x := fun i hi => by
    rw [hagree (a + i) (by simp; omega)]
    simp [hi]
  -- A run of `Q` for the bits that the host gives it.
  obtain ⟨out, cost, hrunQ, hcost, hG⟩ := hgood (subBits w w' st.pos ω)
  have hout : out.length < 2 ^ w' :=
    hrunQ.length_lt fun y hy => lt_two_pow_wordSize_of_mem hc hy
  obtain ⟨body, o, st₁, k, hproc, hrun, hv, hlen, houtAt, hlow, hz, hk⟩ :=
    runner_spec (pos := st.pos) (ω := ω) (mem := st₀.mem) hp hpos rfl hlist hzero hbud hrunQ
  rw [← hw'] at hv hz hk
  rw [hp.head] at hproc
  cases hproc
  rw [show startState [a, x.length, h] st₀.mem st.pos = st₀ from
    (eq_startState_of_regs (st := st₀) hρ).symm] at hrun
  have hrun' := Runs.of_withHigh_zero hrun hw
  obtain ⟨hcells, hdisj', hin'⟩ := heap_post_core (F := ∅) (F' := ∅)
    (E := Set.Ico a (a + x.length)) (m₀ := fun y => x.getD (y - a) 0) (st := st) (st₁ := st₁)
    (H := h) (v := o.value) (by simpa using hbelow) (Set.empty_disjoint _) hH
    (by simpa using Heap.disjoint_restrict_left.mp hd) ((Heap.in_union hd).mp hin).2
    (fun y hy => by
      rw [← hst y (by have := hbelow y hy; omega)]
      simpa [hbelow y hy] using hagree y hy)
    (by omega) (by omega) (hv ▸ hz) (fun y hy _ => by rw [hlow y hy, hst y (by omega)])
    (fun y hy => absurd hy (Set.notMem_empty y))
  simp only [Set.empty_union, Set.sdiff_empty, Assn.cells_empty, one_mul] at hcells hdisj' hin'
  refine ⟨o, st₁.withHigh w st.mem, k, _, cr - k, hrun', ?_, hdisj', hin',
    Heap.addrOk_restrict.mpr (Heap.addrOk_restrict.mp hok), ?_⟩
  rotate_left
  · have : k ≤ runnerScale Q * (T x + x.length + w' + 1) :=
      le_trans hk (Nat.mul_le_mul_left _ (by omega))
    omega
  refine Assn.mul_gc_of_le (c := 0) ((Assn.iSup_apply _ _ _).mpr ⟨out, ?_⟩) ?_
  · refine Assn.pure_mul_apply.mpr ⟨⟨hv, hG⟩, ?_⟩
    rw [← Assn.list_eq_cells] at hcells
    -- The new cells: the output, as a length-prefixed list, and the working cells of `Q`.
    have hnew : Assn.cells (Set.Ico h o.value) st₁.mem ≤
        Assn.seq h out * Assn.block (h + 1 + out.length) (2 ^ w' - out.length) := by
      rw [hv]
      exact Assn.cells_Ico_le_seq_block hlen houtAt hout.le
    have key : Assn.cells (Set.Ico h o.value) st₁.mem * Assn.list a x *
        Assn.free o.value (2 ^ w - o.value) ≤
        Assn.list a x * (Assn.seq h out * Assn.block (h + 1 + out.length) (2 ^ w' - out.length)) *
          Assn.free o.value (2 ^ w - o.value) := by
      rw [mul_comm (Assn.cells _ _) (Assn.list a x)]
      exact Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl hnew) le_rfl
    exact key _ _ hcells
  · have : k ≤ runnerScale Q * (T x + x.length + w' + 1) :=
      le_trans hk (Nat.mul_le_mul_left _ (by omega))
    omega

end WordRAM
