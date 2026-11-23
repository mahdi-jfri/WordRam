module

public import WordRAM.Sep.Layouts
public import WordRAM.Sep.Adequacy

/-!
# Bridges from the first layer to the separation logic

Large developments have procedures proved with `MeetsContract`. This file lets a proof in the new
logic call them. `Meets.meetsContract` (`WordRAM/Sep/Adequacy.lean`) goes the other way.

* `MeetsContract.meets`: a contract that is *local* to a set of cells `D args`
  (`Contract.LocalTo`: its pre and its cost read only those cells, and its post keeps every other
  cell) gives `Meets` for the specification `C.specOn D`. Its pre owns the cells of `D args` with
  the contents of a named memory `m₀`, and the cost of `C` as credits.
* `Meets.weaken`: change the specification, and the type of its named values. The entailment may
  use that the arguments are words and the owned addresses are words.
* The bridge for `heapContract`, whose new cells come from `Assn.free` at the heap pointer, is in
  `WordRAM/Sep/BridgeHeap.lean`.
-/

@[expose] public section

open WordRAM.Sep

namespace WordRAM

/-! ### Two facts about the start of a body -/

/-- The arguments of a procedure whose start registers are words are words. -/
theorem args_lt_of_argRegs {w : ℕ} {args : List ℕ} (h : ∀ r, argRegs args r < 2 ^ w) :
    ∀ a ∈ args, a < 2 ^ w := by
  intro a ha
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  have := h i
  rwa [argRegs, List.getD_eq_getElem _ _ hi] at this

/-- A state with the start registers of `args` is the start state of `args`. -/
theorem eq_startState_of_regs {st : State} {args : List ℕ} (h : st.regs = argRegs args) :
    st = startState args st.mem st.pos := by
  cases st; cases h; rfl

/-! ### Weakening a specification -/

universe u v

/-- **Weakening.** A procedure that meets `S` meets `S'` when every pre of `S'` is a pre of `S`
for some named value, whose post gives the post of `S'`. The entailment may use that the
arguments are words and that the owned addresses are words. -/
theorem Meets.weaken {α : Type u} {β : Type v} {w : ℕ} {p : Program} {f : ℕ} {S : Spec α}
    {S' : Spec β} (hS : Meets w p f S)
    (H : ∀ y args, (∀ a ∈ args, a < 2 ^ w) → ∀ h c, h.AddrOk w → S'.pre y args h c →
      ∃ x, S.pre x args h c ∧ ∀ v, S.post x args v ≤ S'.post y args v * Assn.gc) :
    Meets w p f S' := by
  obtain ⟨body, hproc, ht⟩ := hS
  refine ⟨body, hproc, fun y args => ?_⟩
  intro st ω h hf c hpre hd hin hok hw
  obtain ⟨hρ, hpre⟩ := Assn.pure_mul_apply.mp hpre
  obtain ⟨x, hx, hpost⟩ :=
    H y args (args_lt_of_argRegs (hρ ▸ hw.1)) h c hok hpre
  obtain ⟨o, st', k, h', c', hrun, hq, rest⟩ :=
    ht x args st ω h hf c (Assn.pure_mul_apply.mpr ⟨hρ, hx⟩) hd hin hok hw
  refine ⟨o, st', k, h', c', hrun, ?_, rest⟩
  rw [← Assn.mul_gc_mul_gc]
  exact Assn.mul_le_mul_of_le (hpost _) le_rfl _ _ hq

/-! ### Contracts local to a set of cells -/

/-- The contract `C` is local to the cells `D args`: its pre and its cost read only these cells,
and its post keeps every other cell. -/
structure Contract.LocalTo (C : Contract) (D : List ℕ → Set ℕ) : Prop where
  pre : ∀ args (m m' : ℕ → ℕ), (∀ a ∈ D args, m' a = m a) → C.pre args m → C.pre args m'
  cost : ∀ args (m m' : ℕ → ℕ), (∀ a ∈ D args, m' a = m a) → C.pre args m →
    C.cost args m' ≤ C.cost args m
  frame : ∀ args (m : ℕ → ℕ) v (m' : ℕ → ℕ), C.pre args m → C.post args m v m' →
    ∀ a ∉ D args, m' a = m a

/-- The specification of a contract local to the cells `D args`. The named value is a memory
`m₀`, of which only the cells of `D args` count. The pre owns these cells, with the contents of
`m₀`, and the cost as credits. The post owns the same cells, with contents `m₁`, where the post of
`C` holds from a memory `m` that agrees with `m₀` on `D args`. -/
def Contract.specOn (C : Contract) (D : List ℕ → Set ℕ) : Spec (ℕ → ℕ) where
  pre m₀ args := ⌜C.pre args m₀⌝ * $ (C.cost args m₀ : ℤ) * Assn.cells (D args) m₀
  post m₀ args v := ⨆ m₁ : ℕ → ℕ,
    ⌜∃ m : ℕ → ℕ, (∀ a ∈ D args, m a = m₀ a) ∧ C.pre args m ∧ C.post args m v m₁⌝ *
      Assn.cells (D args) m₁

/-- Owning a heap with a post and no credits, the leftover credits go to the garbage. -/
theorem Assn.mul_gc_of_nonneg {P : Assn} {h : Heap} {c : ℤ} (hP : P h 0) (hc : 0 ≤ c) :
    (P * Assn.gc) h c := by
  have := Assn.mul_intro (P := P) (Q := Assn.gc) (Heap.disjoint_empty_right h) hP hc
  rwa [Heap.union_empty, zero_add] at this

/-- **Bridge from `MeetsContract`.** A procedure that meets a contract local to the cells
`D args` meets the specification `C.specOn D`. The body must exist: `MeetsContract` does not say
so when the pre of `C` never holds. -/
theorem MeetsContract.meets {w : ℕ} {p : Program} {f : ℕ} {C : Contract} {D : List ℕ → Set ℕ}
    {body : Stmt} (hC : MeetsContract w p f C) (hL : C.LocalTo D)
    (hproc : p.procs[f]? = some body) : Meets w p f (C.specOn D) := by
  refine ⟨body, hproc, fun m₀ args => ?_⟩
  intro st ω h hf c hpre hd hin hok hw
  obtain ⟨hρ, hpre⟩ := Assn.pure_mul_apply.mp hpre
  obtain ⟨hC₀, rfl, hc⟩ := Assn.pure_credits_apply.mp hpre
  have hD := Heap.disjoint_restrict_left.mp hd
  have hagree : ∀ a ∈ D args, st.mem a = m₀ a := Heap.in_restrict.mp hin.of_union_left
  have hpre' := hL.pre args m₀ st.mem hagree hC₀
  have hcost := hL.cost args m₀ st.mem hagree hC₀
  obtain ⟨body', hproc', o, st', k, hrun, hpost, hk⟩ :=
    hC args st.mem st.pos ω (args_lt_of_argRegs (hρ ▸ hw.1)) hpre'
  rw [hproc] at hproc'
  cases hproc'
  rw [← eq_startState_of_regs hρ] at hrun
  refine ⟨o, st', k, Heap.restrict (D args) st'.mem, c - k, hrun, ?_,
    Heap.disjoint_restrict_left.mpr hD, ?_, Heap.addrOk_restrict.mpr (Heap.addrOk_restrict.mp hok),
    by omega⟩
  · refine Assn.mul_gc_of_nonneg ((Assn.iSup_apply _ _ _).mpr ⟨st'.mem, ?_⟩) (by omega)
    exact Assn.pure_mul_apply.mpr ⟨⟨st.mem, hagree, hpre', hpost⟩, rfl, rfl⟩
  · refine (Heap.in_union (Heap.disjoint_restrict_left.mpr hD)).mpr
      ⟨Heap.in_restrict.mpr fun _ _ => rfl, fun a x hx => ?_⟩
    have ha : a ∉ D args := fun ha => by rw [hD a ha] at hx; cases hx
    rw [hL.frame args st.mem o.value st'.mem hpre' hpost a ha]
    exact ((Heap.in_union hd).mp hin).2 a x hx

end WordRAM
