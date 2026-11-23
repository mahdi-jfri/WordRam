module

public import WordRAM.Sep.BridgeHeap
public import WordRAM.DataStructure

/-!
# The bridge from data structures of the first layer

`DSRep.Implements` (`WordRAM/DataStructure.lean`) says that procedures implement a data
structure with a representation `R`: a concrete state `x` of handle `b` holds the abstract state
`s` in memory (`R.rep b s x mem`), on its footprint `R.foot b x`, with potential `R.phi b x mem`.
In the new logic this is one assertion:

* `R.Rep b s`: owns the footprint of some concrete state of `s`, and holds its potential as
  credits. `R.repAt b s x m` is the same for a given concrete state and contents.
  `R.Local` (part of `Implements`) is what makes this right: the representation and the potential
  depend only on the footprint.
* `R.initSpec w D E` and `R.opSpec w D i E`: the specifications of the initialization and of
  operation `i`. As in the bridge from `heapContract`, the pre owns the cells `E` that the
  precondition, the cost and the space bound read, and all free cells from the heap pointer on.
  The pre of an operation owns `R.Rep b s` and the cost as credits. The post (`R.callPost`) owns
  the new state, the cells of the old footprint and of the new cells that the new footprint does
  not use, the cells `E` unchanged, and the free cells from the returned pointer on.
* `DSRep.Implements.meets_init`, `DSRep.Implements.meets_op`: the bridges.

So the amortized bound of the first layer becomes the credit count of the new logic: the pre of an
operation holds `cost + phi`, and the post holds the new potential `phi'`.
-/

@[expose] public section

open WordRAM.Sep

namespace WordRAM

/-! ### Two lemmas for owned cells -/

/-- Owning a heap with a post, the leftover credits go to the garbage. -/
theorem Assn.mul_gc_of_le {P : Assn} {h : Heap} {c c' : ℤ} (hP : P h c) (hc : c ≤ c') :
    (P * Assn.gc) h c' := by
  have := Assn.mul_intro (P := P) (Q := Assn.gc) (Heap.disjoint_empty_right h) hP
    (show (0 : ℤ) ≤ c' - c by omega)
  rwa [Heap.union_empty, add_sub_cancel] at this

open Classical in
/-- The cells of two disjoint sets, with contents from two memories. -/
theorem Assn.cells_mul_cells {D E : Set ℕ} (hDE : Disjoint D E) (m m' : ℕ → ℕ) :
    cells D m * cells E m' = cells (D ∪ E) (D.piecewise m m') := by
  rw [cells_union hDE]
  congr 1
  · exact cells_congr fun a ha => (Set.piecewise_eq_of_mem D m m' ha).symm
  · exact cells_congr fun a ha =>
      (Set.piecewise_eq_of_notMem D m m' (Set.disjoint_right.mp hDE ha)).symm

/-! ### The heap discipline, before and after a call -/

/-- At the start of a call that owns the cells of `D` below `H` and the free cells from `H` to
`2 ^ w`: the state with zeros from `2 ^ w` on agrees with the contents on `D`, and is zero from
`H` on. -/
theorem heap_pre_core {w H : ℕ} {D : Set ℕ} {m : ℕ → ℕ} {st : State} {hf : Heap}
    (hH : H ≤ 2 ^ w) (hbelow : ∀ a ∈ D, a < H)
    (hin : ((Heap.restrict (D ∪ Set.Ico H (2 ^ w)) fun a => if a < H then m a else 0).union
      hf).In st.mem) :
    (∀ a ∈ D, (st.withHigh w fun _ => 0).mem a = m a) ∧
      ZeroFrom (st.withHigh w fun _ => 0).mem H := by
  have hin₁ := Heap.in_restrict.mp hin.of_union_left
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · have hlt : a < 2 ^ w := by have := hbelow a ha; omega
    show memMix w st.mem (fun _ => 0) a = _
    rw [memMix_of_lt hlt]
    simpa [hbelow a ha] using hin₁ a (Or.inl ha)
  · by_cases hlt : a < 2 ^ w
    · show memMix w st.mem (fun _ => 0) a = _
      rw [memMix_of_lt hlt]
      simpa [Nat.not_lt.mpr ha] using hin₁ a (Or.inr ⟨ha, hlt⟩)
    · show memMix w st.mem (fun _ => 0) a = _
      rw [memMix_of_ge (Nat.not_lt.mp hlt)]

/-- At the end of a call in the heap discipline. The call started owning the cells `F ∪ E` below
`H` and the free cells from `H` to `2 ^ w`, ran the old procedure from the state with zeros from
`2 ^ w` on to `st₁`, kept every cell below `H` outside `F`, and left zeros from `v` on. A new set
`F'` lies in `F` and `[H, v)`. Then the same cells, read in the end state, are `F'`, the rest of `F`
and `[H, v)`, the cells `E` unchanged, and the free cells from `v` on; they are disjoint from the
frame, and the frame is unchanged. -/
theorem heap_post_core {w H v : ℕ} {F F' E : Set ℕ} {m₀ : ℕ → ℕ} {st st₁ : State} {hf : Heap}
    (hFE : ∀ a ∈ F ∪ E, a < H) (hdisj : Disjoint F E) (hH : H ≤ 2 ^ w)
    (hfD : ∀ a ∈ F ∪ E ∪ Set.Ico H (2 ^ w), hf a = none) (hold : hf.In st.mem)
    (hE : ∀ a ∈ E, st.mem a = m₀ a) (hHv : H ≤ v) (hv : v ≤ 2 ^ w) (hz : ZeroFrom st₁.mem v)
    (hlow : ∀ a < H, a ∉ F → st₁.mem a = st.mem a)
    (hF' : ∀ a ∈ F', a ∈ F ∨ (H ≤ a ∧ a < v)) :
    (Assn.cells F' st₁.mem * Assn.cells ((F ∪ Set.Ico H v) \ F') st₁.mem * Assn.cells E m₀ *
        Assn.free v (2 ^ w - v))
        (Heap.restrict (F ∪ E ∪ Set.Ico H (2 ^ w)) (st₁.withHigh w st.mem).mem) 0 ∧
      (Heap.restrict (F ∪ E ∪ Set.Ico H (2 ^ w)) (st₁.withHigh w st.mem).mem).Disjoint hf ∧
      ((Heap.restrict (F ∪ E ∪ Set.Ico H (2 ^ w)) (st₁.withHigh w st.mem).mem).union hf).In
        (st₁.withHigh w st.mem).mem := by
  set M := (st₁.withHigh w st.mem).mem with hMdef
  have hM : ∀ a < 2 ^ w, M a = st₁.mem a := fun a ha => memMix_of_lt ha
  set B := F ∪ Set.Ico H v with hB
  have hFB : F' ⊆ B := fun a ha => by
    rcases hF' a ha with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h.1, h.2⟩
  have hBlt : ∀ a ∈ B, a < 2 ^ w := by
    rintro a (ha | ha)
    · have := hFE a (Or.inl ha); omega
    · simp only [Set.mem_Ico] at ha; omega
  have hdisj₁ : Disjoint E B := by
    refine Set.disjoint_left.mpr fun a ha hb => ?_
    rcases hb with hb | hb
    · exact Set.disjoint_left.mp hdisj hb ha
    · have := hFE a (Or.inr ha); simp only [Set.mem_Ico] at hb; omega
  have hdisj₂ : Disjoint (E ∪ B) (Set.Ico v (2 ^ w)) := by
    refine Set.disjoint_left.mpr fun a ha hb => ?_
    simp only [Set.mem_Ico] at hb
    rcases ha with ha | ha | ha
    · have := hFE a (Or.inr ha); omega
    · have := hFE a (Or.inl ha); omega
    · simp only [Set.mem_Ico] at ha; omega
  refine ⟨?_, Heap.disjoint_restrict_left.mpr hfD, ?_⟩
  · rw [← Assn.cells_union Set.disjoint_sdiff_right, Set.union_sdiff_cancel hFB,
      Assn.cells_congr (D := B) (m' := M) fun a ha => (hM a (hBlt a ha)).symm, mul_comm (Assn.cells B M),
      Assn.free_eq_cells, Nat.add_sub_of_le hv,
      Assn.cells_congr (D := E) (m := m₀) (m' := M) fun a ha => ?_,
      Assn.cells_congr (D := Set.Ico v (2 ^ w)) (m := fun _ => 0) (m' := M) fun a ha => ?_,
      ← Assn.cells_union hdisj₁, ← Assn.cells_union hdisj₂]
    · have e : E ∪ B ∪ Set.Ico v (2 ^ w) = F ∪ E ∪ Set.Ico H (2 ^ w) := by
        rw [hB, Set.union_assoc E, Set.union_assoc F, Set.Ico_union_Ico_eq_Ico hHv hv,
          ← Set.union_assoc, Set.union_comm E F, Set.union_assoc]
      rw [e]
      exact ⟨rfl, rfl⟩
    · simp only [Set.mem_Ico] at ha
      rw [hM a ha.2, hz a ha.1]
    · have haH := hFE a (Or.inr ha)
      rw [hM a (by omega), hlow a haH (Set.disjoint_right.mp hdisj ha), hE a ha]
  · refine (Heap.in_union (Heap.disjoint_restrict_left.mpr hfD)).mpr
      ⟨Heap.in_restrict.mpr fun _ _ => rfl, fun a x hx => ?_⟩
    have hnot : a ∉ F ∪ E ∪ Set.Ico H (2 ^ w) := fun ha => by rw [hfD a ha] at hx; cases hx
    by_cases haH : a < H
    · rw [hM a (by omega), hlow a haH (fun ha => hnot (Or.inl (Or.inl ha))), hold a x hx]
    · have hge : 2 ^ w ≤ a := by
        by_contra hlt
        exact hnot (Or.inr ⟨Nat.not_lt.mp haH, Nat.not_le.mp hlt⟩)
      rw [hMdef]
      show memMix w st₁.mem st.mem a = _
      rw [memMix_of_ge hge, hold a x hx]

/-! ### The representation assertion -/

namespace DSRep

variable {σ : Type} (R : DSRep σ)

/-- The concrete state `x` of the abstract state `s` with handle `b`, on its footprint with
contents `m`, holding its potential as credits. -/
def repAt (b : ℕ) (s : σ) (x : R.τ) (m : ℕ → ℕ) : Assn :=
  ⌜R.rep b s x m⌝ * Assn.cells ({a | R.foot b x a}) m * $ (R.phi b x m : ℤ)

/-- **The representation assertion.** Some concrete state of the abstract state `s` with handle
`b`, on its footprint, holding its potential as credits. -/
def Rep (b : ℕ) (s : σ) : Assn := ⨆ x : R.τ, ⨆ m : ℕ → ℕ, R.repAt b s x m

theorem repAt_le_Rep (b : ℕ) (s : σ) (x : R.τ) (m : ℕ → ℕ) : R.repAt b s x m ≤ R.Rep b s :=
  Assn.le_iSup_of x (Assn.le_iSup_of m le_rfl)

theorem noDebt_repAt (b : ℕ) (s : σ) (x : R.τ) (m : ℕ → ℕ) : Assn.NoDebt (R.repAt b s x m) :=
  ((Assn.noDebt_pure _).mul (Assn.noDebt_cells _ _)).mul
    (Assn.noDebt_credits (Int.natCast_nonneg _))

theorem noDebt_Rep (b : ℕ) (s : σ) : Assn.NoDebt (R.Rep b s) :=
  Assn.noDebt_iSup fun x => Assn.noDebt_iSup fun m => R.noDebt_repAt b s x m

/-- Unfold the representation next to other cells. -/
theorem Rep_mul_apply {b : ℕ} {s : σ} {X : Assn} {h : Heap} {c : ℤ} :
    (R.Rep b s * X) h c ↔ ∃ x m, R.rep b s x m ∧
      (Assn.cells ({a | R.foot b x a}) m * X) h (c - R.phi b x m) := by
  rw [Rep, Assn.iSup_mul, Assn.iSup_apply]
  refine exists_congr fun x => ?_
  rw [Assn.iSup_mul, Assn.iSup_apply]
  refine exists_congr fun m => ?_
  rw [repAt, show ⌜R.rep b s x m⌝ * Assn.cells ({a | R.foot b x a}) m * $ (R.phi b x m : ℤ) * X =
      ⌜R.rep b s x m⌝ * (Assn.cells ({a | R.foot b x a}) m * X * $ (R.phi b x m : ℤ)) by
    simp only [mul_comm, mul_left_comm], Assn.pure_mul_apply, Assn.mul_credits_apply]

/-- The post of a call: a new abstract state `s'` (with `Q s' m₁`, where `m₁` is the new memory)
with handle `b`, the cells `A` of the old footprint and of `[H, v)` that the new footprint does
not use, the cells `E` unchanged, and the free cells from `v` on. -/
def callPost (w b H : ℕ) (E : Set ℕ) (m₀ : ℕ → ℕ) (Q : σ → (ℕ → ℕ) → Prop) (space v : ℕ) :
    Assn :=
  ⨆ s' : σ, ⨆ x' : R.τ, ⨆ m₁ : ℕ → ℕ, ⨆ A : Set ℕ,
    ⌜Q s' m₁ ∧ H ≤ v ∧ v ≤ H + space ∧ ∀ a, H ≤ a → a < v → a ∈ A ∨ R.foot b x' a⌝ *
      (R.repAt b s' x' m₁ * Assn.cells A m₁ * Assn.cells E m₀ * Assn.free v (2 ^ w - v))

theorem callPost_intro {w b H v space : ℕ} {E F : Set ℕ} {m₀ m₁ : ℕ → ℕ}
    {Q : σ → (ℕ → ℕ) → Prop} {s' : σ} {x' : R.τ} {h : Heap}
    (hrep : R.rep b s' x' m₁) (hQ : Q s' m₁) (hHv : H ≤ v) (hv : v ≤ H + space)
    (hcells : (Assn.cells ({a | R.foot b x' a}) m₁ *
      Assn.cells ((F ∪ Set.Ico H v) \ {a | R.foot b x' a}) m₁ * Assn.cells E m₀ *
      Assn.free v (2 ^ w - v)) h 0) :
    R.callPost w b H E m₀ Q space v h (R.phi b x' m₁) := by
  refine (Assn.iSup_apply _ _ _).mpr ⟨s', (Assn.iSup_apply _ _ _).mpr ⟨x',
    (Assn.iSup_apply _ _ _).mpr ⟨m₁, (Assn.iSup_apply _ _ _).mpr
      ⟨(F ∪ Set.Ico H v) \ {a | R.foot b x' a}, ?_⟩⟩⟩⟩
  refine Assn.pure_mul_apply.mpr ⟨⟨hQ, hHv, hv, fun a ha hav => ?_⟩, ?_⟩
  · by_cases hf : R.foot b x' a
    · exact Or.inr hf
    · exact Or.inl ⟨Or.inr ⟨ha, hav⟩, hf⟩
  · rw [repAt, show ⌜R.rep b s' x' m₁⌝ * Assn.cells ({a | R.foot b x' a}) m₁ *
        $ (R.phi b x' m₁ : ℤ) * Assn.cells ((F ∪ Set.Ico H v) \ {a | R.foot b x' a}) m₁ *
        Assn.cells E m₀ * Assn.free v (2 ^ w - v) =
      ⌜R.rep b s' x' m₁⌝ * $ (R.phi b x' m₁ : ℤ) * (Assn.cells ({a | R.foot b x' a}) m₁ *
        Assn.cells ((F ∪ Set.Ico H v) \ {a | R.foot b x' a}) m₁ * Assn.cells E m₀ *
        Assn.free v (2 ^ w - v)) by simp only [mul_assoc, mul_comm, mul_left_comm],
      Assn.pure_credits_apply, sub_self]
    exact ⟨hrep, hcells⟩

/-! ### The specifications and the bridges -/

/-- The specification of the initialization, for the user cells `E args` that its precondition,
cost and space bound read. The named value is a memory `m₀`. The new state has the heap pointer
`heapArg args` as its handle. -/
def initSpec (w : ℕ) (D : DataStructure σ) (E : List ℕ → Set ℕ) : Spec (ℕ → ℕ) where
  pre m₀ args := ⌜D.initPre args m₀ ∧ heapArg args + D.initSpace args m₀ < 2 ^ w⌝ *
    $ (D.initCost args m₀ : ℤ) *
    (Assn.cells (E args) m₀ * Assn.free (heapArg args) (2 ^ w - heapArg args))
  post m₀ args v := R.callPost w (heapArg args) (heapArg args) (E args) m₀
    (fun s' m₁ => ∃ m : ℕ → ℕ, (∀ a ∈ E args, m a = m₀ a) ∧ D.initPost args m s' m₁)
    (D.initSpace args m₀) v

/-- The specification of operation `i`, for the user cells `E s args` that its precondition, cost
and space bound read. The named value `y` is the handle `y.1`, the abstract state `y.2.1` and a
memory `y.2.2` for the user cells. -/
def opSpec (w : ℕ) (D : DataStructure σ) (i : ℕ) (E : σ → List ℕ → Set ℕ) :
    Spec (ℕ × σ × (ℕ → ℕ)) where
  pre y args := ⌜args.head? = some y.1 ∧ D.pre i y.2.1 args y.2.2 ∧
      heapArg args + D.space i y.2.1 args y.2.2 < 2 ^ w⌝ * $ (D.cost i y.2.1 args y.2.2 : ℤ) *
    (R.Rep y.1 y.2.1 * Assn.cells (E y.2.1 args) y.2.2 *
      Assn.free (heapArg args) (2 ^ w - heapArg args))
  post y args v := R.callPost w y.1 (heapArg args) (E y.2.1 args) y.2.2
    (fun s' m₁ => ∃ m : ℕ → ℕ, (∀ a ∈ E y.2.1 args, m a = y.2.2 a) ∧
      D.post i y.2.1 args m s' m₁)
    (D.space i y.2.1 args y.2.2) v

variable {R}

/-- **Bridge for the initialization.** -/
theorem Implements.meets_init {w : ℕ} {p : Program} {init : ℕ} {op : ℕ → ℕ}
    {D : DataStructure σ} (hI : R.Implements w p init op D) {E : List ℕ → Set ℕ}
    (hL : HeapLocalTo D.initPre D.initCost D.initSpace E) {body : Stmt}
    (hproc : p.procs[init]? = some body) : Meets w p init (R.initSpec w D E) := by
  refine ⟨body, hproc, fun m₀ args => ?_⟩
  intro st ω h hf c hpre hd hin hok hw
  obtain ⟨hρ, hpre⟩ := Assn.pure_mul_apply.mp hpre
  obtain ⟨⟨hP, hfit⟩, hx⟩ := Assn.pure_credits_apply.mp hpre
  set H := heapArg args with hHdef
  have hH : H ≤ 2 ^ w := by omega
  obtain ⟨hc, hbelow, rfl⟩ := Assn.cells_mul_free_top hH hx hok
  obtain ⟨hagree, hzero⟩ := heap_pre_core hH hbelow hin
  set st₀ := st.withHigh w fun _ => 0 with hst₀
  have hP₀ := hL.pre args m₀ st₀.mem hagree hP
  have hcost := hL.cost args m₀ st₀.mem hagree hP
  have hspace := hL.space args m₀ st₀.mem hagree hP
  obtain ⟨body', hproc', o, st₁, k, hrun, s', x', hrep', hpost, ⟨hHv, hvle, hz, hlow, hnew⟩, hk⟩ :=
    hI.2.1 args st₀.mem st.pos ω (args_lt_of_argRegs (hρ ▸ hw.1)) hP₀ hzero (by omega)
  rw [hproc] at hproc'
  cases hproc'
  rw [show startState args st₀.mem st.pos = st₀ from
    (eq_startState_of_regs (st := st₀) hρ).symm] at hrun
  have hrun' := Runs.of_withHigh_zero hrun hw
  have hv : o.value ≤ 2 ^ w := by omega
  have hst : ∀ a < 2 ^ w, st₀.mem a = st.mem a := fun a ha =>
    show memMix w st.mem (fun _ => 0) a = st.mem a from memMix_of_lt ha
  obtain ⟨hcells, hdisj', hin'⟩ := heap_post_core (F := ∅) (F' := {a | R.foot H x' a})
    (E := E args) (m₀ := m₀) (st := st) (st₁ := st₁) (by simpa using hbelow)
    (Set.empty_disjoint _) hH (by simpa using Heap.disjoint_restrict_left.mp hd)
    ((Heap.in_union hd).mp hin).2
    (fun a ha => by rw [← hst a (by have := hbelow a ha; omega)]; exact hagree a ha)
    hHv hv hz (fun a ha _ => by rw [hlow a ha not_false, hst a (by omega)])
    (fun a ha => Or.inr (by simpa using hnew a ha))
  simp only [Set.empty_union] at hcells hdisj' hin'
  refine ⟨o, st₁.withHigh w st.mem, k, _, c - k, hrun', ?_, hdisj', hin',
    Heap.addrOk_restrict.mpr (Heap.addrOk_restrict.mp hok), by omega⟩
  refine Assn.mul_gc_of_le (R.callPost_intro (F := ∅) hrep' ⟨st₀.mem, hagree, hpost⟩ hHv
    (by omega) (by simpa using hcells)) (by omega)

/-- **Bridge for operation `i`.** -/
theorem Implements.meets_op {w : ℕ} {p : Program} {init : ℕ} {op : ℕ → ℕ}
    {D : DataStructure σ} (hI : R.Implements w p init op D) (i : ℕ) {E : σ → List ℕ → Set ℕ}
    (hL : ∀ s, HeapLocalTo (D.pre i s) (D.cost i s) (D.space i s) (E s)) {body : Stmt}
    (hproc : p.procs[op i]? = some body) : Meets w p (op i) (R.opSpec w D i E) := by
  classical
  refine ⟨body, hproc, fun ⟨b, s, m₀⟩ args => ?_⟩
  intro st ω h hf c hpre hd hin hok hw
  obtain ⟨hρ, hpre⟩ := Assn.pure_mul_apply.mp hpre
  obtain ⟨⟨hb, hP, hfit⟩, hx⟩ := Assn.pure_credits_apply.mp hpre
  dsimp only at hb hP hfit hx
  rw [mul_assoc, R.Rep_mul_apply] at hx
  obtain ⟨x, m, hrep, hx⟩ := hx
  rw [← mul_assoc] at hx
  set F := {a | R.foot b x a} with hF
  set H := heapArg args with hHdef
  have hdisj : Disjoint F (E s args) := by
    obtain ⟨_, _, _, _, _, _, _, h₁, _⟩ := hx
    exact Assn.cells_mul_cells_disjoint h₁
  rw [Assn.cells_mul_cells hdisj] at hx
  have hH : H ≤ 2 ^ w := by omega
  obtain ⟨hc, hbelow, rfl⟩ := Assn.cells_mul_free_top hH hx hok
  obtain ⟨hagree, hzero⟩ := heap_pre_core hH hbelow hin
  set st₀ := st.withHigh w fun _ => 0 with hst₀
  have hfoot : ∀ a, R.foot b x a → m a = st₀.mem a := fun a ha => by
    rw [hagree a (Or.inl ha), Set.piecewise_eq_of_mem F m m₀ ha]
  have hE : ∀ a ∈ E s args, st₀.mem a = m₀ a := fun a ha => by
    rw [hagree a (Or.inr ha), Set.piecewise_eq_of_notMem F m m₀ (Set.disjoint_right.mp hdisj ha)]
  obtain ⟨hrep₀, hphi⟩ := hI.1 b s x m st₀.mem hfoot
  have hP₀ := (hL s).pre args m₀ st₀.mem hE hP
  have hcost := (hL s).cost args m₀ st₀.mem hE hP
  have hspace := (hL s).space args m₀ st₀.mem hE hP
  obtain ⟨body', hproc', o, st₁, k, hrun, s', x', hrep', hpost, ⟨hHv, hvle, hz, hlow, hnew⟩, hk⟩ :=
    hI.2.2 i b s x args st₀.mem st.pos ω (args_lt_of_argRegs (hρ ▸ hw.1)) hb (hrep₀ hrep) hP₀
      (fun a ha => hbelow a (Or.inl ha)) hzero (by omega)
  rw [hproc] at hproc'
  cases hproc'
  rw [show startState args st₀.mem st.pos = st₀ from
    (eq_startState_of_regs (st := st₀) hρ).symm] at hrun
  have hrun' := Runs.of_withHigh_zero hrun hw
  have hv : o.value ≤ 2 ^ w := by omega
  have hst : ∀ a < 2 ^ w, st₀.mem a = st.mem a := fun a ha =>
    show memMix w st.mem (fun _ => 0) a = st.mem a from memMix_of_lt ha
  obtain ⟨hcells, hdisj', hin'⟩ := heap_post_core (F := F) (F' := {a | R.foot b x' a})
    (E := E s args) (m₀ := m₀) (st := st) (st₁ := st₁) hbelow hdisj hH
    (Heap.disjoint_restrict_left.mp hd) ((Heap.in_union hd).mp hin).2
    (fun a ha => by
      rw [← hst a (by have := hbelow a (Or.inr ha); omega)]; exact hE a ha)
    hHv hv hz (fun a ha hnf => by rw [hlow a ha hnf, hst a (by omega)]) hnew
  dsimp only [opSpec]
  refine ⟨o, st₁.withHigh w st.mem, k, _, c - k, hrun', ?_, hdisj', hin',
    Heap.addrOk_restrict.mpr (Heap.addrOk_restrict.mp hok), by omega⟩
  refine Assn.mul_gc_of_le (R.callPost_intro hrep' ⟨st₀.mem, hE, hpost⟩ hHv (by omega) hcells) ?_
  have : (k : ℤ) + R.phi b x' st₁.mem ≤ D.cost i s args st₀.mem + R.phi b x st₀.mem := by
    exact_mod_cast hk
  rw [← hphi] at this
  omega

end DSRep

end WordRAM
