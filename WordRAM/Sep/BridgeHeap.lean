module

public import WordRAM.Sep.Bridge
public import WordRAM.Sep.HighMem

/-!
# The bridge from `heapContract`

A procedure in the heap discipline of the first layer (`heapContract`, `WordRAM/Layout.lean`)
takes the heap pointer `h` as its last argument and assumes that *every* cell from `h` on is zero.
So a pre in the new logic that calls it owns all free cells from `h` to `2 ^ w`:
`Assn.free h (2 ^ w - h)`. The cells at `2 ^ w` and above are never used (`Runs.withHigh`).

* `HeapLocalTo pre cost space D`: the pre, the cost and the space of the contract read only the
  cells `D args`.
* `heapSpec w pre post cost space D`: the specification. The pre owns the cells of `D args` (with
  the contents of the named memory `m₀`) and the free cells from the heap pointer on; the post
  owns the same cells of `D args` unchanged, the new cells from `h` to the returned pointer `v`
  (with contents `m₁`, for which the post of the contract holds), and the free cells from `v` on.
* `MeetsContract.meets_heap`: the bridge.
* `Assn.cells_mul_free_top`, `Assn.cells_mul_cells_mul_free_top`: what such a pre owns, and how
  to build such a post. The bridge for data structures uses them too.
-/

@[expose] public section

open WordRAM.Sep

namespace WordRAM

/-! ### Owning all cells from the heap pointer on -/

/-- Owning the cells of `D` and the free cells from `H` to `2 ^ w`, at word addresses: the cells of
`D` lie below `H`, and the owned heap is that of `D ∪ [H, 2 ^ w)`, with the contents of `m` below
`H` and zero above. -/
theorem Assn.cells_mul_free_top {w : ℕ} {D : Set ℕ} {m : ℕ → ℕ} {H : ℕ} {h : Heap} {c : ℤ}
    (hH : H ≤ 2 ^ w) (hx : (cells D m * free H (2 ^ w - H)) h c) (hok : h.AddrOk w) :
    c = 0 ∧ (∀ a ∈ D, a < H) ∧
      h = Heap.restrict (D ∪ Set.Ico H (2 ^ w)) (fun a => if a < H then m a else 0) := by
  rw [free_eq_cells, Nat.add_sub_of_le hH] at hx
  have hdisj := cells_mul_cells_disjoint hx
  obtain ⟨h₁, h₂, c₁, c₂, -, rfl, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ := hx
  have hown := Heap.addrOk_restrict.mp (Heap.addrOk_union.mp hok).1
  have hbelow : ∀ a ∈ D, a < H := fun a ha => by
    by_contra hge
    exact Set.disjoint_left.mp hdisj ha (by simp only [Set.mem_Ico]; exact ⟨by omega, hown a ha⟩)
  refine ⟨by simp, hbelow, ?_⟩
  rw [Heap.restrict_union]
  congr 1
  · exact Heap.restrict_congr fun a ha => by simp [hbelow a ha]
  · exact Heap.restrict_congr fun a ha => by
      simp only [Set.mem_Ico] at ha; simp [Nat.not_lt.mpr ha.1]

/-- The post of the heap discipline: the cells of `D` (below `H`) unchanged, the new cells from
`H` to `v`, and the free cells from `v` to `2 ^ w`, all read from one memory `M`. -/
theorem Assn.cells_mul_cells_mul_free_top {w : ℕ} {D : Set ℕ} {m₀ M : ℕ → ℕ} {H v : ℕ}
    (hD : ∀ a ∈ D, a < H) (hHv : H ≤ v) (hv : v ≤ 2 ^ w) (hM : ∀ a ∈ D, M a = m₀ a)
    (hz : ∀ a, v ≤ a → a < 2 ^ w → M a = 0) :
    (cells D m₀ * cells (Set.Ico H v) M * free v (2 ^ w - v))
      (Heap.restrict (D ∪ Set.Ico H (2 ^ w)) M) 0 := by
  have hd₁ : Disjoint D (Set.Ico H v) :=
    Set.disjoint_left.mpr fun a ha hb => by have := hD a ha; simp only [Set.mem_Ico] at hb; omega
  have hd₂ : Disjoint (D ∪ Set.Ico H v) (Set.Ico v (2 ^ w)) := by
    refine Set.disjoint_left.mpr fun a ha hb => ?_
    simp only [Set.mem_Ico] at hb
    rcases ha with ha | ha
    · have := hD a ha; omega
    · simp only [Set.mem_Ico] at ha; omega
  have e : cells D m₀ * cells (Set.Ico H v) M * free v (2 ^ w - v) =
      cells (D ∪ Set.Ico H (2 ^ w)) M := by
    rw [free_eq_cells, Nat.add_sub_of_le hv, cells_congr (fun a ha => (hM a ha).symm),
      cells_congr (D := Set.Ico v (2 ^ w)) (m' := M) fun a ha => by
        simp only [Set.mem_Ico] at ha; exact (hz a ha.1 ha.2).symm,
      ← cells_union hd₁, ← cells_union hd₂, Set.union_assoc, Set.Ico_union_Ico_eq_Ico hHv hv]
  rw [e]
  exact ⟨rfl, rfl⟩

/-! ### The bridge -/

/-- The pre, the cost and the space of a contract in the heap discipline read only the cells
`D args`. -/
structure HeapLocalTo (P : List ℕ → (ℕ → ℕ) → Prop) (T S : List ℕ → (ℕ → ℕ) → ℕ)
    (D : List ℕ → Set ℕ) : Prop where
  pre : ∀ args (m m' : ℕ → ℕ), (∀ a ∈ D args, m' a = m a) → P args m → P args m'
  cost : ∀ args (m m' : ℕ → ℕ), (∀ a ∈ D args, m' a = m a) → P args m → T args m' ≤ T args m
  space : ∀ args (m m' : ℕ → ℕ), (∀ a ∈ D args, m' a = m a) → P args m → S args m' ≤ S args m

/-- The specification of `heapContract w pre post cost space`, for the cells `D args` that it
reads. The named value is a memory `m₀`. The heap pointer is `heapArg args`. -/
def heapSpec (w : ℕ) (pre : List ℕ → (ℕ → ℕ) → Prop)
    (post : List ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop) (cost space : List ℕ → (ℕ → ℕ) → ℕ)
    (D : List ℕ → Set ℕ) : Spec (ℕ → ℕ) where
  pre m₀ args := ⌜pre args m₀ ∧ heapArg args + space args m₀ < 2 ^ w⌝ * $ (cost args m₀ : ℤ) *
    (Assn.cells (D args) m₀ * Assn.free (heapArg args) (2 ^ w - heapArg args))
  post m₀ args v := ⨆ m₁ : ℕ → ℕ,
    ⌜heapArg args ≤ v ∧ v ≤ heapArg args + space args m₀ ∧
      ∃ m : ℕ → ℕ, (∀ a ∈ D args, m a = m₀ a) ∧ pre args m ∧ post args m m₁⌝ *
    (Assn.cells (D args) m₀ * Assn.cells (Set.Ico (heapArg args) v) m₁ *
      Assn.free v (2 ^ w - v))

/-- **Bridge from `heapContract`.** A procedure that meets a contract in the heap discipline,
whose pre, cost and space read only the cells `D args`, meets `heapSpec`. -/
theorem MeetsContract.meets_heap {w : ℕ} {p : Program} {f : ℕ}
    {pre : List ℕ → (ℕ → ℕ) → Prop} {post : List ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop}
    {cost space : List ℕ → (ℕ → ℕ) → ℕ} {D : List ℕ → Set ℕ} {body : Stmt}
    (hC : MeetsContract w p f (heapContract w pre post cost space))
    (hL : HeapLocalTo pre cost space D) (hproc : p.procs[f]? = some body) :
    Meets w p f (heapSpec w pre post cost space D) := by
  refine ⟨body, hproc, fun m₀ args => ?_⟩
  intro st ω h hf c hpre hd hin hok hw
  obtain ⟨hρ, hpre⟩ := Assn.pure_mul_apply.mp hpre
  obtain ⟨⟨hP, hfit⟩, hcells⟩ := Assn.pure_credits_apply.mp hpre
  set H := heapArg args with hHdef
  have hH : H ≤ 2 ^ w := by omega
  obtain ⟨hc, hbelow, rfl⟩ := Assn.cells_mul_free_top hH hcells hok
  have hin₁ := Heap.in_restrict.mp hin.of_union_left
  have hfD := Heap.disjoint_restrict_left.mp hd
  -- Run the old procedure with zeros from `2 ^ w` on.
  set st₀ := st.withHigh w fun _ => 0 with hst₀
  have hagree : ∀ a ∈ D args, st₀.mem a = m₀ a := fun a ha => by
    have hlt : a < 2 ^ w := by have := hbelow a ha; omega
    show memMix w st.mem (fun _ => 0) a = _
    rw [memMix_of_lt hlt]
    simpa [hbelow a ha] using hin₁ a (Or.inl ha)
  have hzero : ZeroFrom st₀.mem H := fun a ha => by
    by_cases hlt : a < 2 ^ w
    · show memMix w st.mem (fun _ => 0) a = _
      rw [memMix_of_lt hlt]
      simpa [Nat.not_lt.mpr ha] using hin₁ a (Or.inr ⟨ha, hlt⟩)
    · show memMix w st.mem (fun _ => 0) a = _
      rw [memMix_of_ge (Nat.not_lt.mp hlt)]
  have hP₀ := hL.pre args m₀ st₀.mem hagree hP
  have hcost := hL.cost args m₀ st₀.mem hagree hP
  have hspace := hL.space args m₀ st₀.mem hagree hP
  obtain ⟨body', hproc', o, st₁, k, hrun, ⟨hHv, hvle, hlow, hz, hpost⟩, hk⟩ :=
    hC args st₀.mem st.pos ω (args_lt_of_argRegs (hρ ▸ hw.1)) ⟨hP₀, hzero, by omega⟩
  rw [hproc] at hproc'
  cases hproc'
  rw [show startState args st₀.mem st.pos = st₀ from
    (eq_startState_of_regs (st := st₀) hρ).symm] at hrun
  have hrun' := Runs.of_withHigh_zero hrun hw
  have hv : o.value ≤ 2 ^ w := by
    change o.value ≤ H + space args st₀.mem at hvle; omega
  -- The end state: the old procedure's memory below `2 ^ w`, the old contents above.
  set st' := st₁.withHigh w st.mem with hst'
  have hlow' : ∀ a < 2 ^ w, st'.mem a = st₁.mem a := fun a ha => memMix_of_lt ha
  refine ⟨o, st', k, Heap.restrict (D args ∪ Set.Ico H (2 ^ w)) st'.mem, c - k, hrun', ?_,
    Heap.disjoint_restrict_left.mpr hfD, ?_,
    Heap.addrOk_restrict.mpr (Heap.addrOk_restrict.mp hok), by change k ≤ cost args st₀.mem at hk; omega⟩
  · refine Assn.mul_gc_of_nonneg ((Assn.iSup_apply _ _ _).mpr ⟨st₁.mem, ?_⟩)
      (by change k ≤ cost args st₀.mem at hk; omega)
    refine Assn.pure_mul_apply.mpr ⟨⟨hHv, by change o.value ≤ H + space args st₀.mem at hvle; omega,
      st₀.mem, hagree, hP₀, hpost⟩, ?_⟩
    rw [Assn.cells_congr (D := Set.Ico H o.value) (m' := st'.mem) fun a ha => by
      simp only [Set.mem_Ico] at ha; exact (hlow' a (by omega)).symm]
    refine Assn.cells_mul_cells_mul_free_top hbelow hHv hv (fun a ha => ?_) (fun a ha hlt => ?_)
    · have hlt : a < H := hbelow a ha
      rw [hlow' a (by omega), hlow a hlt, hagree a ha]
    · rw [hlow' a hlt]; exact hz a ha
  · refine (Heap.in_union (Heap.disjoint_restrict_left.mpr hfD)).mpr
      ⟨Heap.in_restrict.mpr fun _ _ => rfl, fun a x hx => ?_⟩
    have hnot : a ∉ D args ∪ Set.Ico H (2 ^ w) := fun ha => by rw [hfD a ha] at hx; cases hx
    have hold := ((Heap.in_union hd).mp hin).2 a x hx
    by_cases haH : a < H
    · rw [hlow' a (by omega), hlow a haH]
      show memMix w st.mem (fun _ => 0) a = _
      rw [memMix_of_lt (by omega), hold]
    · have hge : 2 ^ w ≤ a := by
        by_contra hlt
        exact hnot (Or.inr ⟨Nat.not_lt.mp haH, Nat.not_le.mp hlt⟩)
      show memMix w st₁.mem st.mem a = _
      rw [memMix_of_ge hge, hold]

end WordRAM
