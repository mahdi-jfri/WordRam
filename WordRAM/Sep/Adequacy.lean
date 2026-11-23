module

public import WordRAM.Sep.Spec

/-!
# Bridges from the separation logic to the first layer and to the model

* `Tri.runs`: a triple gives a plain statement about `Runs` from one state. Cells that the pre
  does not own are unchanged, and with no debt in the post the cost is at most the credits of the
  pre.
* `Meets.meetsContract`: a procedure that meets a specification meets a family of first-layer
  contracts (`Spec.contract`), one for each named value, owned heap and number of credits. So old
  proofs can call new procedures.
* The entry theorem, from a specification of procedure `0` to `RunsTo`, is
  `runsTo_of_meets_entry` in `WordRAM/Sep/Entry.lean`, since it needs the layouts.
-/

@[expose] public section

open WordRAM.Sep

namespace WordRAM

/-- The cells of `mem` outside the heap `h`: a frame that holds all the rest of memory. -/
def Heap.rest (h : Heap) (mem : ℕ → ℕ) : Heap := fun a => if h a = none then some (mem a) else none

theorem Heap.disjoint_rest (h : Heap) (mem : ℕ → ℕ) : h.Disjoint (h.rest mem) := by
  intro a
  by_cases ha : h a = none
  · exact Or.inl ha
  · exact Or.inr (by simp [Heap.rest, ha])

theorem Heap.in_union_rest {h : Heap} {mem : ℕ → ℕ} (hin : h.In mem) :
    (h.union (h.rest mem)).In mem := by
  refine (Heap.in_union (Heap.disjoint_rest h mem)).mpr ⟨hin, fun a v ha => ?_⟩
  by_cases h' : h a = none
  · simp only [Heap.rest, h', ite_true, Option.some.injEq] at ha; exact ha
  · simp [Heap.rest, h'] at ha

/-- A heap disjoint from the rest of `h` lies inside `h`, and a memory that holds the rest
agrees with `mem` outside `h`. -/
theorem Heap.of_rest {h h' : Heap} {mem mem' : ℕ → ℕ} (hd : h'.Disjoint (h.rest mem))
    (hin : (h'.union (h.rest mem)).In mem') :
    (∀ a, h a = none → h' a = none) ∧ ∀ a, h a = none → mem' a = mem a := by
  have hin' := ((Heap.in_union hd).mp hin).2
  refine ⟨fun a ha => ?_, fun a ha => hin' a (mem a) (by simp [Heap.rest, ha])⟩
  rcases hd a with h₁ | h₁
  · exact h₁
  · simp [Heap.rest, ha] at h₁

/-- **Bridge 1.** A triple, used from one state that holds the owned cells `h`. The run ends; the
post holds of new owned cells `h'`, which lie inside `h`; memory outside `h` is unchanged; every
register and cell still holds a word; and when the post has no debt, the cost is at most the
credits `c` of the pre. -/
theorem Tri.runs {w : ℕ} {p : Program} {P : Regs → Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (ht : Tri w p P s Q) (hQ : ∀ o ρ, Assn.NoDebt (Q o ρ)) {st : State} {h : Heap} {c : ℤ}
    (hP : P st.regs h c) (hin : h.In st.mem) (hok : h.AddrOk w) (hw : WordsOk w st)
    (ω : ℕ → Bool) :
    ∃ o st' k h', Runs w p ω s st o st' k ∧ (∃ c', (Q o st'.regs * Assn.gc) h' c') ∧
      h'.In st'.mem ∧ (∀ a, h a = none → h' a = none) ∧
      (∀ a, h a = none → st'.mem a = st.mem a) ∧ WordsOk w st' ∧ (k : ℤ) ≤ c := by
  obtain ⟨o, st', k, h', c', hrun, hq, hd', hin', -, hk⟩ :=
    ht st ω h (h.rest st.mem) c hP (Heap.disjoint_rest h st.mem) (Heap.in_union_rest hin) hok hw
  obtain ⟨hsub, hsame⟩ := Heap.of_rest hd' hin'
  have hc' : 0 ≤ c' := ((hQ o st'.regs).mul Assn.noDebt_gc) h' c' hq
  exact ⟨o, st', k, h', hrun, ⟨c', hq⟩, hin'.of_union_left, hsub, hsame,
    (Runs.wordsOk hrun hw).1, by omega⟩

universe u

/-- The first-layer contract given by a specification, for the named value `x`, the owned heap
`h₀` and the credits `c₀`. The pre asks that the owned cells satisfy the pre of `S` and are in
memory, at word addresses, and that every memory cell holds a word. The post says that some cells
in the new memory satisfy the post of `S`, and that every cell outside `h₀` is unchanged. The
cost is `c₀`. -/
def Spec.contract {α : Type u} (w : ℕ) (S : Spec α) (x : α) (h₀ : Heap) (c₀ : ℤ) : Contract where
  pre args mem := S.pre x args h₀ c₀ ∧ h₀.In mem ∧ h₀.AddrOk w ∧ ∀ a, mem a < 2 ^ w
  post args mem v mem' :=
    (∃ h' c', (S.post x args v * Assn.gc) h' c' ∧ h'.In mem') ∧
      ∀ a, h₀ a = none → mem' a = mem a
  cost _ _ := c₀.toNat

/-- **Bridge 2.** A procedure that meets a specification with no debt in its post meets the
first-layer contract `S.contract w x h₀ c₀` for every named value `x`, owned heap `h₀` and credits
`c₀`. -/
theorem Meets.meetsContract {α : Type u} {w : ℕ} {p : Program} {f : ℕ} {S : Spec α}
    (hS : Meets w p f S) (hQ : ∀ x args v, Assn.NoDebt (S.post x args v)) (x : α) (h₀ : Heap)
    (c₀ : ℤ) : MeetsContract w p f (S.contract w x h₀ c₀) := by
  intro args mem pos ω hargs ⟨hpre, hin, hok, hmem⟩
  obtain ⟨body, hproc, ht⟩ := hS
  obtain ⟨o, st', k, h', hrun, ⟨c', hq⟩, hin', -, hsame, -, hk⟩ :=
    (ht x args).runs (fun _ _ => hQ x args _) (st := startState args mem pos)
      (Assn.pure_mul_apply.mpr ⟨rfl, hpre⟩) hin hok (wordsOk_startState hargs hmem) ω
  refine ⟨body, hproc, o, st', k, hrun, ⟨⟨h', c', hq, hin'⟩, hsame⟩, ?_⟩
  change k ≤ c₀.toNat
  omega

end WordRAM
