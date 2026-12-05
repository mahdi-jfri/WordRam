module

public import WordRAM.Sep.ProbLoop
public import WordRAM.Sep.Entry

/-!
# Procedures that may fail with a small probability

* `MeetsP w p f S δ`: the body of procedure `f` satisfies the triple of `S` for every named value
  `x` and arguments `args`, except with probability at most `δ x args`. So the bound may depend
  on the named value and the arguments, as the bound of `MeetsProbContract` may depend on the
  arguments and the memory.
* `TriP.call`: the call rule. It has the form of `Tri.call`, with the bound of the callee.
* The bridges: `TriP.runs` (one start, as `Tri.runs`), `MeetsP.meetsProbContract` (to the first
  layer) and `runsTo_of_meetsP_entry` (the entry theorem: `RunsTo` with a good output and within
  the time bound, except with probability at most `δ`).
-/

@[expose] public section

open WordRAM.Sep MeasureTheory

namespace WordRAM

universe u

/-- **The procedure form.** Procedure `f` of `p` meets `S` at word size `w` except with
probability `δ x args`: for every named value `x` and arguments `args`, its body, started with
the arguments in its registers and owning `S.pre x args`, ends owning `S.post x args v`, where
`v` is the value it returns, except with probability at most `δ x args`. -/
def MeetsP {α : Type u} (w : ℕ) (p : Program) (f : ℕ) (S : Spec α)
    (δ : α → List ℕ → ENNReal) : Prop :=
  ∃ body, p.procs[f]? = some body ∧ ∀ x args,
    TriP w p (fun ρ => ⌜ρ = argRegs args⌝ * S.pre x args) body
      (fun o _ => S.post x args o.value) (δ x args)

namespace MeetsP

variable {α : Type u} {w : ℕ} {p : Program} {f : ℕ}

/-- A procedure that meets `S` for every sequence meets it with bound `0`. -/
theorem of_meets {S : Spec α} (hS : Meets w p f S) : MeetsP w p f S fun _ _ => 0 := by
  obtain ⟨body, hproc, ht⟩ := hS
  exact ⟨body, hproc, fun x args => TriP.of_tri (ht x args)⟩

/-- Consequence for specifications, with a larger bound. -/
theorem conseq {S S' : Spec α} {δ δ' : α → List ℕ → ENNReal} (hS : MeetsP w p f S δ)
    (hpre : ∀ x args, S'.pre x args ≤ S.pre x args * Assn.gc)
    (hpost : ∀ x args v, S.post x args v ≤ S'.post x args v * Assn.gc)
    (hδ : ∀ x args, δ x args ≤ δ' x args) : MeetsP w p f S' δ' := by
  obtain ⟨body, hproc, ht⟩ := hS
  refine ⟨body, hproc, fun x args =>
    (ht x args).conseq (fun ρ => ?_) (fun o _ => hpost x args _) (hδ x args)⟩
  rw [mul_assoc]; exact Assn.mul_le_mul_of_le le_rfl (hpre x args)

/-- A larger bound. -/
theorem mono_bound {S : Spec α} {δ δ' : α → List ℕ → ENNReal} (hS : MeetsP w p f S δ)
    (hδ : ∀ x args, δ x args ≤ δ' x args) : MeetsP w p f S δ' := by
  obtain ⟨body, hproc, ht⟩ := hS
  exact ⟨body, hproc, fun x args => (ht x args).mono_bound (hδ x args)⟩

/-- The body triple of a procedure that meets a specification. -/
theorem triP {S : Spec α} {δ : α → List ℕ → ENNReal} (hS : MeetsP w p f S δ) {body : Stmt}
    (hproc : p.procs[f]? = some body) (x : α) (args : List ℕ) :
    TriP w p (fun ρ => ⌜ρ = argRegs args⌝ * S.pre x args) body
      (fun o _ => S.post x args o.value) (δ x args) := by
  obtain ⟨body', hproc', ht⟩ := hS
  rw [hproc] at hproc'; cases hproc'; exact ht x args

end MeetsP

/-- **The call rule.** The arguments have the values `vs`, and the caller owns the callee's pre
`S.pre x vs` and a frame `F`. The call pays `argsSize args + 1` from the credits `c`. At the end
the caller owns the callee's post and `F`, and register `r` holds the returned value. The call
fails only when the body of the callee fails from the same start position, so the bound is the
bound `δ x vs` of the callee. -/
theorem TriP.call {α : Type u} {w : ℕ} {p : Program} {f r : ℕ} {args : List Expr} {S : Spec α}
    {δ : α → List ℕ → ENNReal} (hf : MeetsP w p f S δ) {x : α} {vs : List ℕ} {ρ : Regs} {c : ℤ}
    {F : Assn} (hargs : EvalsArgs w ρ (S.pre x vs * F) args vs) :
    TriP w p (fun ρ' => ⌜ρ' = ρ⌝ * $ c * (S.pre x vs * F)) (.call r f args)
      (fun o ρ' => ⨆ v, ⌜o = .normal ∧ ρ' = Function.update ρ r v⌝ *
        $ (c - (argsSize args + 1)) * (S.post x vs v * F)) (δ x vs) := by
  obtain ⟨body, hproc, ht⟩ := hf
  refine (ht x vs).of_imp fun st h hf' c₀ hpre hd hin hok hw => ?_
  obtain ⟨rfl, hH⟩ := Assn.pure_credits_apply.mp hpre
  have hvs := hargs.eval rfl hH hin.of_union_left
  obtain ⟨hp, hF, cp, cF, hdpF, rfl, hc, hP, hFF⟩ := hH
  have hd' := Heap.disjoint_union_left.mp hd
  rw [Heap.union_assoc] at hin
  have hok' := Heap.addrOk_union.mp hok
  refine ⟨startState vs st.mem st.pos, hp, hF.union hf', cp, Assn.pure_mul_apply.mpr ⟨rfl, hP⟩,
    Heap.disjoint_union_right.mpr ⟨hdpF, hd'.1⟩, hin, hok'.1,
    wordsOk_startState (evalArgs_lt hw.1 hw.2 hvs) hw.2, ?_⟩
  rintro ω ⟨o₁, st₁, k₁, h₁, c₁, hrun₁, hq₁, hd₁, hin₁, hok₁, hk₁⟩
  have hd₁' := Heap.disjoint_union_right.mp hd₁
  refine ⟨.normal, { st₁ with regs := Function.update st.regs r o₁.value },
    argsSize args + k₁ + 1, h₁.union hF, c₁ + cF + (c - (argsSize args + 1)),
    runs_call_iff.mpr ⟨vs, body, o₁, st₁, k₁, hvs, hproc, hrun₁, rfl, rfl, rfl⟩, ?_,
    Heap.disjoint_union_left.mpr ⟨hd₁'.2, hd'.2⟩, by rwa [Heap.union_assoc],
    Heap.addrOk_union.mpr ⟨hok₁, hok'.2⟩, by push_cast; omega⟩
  rw [Assn.iSup_mul, Assn.iSup_apply]
  refine ⟨o₁.value, Assn.pure_credits_mul_gc_apply ⟨rfl, rfl⟩ ?_⟩
  rw [mul_right_comm]
  exact Assn.mul_intro hd₁'.1 hq₁ hFF

/-! ### Bridges -/

/-- A good end with all the rest of memory as the frame, for one sequence: the plain statement
of `Tri.runs`. -/
theorem EndsOk.runs {w : ℕ} {p : Program} {ω : ℕ → Bool} {s : Stmt}
    {Q : Outcome → Regs → Assn} {st : State} {h : Heap} {c : ℤ}
    (he : EndsOk w p ω s Q st (h.rest st.mem) c) (hQ : ∀ o ρ, Assn.NoDebt (Q o ρ))
    (hw : WordsOk w st) :
    ∃ o st' k h', Runs w p ω s st o st' k ∧ (∃ c', (Q o st'.regs * Assn.gc) h' c') ∧
      h'.In st'.mem ∧ (∀ a, h a = none → h' a = none) ∧
      (∀ a, h a = none → st'.mem a = st.mem a) ∧ WordsOk w st' ∧ (k : ℤ) ≤ c := by
  obtain ⟨o, st', k, h', c', hrun, hq, hd', hin', -, hk⟩ := he
  obtain ⟨hsub, hsame⟩ := Heap.of_rest hd' hin'
  have hc' : 0 ≤ c' := ((hQ o st'.regs).mul Assn.noDebt_gc) h' c' hq
  exact ⟨o, st', k, h', hrun, ⟨c', hq⟩, hin'.of_union_left, hsub, hsame,
    (Runs.wordsOk hrun hw).1, by omega⟩

/-- **Bridge 1.** A triple that may fail, used from one state that holds the owned cells `h`.
Except with probability at most `δ`: the run ends; the post holds of new owned cells `h'`,
which lie inside `h`; memory outside `h` is unchanged; every register and cell still holds a
word; and when the post has no debt, the cost is at most the credits `c` of the pre. -/
theorem TriP.runs {w : ℕ} {p : Program} {P : Regs → Assn} {s : Stmt}
    {Q : Outcome → Regs → Assn} {δ : ENNReal} (ht : TriP w p P s Q δ)
    (hQ : ∀ o ρ, Assn.NoDebt (Q o ρ)) {st : State} {h : Heap} {c : ℤ} (hP : P st.regs h c)
    (hin : h.In st.mem) (hok : h.AddrOk w) (hw : WordsOk w st) :
    coins {ω | ¬ ∃ o st' k h', Runs w p ω s st o st' k ∧
      (∃ c', (Q o st'.regs * Assn.gc) h' c') ∧ h'.In st'.mem ∧
      (∀ a, h a = none → h' a = none) ∧ (∀ a, h a = none → st'.mem a = st.mem a) ∧
      WordsOk w st' ∧ (k : ℤ) ≤ c} ≤ δ := by
  refine le_trans (measure_mono ?_)
    (ht st h (h.rest st.mem) c hP (Heap.disjoint_rest h st.mem) (Heap.in_union_rest hin) hok hw)
  exact fun ω hω (he : EndsOk w p ω s Q st (h.rest st.mem) c) => hω (he.runs hQ hw)

/-- **Bridge 2.** A procedure that meets a specification except with probability `δ`, with no
debt in its post, meets the first-layer contract `S.contract w x h₀ c₀` except with probability
`δ x args`, for every named value `x`, owned heap `h₀` and credits `c₀`. -/
theorem MeetsP.meetsProbContract {α : Type u} {w : ℕ} {p : Program} {f : ℕ} {S : Spec α}
    {δ : α → List ℕ → ENNReal} (hS : MeetsP w p f S δ)
    (hQ : ∀ x args v, Assn.NoDebt (S.post x args v)) (x : α) (h₀ : Heap) (c₀ : ℤ) :
    MeetsProbContract w p f (S.contract w x h₀ c₀) (fun args _ => δ x args) := by
  intro args mem pos hargs ⟨hpre, hin, hok, hmem⟩
  obtain ⟨body, hproc, ht⟩ := hS
  refine le_trans (measure_mono ?_)
    ((ht x args).runs (fun _ _ => hQ x args _) (st := startState args mem pos)
      (Assn.pure_mul_apply.mpr ⟨rfl, hpre⟩) hin hok (wordsOk_startState hargs hmem))
  intro ω hω hend
  apply hω
  obtain ⟨o, st', k, h', hrun, ⟨c', hq⟩, hin', -, hsame, -, hk⟩ := hend
  refine ⟨body, hproc, o, st', k, hrun, ⟨⟨h', c', hq, hin'⟩, hsame⟩, ?_⟩
  change k ≤ c₀.toNat
  omega

/-- **The entry theorem.** If procedure `0` meets `entrySpec w T Good` except with probability
`δ`, then on every input of words whose length is a word, except with probability at most
`δ input [input.length]`, the program halts with an output that satisfies `Good`, in at most
`T input + 2` steps. The `2` is the cost of the entry call. -/
theorem runsTo_of_meetsP_entry {w : ℕ} {p : Program} {T : List ℕ → ℕ}
    {Good : List ℕ → List ℕ → Prop} {δ : List ℕ → List ℕ → ENNReal}
    (hp : MeetsP w p 0 (entrySpec w T Good) δ) {input : List ℕ}
    (hlen : input.length < 2 ^ w) (hwords : ∀ x ∈ input, x < 2 ^ w) :
    coins {ω | ¬ ∃ out cost, RunsTo w p input ω out cost ∧ Good input out ∧
      cost ≤ T input + 2} ≤ δ input [input.length] := by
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
  refine le_trans (measure_mono ?_)
    ((ht input [input.length]).runs
      (fun _ _ => Assn.noDebt_iSup fun _ => (Assn.noDebt_pure _).mul (Assn.noDebt_list _ _))
      (st := startState [input.length] (initMem input) 0) hpre hin hok
      (wordsOk_startState (by simpa using hlen) hmem))
  intro ω hω hend
  apply hω
  obtain ⟨o, st', k, h', hrun, ⟨c', hq⟩, hin', -, -, -, hk⟩ := hend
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
