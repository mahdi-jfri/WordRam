module

public import WordRAM.Sep.OracleProbLoop
public import WordRAM.Sep.OracleSpec
public import WordRAM.Sep.ProbSpec

/-!
# Oracle procedures that may fail with a small probability

Mirrors `WordRAM/Sep/ProbSpec.lean` for oracle procedures:

* `OMeetsP O w p f S δ`: uniform specification judgment for both oracle procedures
  (`O.call f = some fn`, which are deterministic and never fail) and normal procedures
  (`O.call f = none`, whose body satisfies `OTriP` with failure bound `δ x args ds`).
* `OTriP.call`: uniform call rule handling both oracle calls and randomized normal calls.
* `OMeetsP.transfer` and `MeetsP.toOracle`: transfer randomized non-oracle procedures into
  proofs under an oracle.
* `OEndsOk.runs`, `OTriP.runs`, `runsToO_of_omeetsP_entry`, `runsToO_of_omeetsP_entryFull`:
  adequacy bridges to `RunsO` and `RunsToO`, directly matching what `HashCond.combine` consumes.
-/

@[expose] public section

open WordRAM.Sep MeasureTheory

namespace WordRAM

universe u

/-- **The probabilistic procedure judgment under an oracle.**
- When `O.call f = some fn`, `f` is an oracle procedure answered deterministically by `fn` at cost
  `argsSize args + 1`, so its precondition implies `fn` returns a word and satisfies `S.post * gc`.
- When `O.call f = none`, `f` is a normal procedure of `p` whose body satisfies `OTriP` with
  failure bound `δ x args ds₀`. -/
def OMeetsP {σ : Type} {α : Type u} (O : Oracle σ) (w : ℕ) (p : Program) (f : ℕ)
    (S : OSpec σ α) (δ : α → List ℕ → σ → ENNReal) : Prop :=
  match O.call f with
  | some fn =>
    ∀ x args ds h hf c, S.pre x args ds h c → h.Disjoint hf → h.AddrOkO O.isPriv w →
      ∀ mem, (h.union hf).In mem → (∀ a, mem a < 2 ^ w) → (∀ a ∈ args, a < 2 ^ w) →
      ∃ u ds', fn ds args = some (u, ds') ∧ u < 2 ^ w ∧
        ∃ h' c', (S.post x args ds u ds' * Assn.gc) h' c' ∧
          h'.Disjoint hf ∧ (h'.union hf).In mem ∧ h'.AddrOkO O.isPriv w ∧ c' ≤ c
  | none =>
    ∃ body, p.procs[f]? = some body ∧ ∀ x args ds₀,
      OTriP O w p (fun ρ ds => ⌜ρ = argRegs args ∧ ds = ds₀⌝ * S.pre x args ds₀) body
        (fun o _ ds' => S.post x args ds₀ o.value ds') (δ x args ds₀)

/-- At `Oracle.none`, `OMeetsP` is equivalent to `MeetsP`. -/
theorem meetsP_iff_omeetsP_none {α : Type u} {w : ℕ} {p : Program} {f : ℕ} {S : Spec α}
    {δ : α → List ℕ → ENNReal} :
    MeetsP w p f S δ ↔ OMeetsP Oracle.none w p f (S.toOSpec Unit) (fun x args _ => δ x args) := by
  simp only [OMeetsP, Oracle.none_call, MeetsP]
  constructor
  · rintro ⟨body, hproc, ht⟩
    refine ⟨body, hproc, fun x args ⟨⟩ => ?_⟩
    have h := triP_iff_otriP_none.mp (ht x args)
    refine (h.mono_pre fun ρ ⟨⟩ => ?_).mono_post fun o _ ⟨⟩ => ?_
    · exact le_of_eq (by simp [Spec.toOSpec])
    · exact le_of_eq (by simp [Spec.toOSpec])
  · rintro ⟨body, hproc, ht⟩
    refine ⟨body, hproc, fun x args => triP_iff_otriP_none.mpr ?_⟩
    refine ((ht x args ()).mono_pre fun ρ ⟨⟩ => ?_).mono_post fun o _ ⟨⟩ => ?_
    · exact le_of_eq (by simp [Spec.toOSpec])
    · exact le_of_eq (by simp [Spec.toOSpec])

namespace OMeetsP

variable {σ : Type} {α : Type u} {O : Oracle σ} {w : ℕ} {p : Program} {f : ℕ}

/-- Any deterministic `OMeets` proof gives `OMeetsP` with failure bound `0`. -/
theorem of_omeets {S : OSpec σ α} (hS : OMeets O w p f S) :
    OMeetsP O w p f S fun _ _ _ => 0 := by
  unfold OMeetsP
  unfold OMeets at hS
  cases hO : O.call f with
  | some fn => simpa [hO] using hS
  | none =>
    rw [hO] at hS
    obtain ⟨body, hproc, ht⟩ := hS
    exact ⟨body, hproc, fun x args ds₀ => OTriP.of_otri (ht x args ds₀)⟩

/-- Construct `OMeetsP` for a normal procedure (`O.call f = none`) from its body triple. -/
theorem of_body {S : OSpec σ α} {δ : α → List ℕ → σ → ENNReal} {body : Stmt}
    (hO : O.call f = none) (hp : p.procs[f]? = some body)
    (ht : ∀ x args ds₀,
      OTriP O w p (fun ρ ds => ⌜ρ = argRegs args ∧ ds = ds₀⌝ * S.pre x args ds₀) body
        (fun o _ ds' => S.post x args ds₀ o.value ds') (δ x args ds₀)) :
    OMeetsP O w p f S δ := by
  unfold OMeetsP; rw [hO]; exact ⟨body, hp, ht⟩

/-- Construct `OMeetsP` for an oracle procedure (`O.call f = some fn`) with any bound `δ`. -/
theorem of_oracle {S : OSpec σ α} {fn : σ → List ℕ → Option (ℕ × σ)}
    (hO : O.call f = some fn) (δ : α → List ℕ → σ → ENNReal)
    (hspec : ∀ x args ds h c, S.pre x args ds h c → h.AddrOkO O.isPriv w →
      (∀ a ∈ args, a < 2 ^ w) →
      ∃ u ds', fn ds args = some (u, ds') ∧ u < 2 ^ w ∧
        (S.post x args ds u ds' * Assn.gc) h c) :
    OMeetsP O w p f S δ := by
  unfold OMeetsP; rw [hO]
  intro x args ds h hf c hpre hd hok mem hin _ hargs
  obtain ⟨u, ds', hfn, hu, hpost⟩ := hspec x args ds h c hpre hok hargs
  exact ⟨u, ds', hfn, hu, h, c, hpost, hd, hin, hok, le_rfl⟩

/-- Consequence for probabilistic oracle specifications. -/
theorem conseq {S S' : OSpec σ α} {δ δ' : α → List ℕ → σ → ENNReal} (hS : OMeetsP O w p f S δ)
    (hpre : ∀ x args ds, S'.pre x args ds ≤ S.pre x args ds * Assn.gc)
    (hpost : ∀ x args ds v ds', S.post x args ds v ds' ≤ S'.post x args ds v ds' * Assn.gc)
    (hδ : ∀ x args ds, δ x args ds ≤ δ' x args ds) : OMeetsP O w p f S' δ' := by
  unfold OMeetsP at hS ⊢
  cases hO : O.call f with
  | some fn =>
    rw [hO] at hS
    intro x args ds h hf c hP hd hok mem hin hmem hargs
    obtain ⟨h₁, h₂, c₁, c₂, hd₁₂, rfl, rfl, hpre₁, hc₂⟩ := hpre x args ds h c hP
    rw [Heap.disjoint_union_left] at hd
    rw [Heap.union_assoc] at hin
    rw [Heap.addrOkO_union] at hok
    obtain ⟨u, ds', hfn, hu, h', c', hq, hd', hin', hok', hk⟩ :=
      hS x args ds h₁ (h₂.union hf) c₁ hpre₁ (Heap.disjoint_union_right.mpr ⟨hd₁₂, hd.1⟩)
        hok.1 mem hin hmem hargs
    rw [Heap.disjoint_union_right] at hd'
    refine ⟨u, ds', hfn, hu, h'.union h₂, c' + c₂, ?_,
      Heap.disjoint_union_left.mpr ⟨hd'.2, hd.2⟩, by rwa [Heap.union_assoc],
      Heap.addrOkO_union.mpr ⟨hok', hok.2⟩, by omega⟩
    have hq' : (S'.post x args ds u ds' * Assn.gc) h' c' := by
      rw [← Assn.mul_gc_mul_gc]
      exact Assn.mul_le_mul_of_le (hpost x args ds u ds') le_rfl _ _ hq
    exact Assn.mul_gc_union hq' hd'.1 hc₂
  | none =>
    rw [hO] at hS
    obtain ⟨body, hproc, ht⟩ := hS
    refine ⟨body, hproc, fun x args ds₀ =>
      (ht x args ds₀).conseq (fun ρ ds => ?_) (fun o _ ds' => hpost x args ds₀ _ ds')
        (hδ x args ds₀)⟩
    rw [mul_assoc]; exact Assn.mul_le_mul_of_le le_rfl (hpre x args ds₀)

/-- Enlarge the failure bound of `OMeetsP`. -/
theorem mono_bound {S : OSpec σ α} {δ δ' : α → List ℕ → σ → ENNReal} (hS : OMeetsP O w p f S δ)
    (hδ : ∀ x args ds, δ x args ds ≤ δ' x args ds) : OMeetsP O w p f S δ' :=
  hS.conseq (fun _ _ _ => Assn.le_mul_gc _) (fun _ _ _ _ _ => Assn.le_mul_gc _) hδ

/-- Extract the body `OTriP` of a normal procedure (`O.call f = none`). -/
theorem triP {S : OSpec σ α} {δ : α → List ℕ → σ → ENNReal} (hS : OMeetsP O w p f S δ)
    {body : Stmt} (hO : O.call f = none) (hproc : p.procs[f]? = some body) (x : α)
    (args : List ℕ) (ds₀ : σ) :
    OTriP O w p (fun ρ ds => ⌜ρ = argRegs args ∧ ds = ds₀⌝ * S.pre x args ds₀) body
      (fun o _ ds' => S.post x args ds₀ o.value ds') (δ x args ds₀) := by
  unfold OMeetsP at hS; rw [hO] at hS
  obtain ⟨body', hproc', ht⟩ := hS
  rw [hproc] at hproc'; cases hproc'; exact ht x args ds₀

/-- **Transfer between two oracles with the same `isPriv`** for any procedure that never reaches an
oracle index of either oracle. -/
theorem transfer {σ₁ σ₂ : Type} {O₁ : Oracle σ₁} {O₂ : Oracle σ₂}
    (hpriv : O₁.isPriv = O₂.isPriv) {S : Spec α} {δ : α → List ℕ → ENNReal}
    (ds₁ : σ₁) (hno₁ : p.NoOracle O₁ f) (hno₂ : p.NoOracle O₂ f)
    (hS : OMeetsP O₁ w p f (S.toOSpec σ₁) (fun x args _ => δ x args)) :
    OMeetsP O₂ w p f (S.toOSpec σ₂) (fun x args _ => δ x args) := by
  have hO₁ : O₁.call f = none := hno₁ f .refl
  have hO₂ : O₂.call f = none := hno₂ f .refl
  unfold OMeetsP at hS ⊢
  rw [hO₁] at hS; rw [hO₂]
  obtain ⟨body, hproc, ht⟩ := hS
  refine ⟨body, hproc, fun x args ds₂ => ?_⟩
  have hall : body.AllCalls p (fun g => O₁.call g = none ∧ O₂.call g = none) :=
    fun g hg k hgk => ⟨hno₁.body_allCalls hproc g hg k hgk, hno₂.body_allCalls hproc g hg k hgk⟩
  have h1 : OTriP O₁ w p (fun ρ ds => ⌜ds = ds₁⌝ * (⌜ρ = argRegs args⌝ * S.pre x args)) body
      (fun o _ _ => S.post x args o.value) (δ x args) := by
    refine (ht x args ds₁).conseq (fun ρ ds => ?_) (fun o _ ds' => ?_) le_rfl
    · rw [Assn.pure_and, mul_assoc]
      exact Assn.pure_mul_le.mpr fun hds => Assn.pure_mul_le.mpr fun hρ => by
        rw [mul_assoc]; exact Assn.le_pure_mul hρ (Assn.le_pure_mul hds (Assn.le_mul_gc _))
    · exact Assn.pure_mul_le.mpr fun _ => Assn.le_mul_gc _
  refine (h1.transfer hpriv ds₁ ds₂ hall).conseq (fun ρ ds => ?_)
    (fun _ _ _ => Assn.le_mul_gc _) le_rfl
  rw [Assn.pure_and, mul_assoc]
  exact Assn.pure_mul_le.mpr fun hρ => Assn.pure_mul_le.mpr fun hds => by
    rw [mul_assoc, mul_assoc]
    exact Assn.le_pure_mul hds (Assn.le_pure_mul hρ (Assn.le_mul_gc _))

end OMeetsP

/-- **Transfer from plain `MeetsP`** to `OMeetsP` under any oracle with `O.isPriv = fun _ => false`
when `f` never reaches an oracle index. -/
theorem MeetsP.toOracle {σ : Type} {α : Type u} {O : Oracle σ} (hpriv : O.isPriv = fun _ => false)
    {w : ℕ} {p : Program} {f : ℕ} {S : Spec α} {δ : α → List ℕ → ENNReal}
    (hno : p.NoOracle O f) (hS : MeetsP w p f S δ) :
    OMeetsP O w p f (S.toOSpec σ) (fun x args _ => δ x args) :=
  (meetsP_iff_omeetsP_none.mp hS).transfer hpriv.symm () (fun _ _ => rfl) hno

/-! ### Call rule -/

/-- **The call rule for `OTriP`**, uniform for both oracle procedures (`O.call f = some fn`) and
normal procedures (`O.call f = none`). -/
theorem OTriP.call {σ : Type} {α : Type u} {O : Oracle σ} {w : ℕ} {p : Program}
    {f r : ℕ} {args : List Expr} {S : OSpec σ α} {δ : α → List ℕ → σ → ENNReal}
    (hf : OMeetsP O w p f S δ) {x : α} {vs : List ℕ} {ρ : Regs} {ds : σ} {c : ℤ} {F : Assn}
    (hargs : EvalsArgsO O.isPriv w ρ (S.pre x vs ds * F) args vs) :
    OTriP O w p (fun ρ' ds' => ⌜ρ' = ρ ∧ ds' = ds⌝ * $ c * (S.pre x vs ds * F)) (.call r f args)
      (fun o ρ' ds' => ⨆ v, ⌜o = .normal ∧ ρ' = Function.update ρ r v⌝ *
        $ (c - (argsSize args + 1)) * (S.post x vs ds v ds' * F)) (δ x vs ds) := by
  unfold OMeetsP at hf
  cases hO : O.call f with
  | some fn =>
    rw [hO] at hf
    intro st ds₀ h hf' c₀ hpre hd hin hok hw
    refine coins_not_oEndsOk_of_forall (fun ω => ?_) _
    obtain ⟨⟨rfl, rfl⟩, hH⟩ := Assn.pure_credits_apply.mp hpre
    have hvs := hargs.eval rfl hH hok hin.of_union_left
    obtain ⟨hp, hF, cp, cF, hdpF, rfl, hc, hP, hFF⟩ := hH
    have hd' := Heap.disjoint_union_left.mp hd
    rw [Heap.union_assoc] at hin
    have hok' := Heap.addrOkO_union.mp hok
    have hvs_lt : ∀ v ∈ vs, v < 2 ^ w := evalArgsOut_lt hw.1 hw.2 hvs
    obtain ⟨v, ds', hfn, hv, h₁, c₁, hpost, hd₁, hin₁, hok₁, hk₁⟩ :=
      hf x vs ds₀ hp (hF.union hf') cp hP (Heap.disjoint_union_right.mpr ⟨hdpF, hd'.1⟩)
        hok'.1 st.mem hin hw.2 hvs_lt
    have hd₁' := Heap.disjoint_union_right.mp hd₁
    refine ⟨.normal, { st with regs := Function.update st.regs r v }, ds',
      argsSize args + 1, h₁.union hF, c₁ + cF + (c - (argsSize args + 1)),
      (runsO_call_oracle_iff hO).mpr ⟨vs, v, hvs, hfn, hv, rfl, rfl, rfl⟩, ?_,
      Heap.disjoint_union_left.mpr ⟨hd₁'.2, hd'.2⟩, by rwa [Heap.union_assoc],
      Heap.addrOkO_union.mpr ⟨hok₁, hok'.2⟩, by push_cast; omega⟩
    rw [Assn.iSup_mul, Assn.iSup_apply]
    refine ⟨v, Assn.pure_credits_mul_gc_apply ⟨rfl, rfl⟩ ?_⟩
    rw [mul_right_comm]
    exact Assn.mul_intro hd₁'.1 hpost hFF
  | none =>
    rw [hO] at hf
    obtain ⟨body, hproc, ht⟩ := hf
    refine (ht x vs ds).of_imp fun st ds₀ h hf' c₀ hpre hd hin hok hw => ?_
    obtain ⟨⟨rfl, rfl⟩, hH⟩ := Assn.pure_credits_apply.mp hpre
    have hvs := hargs.eval rfl hH hok hin.of_union_left
    obtain ⟨hp, hF, cp, cF, hdpF, rfl, hc, hP, hFF⟩ := hH
    have hd' := Heap.disjoint_union_left.mp hd
    rw [Heap.union_assoc] at hin
    have hok' := Heap.addrOkO_union.mp hok
    refine ⟨startState vs st.mem st.pos, ds₀, hp, hF.union hf', cp,
      Assn.pure_mul_apply.mpr ⟨⟨rfl, rfl⟩, hP⟩,
      Heap.disjoint_union_right.mpr ⟨hdpF, hd'.1⟩, hin, hok'.1,
      wordsOk_startState (evalArgsOut_lt hw.1 hw.2 hvs) hw.2, ?_⟩
    rintro ω ⟨o₁, st₁, ds₁, k₁, h₁, c₁, hrun₁, hq₁, hd₁, hin₁, hok₁, hk₁⟩
    have hd₁' := Heap.disjoint_union_right.mp hd₁
    refine ⟨.normal, { st₁ with regs := Function.update st.regs r o₁.value }, ds₁,
      argsSize args + k₁ + 1, h₁.union hF, c₁ + cF + (c - (argsSize args + 1)),
      (runsO_call_proc_iff hO).mpr ⟨vs, body, o₁, st₁, k₁, hvs, hproc, hrun₁, rfl, rfl, rfl⟩, ?_,
      Heap.disjoint_union_left.mpr ⟨hd₁'.2, hd'.2⟩, by rwa [Heap.union_assoc],
      Heap.addrOkO_union.mpr ⟨hok₁, hok'.2⟩, by push_cast; omega⟩
    rw [Assn.iSup_mul, Assn.iSup_apply]
    refine ⟨o₁.value, Assn.pure_credits_mul_gc_apply ⟨rfl, rfl⟩ ?_⟩
    rw [mul_right_comm]
    exact Assn.mul_intro hd₁'.1 hq₁ hFF

/-! ### Bridges to `RunsO` and `RunsToO` -/

/-- A good oracle end with the rest of memory as the frame, for one sequence `ω`. -/
theorem OEndsOk.runs {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program} {ω : ℕ → Bool}
    {s : Stmt} {Q : Outcome → Regs → σ → Assn} {st : State} {ds : σ} {h : Heap} {c : ℤ}
    (he : OEndsOk O w p ω s Q st ds (h.rest st.mem) c) (hQ : ∀ o ρ ds', Assn.NoDebt (Q o ρ ds'))
    (hw : WordsOk w st) :
    ∃ o st' ds' k h', RunsO O w p ω s st ds o st' ds' k ∧
      (∃ c', (Q o st'.regs ds' * Assn.gc) h' c') ∧
      h'.In st'.mem ∧ h'.AddrOkO O.isPriv w ∧ (∀ a, h a = none → h' a = none) ∧
      (∀ a, h a = none → st'.mem a = st.mem a) ∧ WordsOk w st' ∧ (k : ℤ) ≤ c := by
  obtain ⟨o, st', ds', k, h', c', hrun, hq, hd', hin', hok', hk⟩ := he
  obtain ⟨hsub, hsame⟩ := Heap.of_rest hd' hin'
  have hc' : 0 ≤ c' := ((hQ o st'.regs ds').mul Assn.noDebt_gc) h' c' hq
  exact ⟨o, st', ds', k, h', hrun, ⟨c', hq⟩, hin'.of_union_left, hok', hsub, hsame,
    (RunsO.wordsOk hrun hw).1, by omega⟩

/-- **Bridge 1.** A probabilistic oracle triple used from one start state and oracle state. -/
theorem OTriP.runs {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program} {P : Regs → σ → Assn}
    {s : Stmt} {Q : Outcome → Regs → σ → Assn} {δ : ENNReal} (ht : OTriP O w p P s Q δ)
    (hQ : ∀ o ρ ds', Assn.NoDebt (Q o ρ ds')) {st : State} {ds : σ} {h : Heap} {c : ℤ}
    (hP : P st.regs ds h c) (hin : h.In st.mem) (hok : h.AddrOkO O.isPriv w) (hw : WordsOk w st) :
    coins {ω | ¬ ∃ o st' ds' k h', RunsO O w p ω s st ds o st' ds' k ∧
      (∃ c', (Q o st'.regs ds' * Assn.gc) h' c') ∧ h'.In st'.mem ∧ h'.AddrOkO O.isPriv w ∧
      (∀ a, h a = none → h' a = none) ∧ (∀ a, h a = none → st'.mem a = st.mem a) ∧
      WordsOk w st' ∧ (k : ℤ) ≤ c} ≤ δ := by
  refine le_trans (measure_mono ?_)
    (ht st ds h (h.rest st.mem) c hP (Heap.disjoint_rest h st.mem) (Heap.in_union_rest hin) hok hw)
  exact fun ω hω (he : OEndsOk O w p ω s Q st ds (h.rest st.mem) c) => hω (he.runs hQ hw)

/-- **The probabilistic entry theorem under an oracle.** If procedure `0` meets
`entryOSpec O w T Good` except with probability `δ`, then on every valid input outside `O.isPriv`,
except with probability at most `δ input [input.length] ds₀`, `RunsToO` halts with an output and
final oracle state satisfying `Good` in at most `T input + 2` steps. -/
theorem runsToO_of_omeetsP_entry {σ : Type} {O : Oracle σ} (hO0 : O.call 0 = none)
    {w : ℕ} {p : Program} {T : List ℕ → ℕ} {Good : List ℕ → σ → List ℕ → σ → Prop}
    {δ : List ℕ → List ℕ → σ → ENNReal}
    (hp : OMeetsP O w p 0 (entryOSpec O w T Good) δ) {input : List ℕ}
    (hlen : input.length < 2 ^ w) (hwords : ∀ x ∈ input, x < 2 ^ w)
    (hpriv_in : ∀ a < input.length, O.isPriv a = false) (ds₀ : σ) :
    coins {ω | ¬ ∃ out ds' cost, RunsToO O w p ds₀ input ω out ds' cost ∧
      Good input ds₀ out ds' ∧ cost ≤ T input + 2} ≤ δ input [input.length] ds₀ := by
  unfold OMeetsP at hp
  rw [hO0] at hp
  obtain ⟨body, hproc, ht⟩ := hp
  obtain ⟨h₁, hl₁, hin₁, hok₁⟩ :=
    Assn.exists_list_of_listAt (w := w) (listAt_initMem input) (by simp; omega)
  let S_free : Set ℕ := {a | input.length ≤ a ∧ a < 2 ^ w ∧ O.isPriv a = false}
  let h₂ : Heap := Heap.restrict S_free (fun _ => 0)
  have hd₁₂ : h₁.Disjoint h₂ := by
    intro a
    by_cases ha : a < input.length
    · right; simp [h₂, Heap.restrict, S_free]; omega
    · left
      by_contra hne
      have hmem := Assn.list_dom hl₁ (b := a) hne
      omega
  have hokO₁ : h₁.AddrOkO O.isPriv w := by
    intro a v ha
    have hmem := Assn.list_dom hl₁ (b := a) (by simp [ha])
    exact ⟨hok₁ a v ha, hpriv_in a (by omega)⟩
  have hokO₂ : h₂.AddrOkO O.isPriv w := by
    intro a v ha
    by_cases hS : a ∈ S_free
    · exact ⟨hS.2.1, hS.2.2⟩
    · simp [h₂, Heap.restrict, hS] at ha
  have hin₂ : h₂.In (initMem input) := by
    refine Heap.in_restrict.mpr fun a ha => ?_
    exact zeroFrom_initMem input a ha.1
  have hcells : Assn.cells S_free (fun _ => 0) h₂ 0 := ⟨rfl, rfl⟩
  have hmem : ∀ a, initMem input a < 2 ^ w := by
    intro a
    simp only [initMem]
    rcases Nat.lt_or_ge a input.length with ha | ha
    · rw [List.getD_eq_getElem _ _ ha]; exact hwords _ (List.getElem_mem ha)
    · rw [List.getD_eq_default _ _ ha]; exact Nat.two_pow_pos w
  have hpre : (⌜argRegs [input.length] = argRegs [input.length] ∧ ds₀ = ds₀⌝ *
      (entryOSpec O w T Good).pre input [input.length] ds₀) (h₁.union h₂) (T input) := by
    refine Assn.pure_mul_apply.mpr ⟨⟨rfl, rfl⟩, Assn.pure_credits_apply.mpr ⟨rfl, ?_⟩⟩
    rw [sub_self]
    exact Assn.mul_intro hd₁₂ hl₁ hcells
  refine le_trans (measure_mono ?_)
    ((ht input [input.length] ds₀).runs
      (fun _ _ _ => Assn.noDebt_iSup fun _ => (Assn.noDebt_pure _).mul (Assn.noDebt_list _ _))
      (st := startState [input.length] (initMem input) 0) hpre
      ((Heap.in_union hd₁₂).mpr ⟨hin₁, hin₂⟩) (Heap.addrOkO_union.mpr ⟨hokO₁, hokO₂⟩)
      (wordsOk_startState (by simpa using hlen) hmem))
  intro ω hω hend
  apply hω
  obtain ⟨o, st', ds', k, h', hrun, ⟨c', hq⟩, hin', hok', -, -, -, hk⟩ := hend
  obtain ⟨h_out, h_gc, c₁, c₂, hd, rfl, -, hpost, -⟩ := hq
  obtain ⟨out, hout⟩ := (Assn.iSup_apply _ _ _).mp hpost
  obtain ⟨⟨hv, hgood⟩, hlo⟩ := Assn.pure_mul_apply.mp hout
  have hat : ListAt st'.mem 0 out := Assn.listAt_of_list hlo ((Heap.in_union hd).mp hin').1
  have hok_out : h_out.AddrOkO O.isPriv w := (Heap.addrOkO_union.mp hok').1
  refine ⟨out, ds', argsSize [.const input.length] + k + 1, ?_, hgood, ?_⟩
  · refine runsToO_iff_exists_runsO.mpr ⟨.normal,
      { st' with regs := Function.update (fun _ => 0) 0 o.value },
      (runsO_call_proc_iff hO0).mpr ⟨[input.length], body, o, st', k,
        by simp [evalArgsOut, Expr.evalOut, hlen], hproc, hrun, rfl, rfl, rfl⟩, ?_, ?_⟩
    · simp only [Function.update_self, List.all_eq_true, List.mem_range, Bool.not_eq_true']
      intro i hi
      rw [hv] at hi
      obtain ⟨g₁, g₂, _, _, _, rfl, -, ⟨rfl, -⟩, -⟩ :=
        Assn.list_le_pointsTo hi h_out c₁ hlo
      have hok_g₁ := (Heap.addrOkO_union.mp hok_out).1
      simpa using (Heap.addrOkO_single.mp hok_g₁).2
    · simp only [Function.update_self]
      refine List.ext_getElem (by simp [hv]) fun i hi _ => ?_
      simp only [List.getElem_map, List.getElem_range]
      simpa using (hat i hi).symm
  · simp only [argsSize, Expr.size]; omega

/-- Whole-program probabilistic entry theorem when `O.isPriv = fun _ => false`, using
`entryOSpecFull`. -/
theorem runsToO_of_omeetsP_entryFull {σ : Type} {O : Oracle σ}
    (hpriv : O.isPriv = fun _ => false) (hO0 : O.call 0 = none)
    {w : ℕ} {p : Program} {T : List ℕ → ℕ} {Good : List ℕ → σ → List ℕ → σ → Prop}
    {δ : List ℕ → List ℕ → σ → ENNReal}
    (hp : OMeetsP O w p 0 (entryOSpecFull w T Good) δ)
    {input : List ℕ} (hlen : input.length < 2 ^ w) (hwords : ∀ x ∈ input, x < 2 ^ w)
    (ds₀ : σ) :
    coins {ω | ¬ ∃ out ds' cost, RunsToO O w p ds₀ input ω out ds' cost ∧
      Good input ds₀ out ds' ∧ cost ≤ T input + 2} ≤ δ input [input.length] ds₀ := by
  refine runsToO_of_omeetsP_entry hO0 ?_ hlen hwords (fun _ _ => by simp [hpriv]) ds₀
  refine hp.conseq (fun x args ds => ?_) (fun _ _ _ _ _ => Assn.le_mul_gc _) (fun _ _ _ => le_rfl)
  simp only [entryOSpec, entryOSpecFull, hpriv]
  refine le_trans ?_ (Assn.le_mul_gc _)
  refine Assn.pure_credits_mono id rfl fun _ => Assn.mul_le_mul_of_le le_rfl ?_
  intro h c hc
  obtain ⟨rfl, rfl⟩ := hc
  have hset : {a | x.length ≤ a ∧ a < 2 ^ w ∧ True} =
      Set.Ico x.length (x.length + (2 ^ w - x.length)) := by
    ext a; simp only [Set.mem_ofPred_eq, Set.mem_Ico, and_true]; omega
  rw [hset]
  exact (Assn.free_eq_cells x.length (2 ^ w - x.length)).symm ▸ ⟨rfl, rfl⟩

end WordRAM
