module

public import WordRAM.Sep.OracleTri
public import WordRAM.Sep.Spec
public import WordRAM.Sep.CostSpec
public import WordRAM.Sep.Entry
public import WordRAM.Sep.Layouts

/-!
# Oracle procedure specifications, call rule, transfer theorems, and entry

This file defines procedure specifications and proofs under an oracle `O : Oracle σ`:

* `OSpec σ α`: specification of a procedure with named values `x : α`. `pre x args ds` depends on
  the pre-call oracle state `ds`, and `post x args ds v ds'` relates `ds`, the returned value `v`,
  and the post-call oracle state `ds'`.
* `Spec.toOSpec`: lifts any standard `Spec α` to an `OSpec σ α` preserving `ds` without changing `α`.
* `OMeets O w p f S`: holds both for normal procedures (`O.call f = none`, via `OTri` on
  `p.procs[f]?`) and for oracle procedures (`O.call f = some fn`, at zero body cost).
* **Oracle call rule (`OMeets.of_oracle`, `OMeets.of_oracle_pure`, `OTri.call`):** a pure contract
  on `fn` yields `OMeets O w p f S`, which `OTri.call` invokes at cost `argsSize args + 1`.
* **Transfer theorems (`OTri.transfer`, `OMeets.transfer`, `Tri.toOracle`, `Meets.toOracle`):**
  non-oracle procedures transfer between oracles with the same `isPriv`, and existing `Meets`
  proofs transfer directly to any oracle with `O.isPriv = fun _ => false`.
* **Recursion, adequacy, big-O cost, and entry:** `omeets_of_rec`, `omeets_of_below`, `OTri.runs`,
  `OMeetsO`, `entryOSpec`, `runsToO_of_omeets_entry`, and `runsToO_of_omeets_entryFull`.
-/

@[expose] public section

open WordRAM.Sep

namespace WordRAM

universe u v

/-! ### Oracle specifications -/

/-- Specification of a procedure under an oracle with state `σ`.
* `pre x args ds`: owned cells and credits before the call, given oracle state `ds`.
* `post x args ds v ds'`: owned cells and credits after returning `v` in oracle state `ds'`. -/
structure OSpec (σ : Type) (α : Type u) where
  pre : α → List ℕ → σ → Assn
  post : α → List ℕ → σ → ℕ → σ → Assn

/-- Lift a standard `Spec α` to an `OSpec σ α` that leaves the oracle state unchanged. -/
def Spec.toOSpec {α : Type u} (S : Spec α) (σ : Type) : OSpec σ α where
  pre x args _ := S.pre x args
  post x args ds v ds' := ⌜ds' = ds⌝ * S.post x args v

/-- A pure specification for an oracle procedure: owns no memory and holds no credits, so calls
cost only `argsSize args + 1`. -/
def OSpec.ofOraclePure {σ : Type} {α : Type u}
    (P : α → List ℕ → σ → Prop) (Q : α → List ℕ → σ → ℕ → σ → Prop) : OSpec σ α where
  pre x args ds := ⌜P x args ds⌝
  post x args ds v ds' := ⌜Q x args ds v ds'⌝

/-- Add `T x args` credits to the precondition of an `OSpec`. -/
def OSpec.withCost {σ : Type} {α : Type u} (S : OSpec σ α) (T : α → List ℕ → ℕ) : OSpec σ α where
  pre x args ds := S.pre x args ds * $ (T x args : ℤ)
  post := S.post

/-- Restrict an `OSpec` to calls of measure below `n`. -/
def OSpec.below {σ : Type} {α : Type u} (S : OSpec σ α) (μ : α → List ℕ → ℕ) (n : ℕ) :
    OSpec σ α where
  pre x args ds := ⌜μ x args < n⌝ * S.pre x args ds
  post := S.post

/-! ### Procedure satisfaction `OMeets` -/

/-- Procedure `f` of `p` meets `S` under oracle `O` at word size `w`.
* If `O.call f = some fn` (an oracle procedure), `fn` must answer valid calls in `0` body steps
  (so the caller pays only `argsSize args + 1`) while leaving memory unchanged.
* If `O.call f = none` (a normal procedure), `p.procs[f]? = some body` must satisfy `OTri`. -/
def OMeets {σ : Type} {α : Type u} (O : Oracle σ) (w : ℕ) (p : Program) (f : ℕ)
    (S : OSpec σ α) : Prop :=
  match O.call f with
  | some fn =>
    ∀ x args ds h hf c, S.pre x args ds h c → h.Disjoint hf → h.AddrOkO O.isPriv w →
      ∀ mem, (h.union hf).In mem → (∀ a, mem a < 2 ^ w) → (∀ a ∈ args, a < 2 ^ w) →
      ∃ u ds', fn ds args = some (u, ds') ∧ u < 2 ^ w ∧
        ∃ h' c', (S.post x args ds u ds' * Assn.gc) h' c' ∧
          h'.Disjoint hf ∧ (h'.union hf).In mem ∧ h'.AddrOkO O.isPriv w ∧ c' ≤ c
  | none =>
    ∃ body, p.procs[f]? = some body ∧ ∀ x args ds₀,
      OTri O w p (fun ρ ds => ⌜ρ = argRegs args ∧ ds = ds₀⌝ * S.pre x args ds₀) body
        (fun o _ ds' => S.post x args ds₀ o.value ds')

/-- For `Oracle.none`, `OMeets` on `S.toOSpec Unit` is equivalent to `Meets`. -/
theorem meets_iff_omeets_none {α : Type u} {w : ℕ} {p : Program} {f : ℕ} {S : Spec α} :
    Meets w p f S ↔ OMeets Oracle.none w p f (S.toOSpec Unit) := by
  simp only [Meets, OMeets, Oracle.none_call, Spec.toOSpec]
  constructor
  · rintro ⟨body, hproc, ht⟩
    refine ⟨body, hproc, fun x args _ => ?_⟩
    have htri := tri_iff_otri_none.mp (ht x args)
    refine htri.conseq (fun ρ ds => ?_) (fun o ρ ds => ?_)
    · rw [Assn.pure_and, mul_assoc]
      exact Assn.pure_mul_le.mpr fun hρ => Assn.pure_mul_le.mpr fun _ => by
        rw [mul_assoc]; exact Assn.le_pure_mul hρ (Assn.le_mul_gc _)
    · rw [mul_assoc]; exact Assn.le_pure_mul trivial (Assn.le_mul_gc _)
  · rintro ⟨body, hproc, ht⟩
    refine ⟨body, hproc, fun x args => tri_iff_otri_none.mpr ?_⟩
    refine (ht x args ()).conseq (fun ρ ds => ?_) (fun o ρ ds => ?_)
    · exact Assn.pure_mul_le.mpr fun hρ => by
        rw [mul_assoc]
        exact Assn.le_pure_mul (And.intro hρ trivial) (Assn.le_mul_gc _)
    · exact Assn.pure_mul_le.mpr fun _ => Assn.le_mul_gc _

namespace OMeets

variable {σ : Type} {α : Type u} {O : Oracle σ} {w : ℕ} {p : Program} {f : ℕ}

/-- Build `OMeets` for a non-oracle procedure from its body triple. -/
theorem of_body {S : OSpec σ α} {body : Stmt} (hO : O.call f = none)
    (hproc : p.procs[f]? = some body)
    (ht : ∀ x args ds₀,
      OTri O w p (fun ρ ds => ⌜ρ = argRegs args ∧ ds = ds₀⌝ * S.pre x args ds₀) body
        (fun o _ ds' => S.post x args ds₀ o.value ds')) :
    OMeets O w p f S := by
  simp only [OMeets, hO]
  exact ⟨body, hproc, ht⟩

/-- **Call rule for oracle procedures (general heap-preserving form).**
From a contract on the oracle function `fn` (with `O.call f = some fn`), obtain `OMeets O w p f S`
at zero body cost (so each call costs `argsSize args + 1`). -/
theorem of_oracle {fn : σ → List ℕ → Option (ℕ × σ)} {S : OSpec σ α}
    (hO : O.call f = some fn)
    (hspec : ∀ x args ds h c, S.pre x args ds h c → h.AddrOkO O.isPriv w →
      (∀ a ∈ args, a < 2 ^ w) →
      ∃ u ds', fn ds args = some (u, ds') ∧ u < 2 ^ w ∧
        (S.post x args ds u ds' * Assn.gc) h c) :
    OMeets O w p f S := by
  simp only [OMeets, hO]
  intro x args ds h hf c hpre hd hok mem hin _ hargs
  obtain ⟨u, ds', hfn, hu, hpost⟩ := hspec x args ds h c hpre hok hargs
  exact ⟨u, ds', hfn, hu, h, c, hpost, hd, hin, hok, le_rfl⟩

/-- **Call rule for oracle procedures (pure form).**
From a pure precondition `P` and postcondition `Q` on `fn`, obtain `OMeets` for
`OSpec.ofOraclePure P Q` at cost `argsSize args + 1`. -/
theorem of_oracle_pure {fn : σ → List ℕ → Option (ℕ × σ)}
    {P : α → List ℕ → σ → Prop} {Q : α → List ℕ → σ → ℕ → σ → Prop}
    (hO : O.call f = some fn)
    (hfn : ∀ x args ds, (∀ a ∈ args, a < 2 ^ w) → P x args ds →
      ∃ u ds', fn ds args = some (u, ds') ∧ u < 2 ^ w ∧ Q x args ds u ds') :
    OMeets O w p f (OSpec.ofOraclePure P Q) := by
  refine of_oracle hO fun x args ds h c hpre _ hargs => ?_
  obtain ⟨hP, rfl, rfl⟩ := hpre
  obtain ⟨u, ds', hcall, hu, hQ⟩ := hfn x args ds hargs hP
  exact ⟨u, ds', hcall, hu, Assn.le_mul_gc _ _ _ ⟨hQ, rfl, rfl⟩⟩

/-- Consequence for oracle specifications. -/
theorem conseq {S S' : OSpec σ α} (hS : OMeets O w p f S)
    (hpre : ∀ x args ds, S'.pre x args ds ≤ S.pre x args ds * Assn.gc)
    (hpost : ∀ x args ds v ds', S.post x args ds v ds' ≤ S'.post x args ds v ds' * Assn.gc) :
    OMeets O w p f S' := by
  cases hO : O.call f with
  | some fn =>
    simp only [OMeets, hO] at hS ⊢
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
    simp only [OMeets, hO] at hS ⊢
    obtain ⟨body, hproc, ht⟩ := hS
    refine ⟨body, hproc, fun x args ds₀ => (ht x args ds₀).conseq (fun ρ ds => ?_)
      fun o _ ds' => hpost x args ds₀ o.value ds'⟩
    rw [mul_assoc]; exact Assn.mul_le_mul_of_le le_rfl (hpre x args ds₀)

/-- Weakening an oracle specification, possibly changing the named-value type `α`. -/
theorem weaken {β : Type v} {S : OSpec σ α} {S' : OSpec σ β} (hS : OMeets O w p f S)
    (H : ∀ y args ds, (∀ a ∈ args, a < 2 ^ w) → ∀ h c, h.AddrOkO O.isPriv w → S'.pre y args ds h c →
      ∃ x, S.pre x args ds h c ∧
        ∀ u ds', S.post x args ds u ds' ≤ S'.post y args ds u ds' * Assn.gc) :
    OMeets O w p f S' := by
  cases hO : O.call f with
  | some fn =>
    simp only [OMeets, hO] at hS ⊢
    intro y args ds h hf c hpre hd hok mem hin hmem hargs
    obtain ⟨x, hx, hpost⟩ := H y args ds hargs h c hok hpre
    obtain ⟨u, ds', hfn, hu, h', c', hq, rest⟩ :=
      hS x args ds h hf c hx hd hok mem hin hmem hargs
    refine ⟨u, ds', hfn, hu, h', c', ?_, rest⟩
    rw [← Assn.mul_gc_mul_gc]
    exact Assn.mul_le_mul_of_le (hpost u ds') le_rfl _ _ hq
  | none =>
    simp only [OMeets, hO] at hS ⊢
    obtain ⟨body, hproc, ht⟩ := hS
    refine ⟨body, hproc, fun y args ds₀ => ?_⟩
    intro st ds ω h hf c hpre hd hin hok hw
    obtain ⟨⟨hρ, hds⟩, hpre⟩ := Assn.pure_mul_apply.mp hpre
    have hargs : ∀ a ∈ args, a < 2 ^ w := by
      intro a ha
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      have := (hρ ▸ hw.1) i
      rwa [argRegs, List.getD_eq_getElem _ _ hi] at this
    obtain ⟨x, hx, hpost⟩ := H y args ds₀ hargs h c hok hpre
    obtain ⟨o, st', ds', k, h', c', hrun, hq, rest⟩ :=
      ht x args ds₀ st ds ω h hf c (Assn.pure_mul_apply.mpr ⟨⟨hρ, hds⟩, hx⟩) hd hin hok hw
    refine ⟨o, st', ds', k, h', c', hrun, ?_, rest⟩
    rw [← Assn.mul_gc_mul_gc]
    exact Assn.mul_le_mul_of_le (hpost o.value ds') le_rfl _ _ hq

/-- Extract the body triple of a non-oracle procedure satisfying `OMeets`. -/
theorem tri {S : OSpec σ α} (hS : OMeets O w p f S) (hO : O.call f = none)
    {body : Stmt} (hproc : p.procs[f]? = some body) (x : α) (args : List ℕ) (ds₀ : σ) :
    OTri O w p (fun ρ ds => ⌜ρ = argRegs args ∧ ds = ds₀⌝ * S.pre x args ds₀) body
      (fun o _ ds' => S.post x args ds₀ o.value ds') := by
  simp only [OMeets, hO] at hS
  obtain ⟨body', hproc', ht⟩ := hS
  rw [hproc] at hproc'; cases hproc'; exact ht x args ds₀

end OMeets

/-! ### The unified call rule `OTri.call` -/

/-- **The call rule under an oracle.** Works uniformly whether `f` is a normal procedure
(`O.call f = none`) or an oracle procedure (`O.call f = some fn`). Pays `argsSize args + 1` from
the caller's credits `c`; the callee's steps (0 for an oracle) are paid from `S.pre x vs ds`. -/
theorem OTri.call {σ : Type} {α : Type u} {O : Oracle σ} {w : ℕ} {p : Program} {f r : ℕ}
    {args : List Expr} {S : OSpec σ α} (hf : OMeets O w p f S) {x : α} {vs : List ℕ}
    {ρ : Regs} {ds : σ} {c : ℤ} {F : Assn}
    (hargs : EvalsArgsO O.isPriv w ρ (S.pre x vs ds * F) args vs) :
    OTri O w p (fun ρ' ds' => ⌜ρ' = ρ ∧ ds' = ds⌝ * $ c * (S.pre x vs ds * F)) (.call r f args)
      (fun o ρ' ds' => ⨆ v, ⌜o = .normal ∧ ρ' = Function.update ρ r v⌝ *
        $ (c - (argsSize args + 1)) * (S.post x vs ds v ds' * F)) := by
  intro st ds₀ ω h hf' c₀ hpre hd hin hok hw
  obtain ⟨⟨rfl, rfl⟩, hH⟩ := Assn.pure_credits_apply.mp hpre
  have hvs := hargs.eval rfl hH hok hin.of_union_left
  obtain ⟨hp, hF, cp, cF, hdpF, rfl, hc, hP, hFF⟩ := hH
  have hd' := Heap.disjoint_union_left.mp hd
  rw [Heap.union_assoc] at hin
  have hok' := Heap.addrOkO_union.mp hok
  cases hO : O.call f with
  | some fn =>
    simp only [OMeets, hO] at hf
    obtain ⟨u, ds', hfn, hu, h₁, c₁, hq₁, hd₁, hin₁, hok₁, hk₁⟩ :=
      hf x vs ds₀ hp (hF.union hf') cp hP (Heap.disjoint_union_right.mpr ⟨hdpF, hd'.1⟩)
        hok'.1 st.mem hin hw.2 (evalArgsOut_lt hw.1 hw.2 hvs)
    have hd₁' := Heap.disjoint_union_right.mp hd₁
    refine ⟨.normal, { st with regs := Function.update st.regs r u }, ds', argsSize args + 1,
      h₁.union hF, c₁ + cF + (c - (argsSize args + 1)),
      (runsO_call_oracle_iff hO).mpr ⟨vs, u, hvs, hfn, hu, rfl, rfl, rfl⟩, ?_,
      Heap.disjoint_union_left.mpr ⟨hd₁'.2, hd'.2⟩, by rwa [Heap.union_assoc],
      Heap.addrOkO_union.mpr ⟨hok₁, hok'.2⟩, by push_cast; omega⟩
    rw [Assn.iSup_mul, Assn.iSup_apply]
    refine ⟨u, Assn.pure_credits_mul_gc_apply ⟨rfl, rfl⟩ ?_⟩
    rw [mul_right_comm]
    exact Assn.mul_intro hd₁'.1 hq₁ hFF
  | none =>
    simp only [OMeets, hO] at hf
    obtain ⟨body, hproc, ht⟩ := hf
    obtain ⟨o₁, st₁, ds', k₁, h₁, c₁, hrun₁, hq₁, hd₁, hin₁, hok₁, hk₁⟩ :=
      ht x vs ds₀ (startState vs st.mem st.pos) ds₀ ω hp (hF.union hf') cp
        (Assn.pure_mul_apply.mpr ⟨⟨rfl, rfl⟩, hP⟩)
        (Heap.disjoint_union_right.mpr ⟨hdpF, hd'.1⟩) hin
        hok'.1 (wordsOk_startState (evalArgsOut_lt hw.1 hw.2 hvs) hw.2)
    have hd₁' := Heap.disjoint_union_right.mp hd₁
    refine ⟨.normal, { st₁ with regs := Function.update st.regs r o₁.value }, ds',
      argsSize args + k₁ + 1, h₁.union hF, c₁ + cF + (c - (argsSize args + 1)),
      (runsO_call_proc_iff hO).mpr ⟨vs, body, o₁, st₁, k₁, hvs, hproc, hrun₁, rfl, rfl, rfl⟩, ?_,
      Heap.disjoint_union_left.mpr ⟨hd₁'.2, hd'.2⟩, by rwa [Heap.union_assoc],
      Heap.addrOkO_union.mpr ⟨hok₁, hok'.2⟩, by push_cast; omega⟩
    rw [Assn.iSup_mul, Assn.iSup_apply]
    refine ⟨o₁.value, Assn.pure_credits_mul_gc_apply ⟨rfl, rfl⟩ ?_⟩
    rw [mul_right_comm]
    exact Assn.mul_intro hd₁'.1 hq₁ hFF

/-- Call rule with arguments evaluated under the caller's atoms `H`. -/
theorem OTri.call_of_le {σ : Type} {α : Type*} {O : Oracle σ} {w : ℕ} {p : Program} {f r : ℕ}
    {args : List Expr} {S : OSpec σ α} (hf : OMeets O w p f S) {x : α} {vs : List ℕ}
    {ρ : Regs} {ds : σ} {c : ℤ} {H F : Assn}
    (hargs : EvalsArgsO O.isPriv w ρ H args vs) (hle : H ≤ S.pre x vs ds * F * Assn.gc) :
    OTri O w p (fun ρ' ds' => ⌜ρ' = ρ ∧ ds' = ds⌝ * $ c * H) (.call r f args)
      (fun o ρ' ds' => ⨆ v, ⌜o = .normal ∧ ρ' = Function.update ρ r v⌝ *
        $ (c - (argsSize args + 1)) * (S.post x vs ds v ds' * F)) := by
  intro st ds₀ ω h hf' c₀ hpre hd hin hok hw
  obtain ⟨⟨rfl, rfl⟩, hH⟩ := Assn.pure_credits_apply.mp hpre
  have hvs := hargs.eval rfl hH hok hin.of_union_left
  obtain ⟨hPF, hg, cPF, cg, hdPFg, rfl, hc, hPFa, hcg⟩ := hle _ _ hH
  obtain ⟨hp, hF, cp, cF, hdpF, rfl, hc', hP, hFF⟩ := hPFa
  have hd1 := Heap.disjoint_union_left.mp hd
  have hd2 := Heap.disjoint_union_left.mp hd1.1
  have hdg := Heap.disjoint_union_left.mp hdPFg
  have hok1 := Heap.addrOkO_union.mp hok
  have hok2 := Heap.addrOkO_union.mp hok1.1
  have hd_frame : hp.Disjoint (hF.union (hg.union hf')) :=
    Heap.disjoint_union_right.mpr ⟨hdpF, Heap.disjoint_union_right.mpr ⟨hdg.1, hd2.1⟩⟩
  have hin_frame : (hp.union (hF.union (hg.union hf'))).In st.mem := by
    rwa [← Heap.union_assoc, ← Heap.union_assoc]
  cases hO : O.call f with
  | some fn =>
    simp only [OMeets, hO] at hf
    obtain ⟨u, ds', hfn, hu, h₁, c₁, hq₁, hd₁, hin₁, hok₁, hk₁⟩ :=
      hf x vs ds₀ hp (hF.union (hg.union hf')) cp hP hd_frame hok2.1 st.mem hin_frame hw.2
        (evalArgsOut_lt hw.1 hw.2 hvs)
    have hd₁a := Heap.disjoint_union_right.mp hd₁
    have hd₁b := Heap.disjoint_union_right.mp hd₁a.2
    refine ⟨.normal, { st with regs := Function.update st.regs r u }, ds', argsSize args + 1,
      (h₁.union hF).union hg, c₁ + cF + cg + (c - (argsSize args + 1)),
      (runsO_call_oracle_iff hO).mpr ⟨vs, u, hvs, hfn, hu, rfl, rfl, rfl⟩, ?_,
      Heap.disjoint_union_left.mpr ⟨Heap.disjoint_union_left.mpr ⟨hd₁b.2, hd2.2⟩, hd1.2⟩,
      by rwa [Heap.union_assoc, Heap.union_assoc],
      Heap.addrOkO_union.mpr ⟨Heap.addrOkO_union.mpr ⟨hok₁, hok2.2⟩, hok1.2⟩,
      by push_cast; omega⟩
    rw [Assn.iSup_mul, Assn.iSup_apply]
    refine ⟨u, ?_⟩
    have h1F : (S.post x vs ds₀ u ds' * F * Assn.gc) (h₁.union hF) (c₁ + cF) := by
      rw [mul_right_comm]; exact Assn.mul_intro hd₁a.1 hq₁ hFF
    have h1Fg := Assn.mul_gc_union h1F (Heap.disjoint_union_left.mpr ⟨hd₁b.1, hdg.2⟩) hcg
    simpa [add_assoc, add_comm, add_left_comm] using
      Assn.pure_credits_mul_gc_apply (φ := Outcome.normal = .normal ∧
        Function.update st.regs r u = Function.update st.regs r u)
        (z := c - (argsSize args + 1)) ⟨rfl, rfl⟩ h1Fg
  | none =>
    simp only [OMeets, hO] at hf
    obtain ⟨body, hproc, ht⟩ := hf
    obtain ⟨o₁, st₁, ds', k₁, h₁, c₁, hrun₁, hq₁, hd₁, hin₁, hok₁, hk₁⟩ :=
      ht x vs ds₀ (startState vs st.mem st.pos) ds₀ ω hp (hF.union (hg.union hf')) cp
        (Assn.pure_mul_apply.mpr ⟨⟨rfl, rfl⟩, hP⟩) hd_frame hin_frame hok2.1
        (wordsOk_startState (evalArgsOut_lt hw.1 hw.2 hvs) hw.2)
    have hd₁a := Heap.disjoint_union_right.mp hd₁
    have hd₁b := Heap.disjoint_union_right.mp hd₁a.2
    refine ⟨.normal, { st₁ with regs := Function.update st.regs r o₁.value }, ds',
      argsSize args + k₁ + 1, (h₁.union hF).union hg, c₁ + cF + cg + (c - (argsSize args + 1)),
      (runsO_call_proc_iff hO).mpr ⟨vs, body, o₁, st₁, k₁, hvs, hproc, hrun₁, rfl, rfl, rfl⟩, ?_,
      Heap.disjoint_union_left.mpr ⟨Heap.disjoint_union_left.mpr ⟨hd₁b.2, hd2.2⟩, hd1.2⟩,
      by rwa [Heap.union_assoc, Heap.union_assoc],
      Heap.addrOkO_union.mpr ⟨Heap.addrOkO_union.mpr ⟨hok₁, hok2.2⟩, hok1.2⟩,
      by push_cast; omega⟩
    rw [Assn.iSup_mul, Assn.iSup_apply]
    refine ⟨o₁.value, ?_⟩
    have h1F : (S.post x vs ds₀ o₁.value ds' * F * Assn.gc) (h₁.union hF) (c₁ + cF) := by
      rw [mul_right_comm]; exact Assn.mul_intro hd₁a.1 hq₁ hFF
    have h1Fg := Assn.mul_gc_union h1F (Heap.disjoint_union_left.mpr ⟨hd₁b.1, hdg.2⟩) hcg
    simpa [add_assoc, add_comm, add_left_comm] using
      Assn.pure_credits_mul_gc_apply (φ := Outcome.normal = .normal ∧
        Function.update st.regs r o₁.value = Function.update st.regs r o₁.value)
        (z := c - (argsSize args + 1)) ⟨rfl, rfl⟩ h1Fg

/-! ### Recursive procedures under an oracle -/

theorem omeets_of_rec {σ : Type} {α : Type u} {O : Oracle σ} {w : ℕ} {p : Program} {f : ℕ}
    {S : OSpec σ α} {body : Stmt} (μ : α → List ℕ → ℕ) (hO : O.call f = none)
    (hproc : p.procs[f]? = some body)
    (hbody : ∀ n, OMeets O w p f (S.below μ n) → ∀ x args ds₀, μ x args = n →
      OTri O w p (fun ρ ds => ⌜ρ = argRegs args ∧ ds = ds₀⌝ * S.pre x args ds₀) body
        (fun o _ ds' => S.post x args ds₀ o.value ds')) :
    OMeets O w p f S := by
  have reorder : ∀ (n : ℕ) x args ds₀ ρ ds,
      ⌜ρ = argRegs args ∧ ds = ds₀⌝ * (S.below μ n).pre x args ds₀ ≤
      ⌜μ x args < n⌝ * (⌜ρ = argRegs args ∧ ds = ds₀⌝ * S.pre x args ds₀) :=
    fun _ _ _ _ _ _ => le_of_eq (mul_left_comm _ _ _)
  have hall : ∀ n, OMeets O w p f (S.below μ n) := by
    intro n
    induction n with
    | zero =>
      exact OMeets.of_body hO hproc fun x args ds₀ => OTri.mono_pre
        (OTri.pure_pre fun h => absurd h (Nat.not_lt_zero _)) (reorder 0 x args ds₀)
    | succ n ih =>
      refine OMeets.of_body hO hproc fun x args ds₀ => OTri.mono_pre ?_ (reorder (n + 1) x args ds₀)
      refine OTri.pure_pre fun hlt => hbody (μ x args) ?_ x args ds₀ rfl
      refine ih.conseq (fun x' args' ds' => ?_) (fun _ _ _ _ _ => Assn.le_mul_gc _)
      refine le_trans ?_ (Assn.le_mul_gc _)
      exact Assn.pure_mul_le.mpr fun h => Assn.le_pure_mul (by omega) le_rfl
  refine OMeets.of_body hO hproc fun x args ds₀ => ?_
  refine ((hall (μ x args + 1)).tri hO hproc x args ds₀).mono_pre fun ρ ds => ?_
  exact le_trans (Assn.le_pure_mul (Nat.lt_succ_self _) le_rfl) (le_of_eq (mul_left_comm _ _ _))

theorem omeets_of_below {σ : Type} {α : Type u} {O : Oracle σ} {w : ℕ} {p : Program} {f : ℕ}
    {S : OSpec σ α} {body : Stmt} (μ : α → List ℕ → ℕ) (hO : O.call f = none)
    (hproc : p.procs[f]? = some body)
    (hstep : ∀ N, OMeets O w p f (S.below μ N) → OMeets O w p f (S.below μ (N + 1))) :
    OMeets O w p f S := by
  have hall : ∀ N, OMeets O w p f (S.below μ N) := by
    intro N
    induction N with
    | zero =>
      exact OMeets.of_body hO hproc fun x args ds₀ => OTri.mono_pre
        (OTri.pure_pre fun h => absurd h (Nat.not_lt_zero _))
        fun _ _ => le_of_eq (mul_left_comm _ _ _)
    | succ N ih => exact hstep N ih
  refine OMeets.of_body hO hproc fun x args ds₀ => ?_
  refine ((hall (μ x args + 1)).tri hO hproc x args ds₀).mono_pre fun ρ ds => ?_
  exact le_trans (Assn.le_pure_mul (Nat.lt_succ_self _) le_rfl) (le_of_eq (mul_left_comm _ _ _))

/-! ### Transfer theorems for non-oracle statements and procedures -/

/-- **Transfer for `OTri`**: if two oracles have the same `isPriv` and `s` never reaches an oracle
index of either, a triple under `O₁` transfers to `O₂` preserving the oracle state `ds₂`. -/
theorem OTri.transfer {σ₁ σ₂ : Type} {O₁ : Oracle σ₁} {O₂ : Oracle σ₂}
    (hpriv : O₁.isPriv = O₂.isPriv) {w : ℕ} {p : Program} {s : Stmt}
    {P : Regs → Assn} {Q : Outcome → Regs → Assn} (ds₁ : σ₁) (ds₂ : σ₂)
    (hall : s.AllCalls p (fun g => O₁.call g = none ∧ O₂.call g = none))
    (ht : OTri O₁ w p (fun ρ ds => ⌜ds = ds₁⌝ * P ρ) s (fun o ρ _ => Q o ρ)) :
    OTri O₂ w p (fun ρ ds => ⌜ds = ds₂⌝ * P ρ) s (fun o ρ ds => ⌜ds = ds₂⌝ * Q o ρ) := by
  intro st ds ω h hf c hP hd hin hok hw
  obtain ⟨rfl, hP'⟩ := Assn.pure_mul_apply.mp hP
  obtain ⟨o, st', ds₁', k, h', c', hrun, hq, hd', hin', hok', hk⟩ :=
    ht st ds₁ ω h hf c (Assn.pure_mul_apply.mpr ⟨rfl, hP'⟩) hd hin (hpriv ▸ hok) hw
  obtain ⟨_, hrun₂⟩ := hrun.transfer hpriv (ds₂ := ds) hall
  refine ⟨o, st', ds, k, h', c', hrun₂, ?_, hd', hin', hpriv ▸ hok', hk⟩
  rw [mul_assoc]; exact Assn.pure_mul_apply.mpr ⟨rfl, hq⟩

/-- **Transfer for `OMeets` between oracles with the same `isPriv`**: a procedure that never
reaches an oracle index of `O₁` or `O₂` transfers from `OMeets O₁` to `OMeets O₂`. -/
theorem OMeets.transfer {σ₁ σ₂ : Type} {α : Type u} {O₁ : Oracle σ₁} {O₂ : Oracle σ₂}
    (hpriv : O₁.isPriv = O₂.isPriv) {w : ℕ} {p : Program} {f : ℕ} {S : Spec α}
    (ds₁ : σ₁) (hno₁ : p.NoOracle O₁ f) (hno₂ : p.NoOracle O₂ f)
    (hS : OMeets O₁ w p f (S.toOSpec σ₁)) :
    OMeets O₂ w p f (S.toOSpec σ₂) := by
  have hf₁ : O₁.call f = none := hno₁ f .refl
  have hf₂ : O₂.call f = none := hno₂ f .refl
  simp only [OMeets, hf₁] at hS
  obtain ⟨body, hproc, ht⟩ := hS
  refine OMeets.of_body hf₂ hproc fun x args ds₂ => ?_
  have hall : body.AllCalls p (fun g => O₁.call g = none ∧ O₂.call g = none) :=
    fun g hg k hgk => ⟨hno₁.body_allCalls hproc g hg k hgk, hno₂.body_allCalls hproc g hg k hgk⟩
  have h1 : OTri O₁ w p (fun ρ ds => ⌜ds = ds₁⌝ * (⌜ρ = argRegs args⌝ * S.pre x args)) body
      (fun o _ _ => S.post x args o.value) := by
    refine (ht x args ds₁).conseq (fun ρ ds => ?_) (fun o _ ds' => ?_)
    · rw [Assn.pure_and, mul_assoc]
      exact Assn.pure_mul_le.mpr fun hds => Assn.pure_mul_le.mpr fun hρ => by
        rw [mul_assoc]; exact Assn.le_pure_mul hρ (Assn.le_pure_mul hds (Assn.le_mul_gc _))
    · exact Assn.pure_mul_le.mpr fun _ => Assn.le_mul_gc _
  refine (h1.transfer hpriv ds₁ ds₂ hall).conseq (fun ρ ds => ?_) (fun _ _ _ => Assn.le_mul_gc _)
  rw [Assn.pure_and, mul_assoc]
  exact Assn.pure_mul_le.mpr fun hρ => Assn.pure_mul_le.mpr fun hds => by
    rw [mul_assoc, mul_assoc]
    exact Assn.le_pure_mul hds (Assn.le_pure_mul hρ (Assn.le_mul_gc _))

/-- **Transfer from standard `Tri`**: for any oracle with `O.isPriv = fun _ => false`, a standard
`Tri` for a statement whose calls never reach `O` transfers directly to `OTri O`. -/
theorem Tri.toOracle {σ : Type} {O : Oracle σ} (hpriv : O.isPriv = fun _ => false)
    {w : ℕ} {p : Program} {s : Stmt} {P : Regs → Assn} {Q : Outcome → Regs → Assn}
    (ds₀ : σ) (hall : s.AllCalls p (fun g => O.call g = none)) (ht : Tri w p P s Q) :
    OTri O w p (fun ρ ds => ⌜ds = ds₀⌝ * P ρ) s (fun o ρ ds => ⌜ds = ds₀⌝ * Q o ρ) := by
  have h1 : OTri Oracle.none w p (fun ρ ds => ⌜ds = ()⌝ * P ρ) s (fun o ρ _ => Q o ρ) :=
    (tri_iff_otri_none.mp ht).mono_pre fun _ _ => Assn.pure_mul_le.mpr fun _ => le_rfl
  exact h1.transfer hpriv.symm () ds₀ (fun g hg k hgk => ⟨rfl, hall g hg k hgk⟩)

/-- **Transfer from existing `Meets`**: for any oracle with `O.isPriv = fun _ => false`, any
procedure whose calls never reach an oracle index transfers directly from `Meets` to `OMeets O`. -/
theorem Meets.toOracle {σ : Type} {α : Type u} {O : Oracle σ} (hpriv : O.isPriv = fun _ => false)
    {w : ℕ} {p : Program} {f : ℕ} {S : Spec α} (hno : p.NoOracle O f) (hS : Meets w p f S) :
    OMeets O w p f (S.toOSpec σ) :=
  (meets_iff_omeets_none.mp hS).transfer hpriv.symm () (fun _ _ => rfl) hno

/-! ### Big-O cost specifications for oracle procedures -/

/-- Procedure `f` meets `S` under oracle `O` with cost at most a constant times `g`. -/
def OMeetsO {σ : Type} {α : Type u} (O : Oracle σ) (w : ℕ) (p : Program) (f : ℕ)
    (S : OSpec σ α) (g : α → List ℕ → ℕ) : Prop :=
  ∃ K : ℕ, OMeets O w p f (S.withCost fun x args => K * g x args)

namespace OMeets

variable {σ : Type} {α : Type u} {O : Oracle σ} {w : ℕ} {p : Program} {f : ℕ} {S : OSpec σ α}

theorem withCost_mono {T T' : α → List ℕ → ℕ} (h : OMeets O w p f (S.withCost T))
    (hT : ∀ x args, T x args ≤ T' x args) : OMeets O w p f (S.withCost T') := by
  refine h.conseq (fun x args ds => ?_) (fun _ _ _ _ _ => Assn.le_mul_gc _)
  simp only [OSpec.withCost]
  rw [Assn.credits_sub (T' x args : ℤ) (T x args : ℤ), ← mul_assoc]
  exact Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (by have := hT x args; omega))

end OMeets

namespace OMeetsO

variable {σ : Type} {α : Type u} {O : Oracle σ} {w : ℕ} {p : Program} {f : ℕ} {S : OSpec σ α}

theorem of_omeets {T g : α → List ℕ → ℕ} (h : OMeets O w p f (S.withCost T))
    (hd : Dominated (fun xa : α × List ℕ => T xa.1 xa.2) fun xa => g xa.1 xa.2) :
    OMeetsO O w p f S g := by
  obtain ⟨K, hK⟩ := hd
  exact ⟨K, h.withCost_mono fun x args => hK (x, args)⟩

theorem exists_const {g : α → List ℕ → ℕ} (h : OMeetsO O w p f S g) :
    ∃ K : ℕ, OMeets O w p f (S.withCost fun x args => K * g x args) := h

theorem conseq {S' : OSpec σ α} {g : α → List ℕ → ℕ} (h : OMeetsO O w p f S g)
    (hpre : ∀ x args ds, S'.pre x args ds ≤ S.pre x args ds * Assn.gc)
    (hpost : ∀ x args ds v ds', S.post x args ds v ds' ≤ S'.post x args ds v ds' * Assn.gc) :
    OMeetsO O w p f S' g := by
  obtain ⟨K, hK⟩ := h
  refine ⟨K, hK.conseq (fun x args ds => ?_) hpost⟩
  simp only [OSpec.withCost]
  calc S'.pre x args ds * $ ((K * g x args : ℕ) : ℤ)
      ≤ S.pre x args ds * Assn.gc * $ ((K * g x args : ℕ) : ℤ) :=
        Assn.mul_le_mul_of_le (hpre x args ds) le_rfl
    _ = S.pre x args ds * $ ((K * g x args : ℕ) : ℤ) * Assn.gc := mul_right_comm _ _ _

end OMeetsO

/-! ### Adequacy and whole-program entry theorem -/

/-- **Adequacy for `OTri`**: from one state holding `h` with `h.AddrOkO O.isPriv w`, the oracle run
ends, preserves memory outside `h`, preserves `WordsOk`, and spends at most `c` steps. -/
theorem OTri.runs {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program} {P : Regs → σ → Assn}
    {s : Stmt} {Q : Outcome → Regs → σ → Assn} (ht : OTri O w p P s Q)
    (hQ : ∀ o ρ ds, Assn.NoDebt (Q o ρ ds)) {st : State} {ds : σ} {h : Heap} {c : ℤ}
    (hP : P st.regs ds h c) (hin : h.In st.mem) (hok : h.AddrOkO O.isPriv w) (hw : WordsOk w st)
    (ω : ℕ → Bool) :
    ∃ o st' ds' k h', RunsO O w p ω s st ds o st' ds' k ∧
      (∃ c', (Q o st'.regs ds' * Assn.gc) h' c') ∧
      h'.In st'.mem ∧ h'.AddrOkO O.isPriv w ∧ (∀ a, h a = none → h' a = none) ∧
      (∀ a, h a = none → st'.mem a = st.mem a) ∧ WordsOk w st' ∧ (k : ℤ) ≤ c := by
  obtain ⟨o, st', ds', k, h', c', hrun, hq, hd', hin', hok', hk⟩ :=
    ht st ds ω h (h.rest st.mem) c hP (Heap.disjoint_rest h st.mem) (Heap.in_union_rest hin)
      hok hw
  obtain ⟨hsub, hsame⟩ := Heap.of_rest hd' hin'
  have hc' : 0 ≤ c' := ((hQ o st'.regs ds').mul Assn.noDebt_gc) h' c' hq
  exact ⟨o, st', ds', k, h', hrun, ⟨c', hq⟩, hin'.of_union_left, hok', hsub, hsame,
    (RunsO.wordsOk hrun hw).1, by omega⟩

/-- Entry specification for procedure `0` under an oracle `O` (with arbitrary `O.isPriv`):
owns the input at `0` and all non-private zeroed cells below `2 ^ w`. -/
def entryOSpec {σ : Type} (O : Oracle σ) (w : ℕ) (T : List ℕ → ℕ)
    (Good : List ℕ → σ → List ℕ → σ → Prop) : OSpec σ (List ℕ) where
  pre input args _ := ⌜args = [input.length]⌝ * $ (T input : ℤ) *
    (Assn.list 0 input *
      Assn.cells {a | input.length ≤ a ∧ a < 2 ^ w ∧ O.isPriv a = false} (fun _ => 0))
  post input _ ds₀ v ds' :=
    ⨆ out : List ℕ, ⌜v = out.length ∧ Good input ds₀ out ds'⌝ * Assn.list 0 out

/-- Entry specification for procedure `0` when `O.isPriv = fun _ => false`, using `Assn.free`. -/
def entryOSpecFull {σ : Type} (w : ℕ) (T : List ℕ → ℕ)
    (Good : List ℕ → σ → List ℕ → σ → Prop) : OSpec σ (List ℕ) where
  pre input args _ := ⌜args = [input.length]⌝ * $ (T input : ℤ) *
    (Assn.list 0 input * Assn.free input.length (2 ^ w - input.length))
  post input _ ds₀ v ds' :=
    ⨆ out : List ℕ, ⌜v = out.length ∧ Good input ds₀ out ds'⌝ * Assn.list 0 out

/-- **Whole-program entry theorem under an oracle** (supports nontrivial `O.isPriv`):
output cells automatically lie outside `O.isPriv` because `Assn.list 0 out` satisfies `AddrOkO`. -/
theorem runsToO_of_omeets_entry {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program}
    {T : List ℕ → ℕ} {Good : List ℕ → σ → List ℕ → σ → Prop}
    (hO0 : O.call 0 = none) (hp : OMeets O w p 0 (entryOSpec O w T Good))
    {input : List ℕ} (hlen : input.length < 2 ^ w) (hwords : ∀ x ∈ input, x < 2 ^ w)
    (hpriv_in : ∀ i < input.length, O.isPriv i = false) (ds₀ : σ) (ω : ℕ → Bool) :
    ∃ out ds' cost, RunsToO O w p ds₀ input ω out ds' cost ∧
      Good input ds₀ out ds' ∧ cost ≤ T input + 2 := by
  simp only [OMeets, hO0] at hp
  obtain ⟨body, hproc, ht⟩ := hp
  obtain ⟨h₁, hl₁, hin₁, hok₁⟩ :=
    Assn.exists_list_of_listAt (w := w) (listAt_initMem input) (by omega)
  let S_free : Set ℕ := {a | input.length ≤ a ∧ a < 2 ^ w ∧ O.isPriv a = false}
  let h₂ : Heap := Heap.restrict S_free (fun _ => 0)
  have hd₁₂ : h₁.Disjoint h₂ := by
    intro a
    by_cases ha : a < input.length
    · refine Or.inr ?_
      simp [h₂, Heap.restrict, S_free, Nat.not_le.mpr ha]
    · refine Or.inl ?_
      by_contra hne
      have := Assn.list_dom hl₁ hne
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
  obtain ⟨o, st', ds', k, h', hrun, ⟨c', hq⟩, hin', hok', -, -, -, hk⟩ :=
    (ht input [input.length] ds₀).runs
      (fun _ _ _ => Assn.noDebt_iSup fun _ => (Assn.noDebt_pure _).mul (Assn.noDebt_list _ _))
      (st := startState [input.length] (initMem input) 0) hpre
      ((Heap.in_union hd₁₂).mpr ⟨hin₁, hin₂⟩) (Heap.addrOkO_union.mpr ⟨hokO₁, hokO₂⟩)
      (wordsOk_startState (by simpa using hlen) hmem) ω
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

/-- Whole-program entry theorem when `O.isPriv = fun _ => false`, using `entryOSpecFull`. -/
theorem runsToO_of_omeets_entryFull {σ : Type} {O : Oracle σ}
    (hpriv : O.isPriv = fun _ => false) (hO0 : O.call 0 = none)
    {w : ℕ} {p : Program} {T : List ℕ → ℕ} {Good : List ℕ → σ → List ℕ → σ → Prop}
    (hp : OMeets O w p 0 (entryOSpecFull w T Good))
    {input : List ℕ} (hlen : input.length < 2 ^ w) (hwords : ∀ x ∈ input, x < 2 ^ w)
    (ds₀ : σ) (ω : ℕ → Bool) :
    ∃ out ds' cost, RunsToO O w p ds₀ input ω out ds' cost ∧
      Good input ds₀ out ds' ∧ cost ≤ T input + 2 := by
  refine runsToO_of_omeets_entry hO0 ?_ hlen hwords (fun _ _ => by simp [hpriv]) ds₀ ω
  refine hp.conseq (fun x args ds => ?_) (fun _ _ _ _ _ => Assn.le_mul_gc _)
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
