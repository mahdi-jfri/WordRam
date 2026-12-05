module

public import WordRAM.Sep.OracleTri
public import WordRAM.OracleProb
public import WordRAM.Sep.Prob

/-!
# Oracle triples that may fail with a small probability

Mirrors `WordRAM/Sep/Prob.lean` for oracle execution `RunsO`:

* `OEndsOk O w p ω s Q st ds hf c`: the conclusion of `OTri` for one start state, oracle state,
  and random tape `ω`.
* `OTriAt O w p ω P s Q`: the oracle triple for one fixed random tape `ω`.
* `OTriP O w p P s Q δ`: from every start state and oracle state, the sequences on which `s` does
  not end as the triple says have probability at most `δ` under `coins`.

When `O = Oracle.none`, `OTriP` agrees with `TriP` (`triP_iff_otriP_none`). All structural rules,
sequence (`OTriP.seq`, via `coins_bind`), conditional (`OTriP.cond`), and call-graph transfer
(`OTriP.transfer`, `TriP.toOracle`) are proved here. Loop and random-word rules are in
`WordRAM/Sep/OracleProbLoop.lean`, and procedure rules and entry bridges are in
`WordRAM/Sep/OracleProbSpec.lean`.
-/

@[expose] public section

open WordRAM.Sep MeasureTheory

namespace WordRAM

/-- The conclusion of `OTri`, for one start state, oracle state `ds`, and sequence of bits `ω`. -/
def OEndsOk {σ : Type} (O : Oracle σ) (w : ℕ) (p : Program) (ω : ℕ → Bool) (s : Stmt)
    (Q : Outcome → Regs → σ → Assn) (st : State) (ds : σ) (hf : Heap) (c : ℤ) : Prop :=
  ∃ o st' ds' k h' c', RunsO O w p ω s st ds o st' ds' k ∧ (Q o st'.regs ds' * Assn.gc) h' c' ∧
    h'.Disjoint hf ∧ (h'.union hf).In st'.mem ∧ h'.AddrOkO O.isPriv w ∧ (k : ℤ) + c' ≤ c

/-- The oracle triple for one fixed sequence of random bits `ω`. -/
def OTriAt {σ : Type} (O : Oracle σ) (w : ℕ) (p : Program) (ω : ℕ → Bool)
    (P : Regs → σ → Assn) (s : Stmt) (Q : Outcome → Regs → σ → Assn) : Prop :=
  ∀ st ds h hf c, P st.regs ds h c → h.Disjoint hf → (h.union hf).In st.mem →
    h.AddrOkO O.isPriv w → WordsOk w st → OEndsOk O w p ω s Q st ds hf c

/-- **The oracle triple that may fail with probability at most `δ`.** -/
def OTriP {σ : Type} (O : Oracle σ) (w : ℕ) (p : Program) (P : Regs → σ → Assn) (s : Stmt)
    (Q : Outcome → Regs → σ → Assn) (δ : ENNReal) : Prop :=
  ∀ st ds h hf c, P st.regs ds h c → h.Disjoint hf → (h.union hf).In st.mem →
    h.AddrOkO O.isPriv w → WordsOk w st → coins {ω | ¬ OEndsOk O w p ω s Q st ds hf c} ≤ δ

section Basic

variable {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program}

/-- `OTri` is `OTriAt` for every sequence of random bits. -/
theorem otri_iff_forall_otriAt {P : Regs → σ → Assn} {s : Stmt}
    {Q : Outcome → Regs → σ → Assn} :
    OTri O w p P s Q ↔ ∀ ω, OTriAt O w p ω P s Q :=
  ⟨fun ht ω st ds h hf c => ht st ds ω h hf c, fun ht st ds ω h hf c => ht ω st ds h hf c⟩

/-- At `Oracle.none`, `OEndsOk` is equivalent to `EndsOk`. -/
theorem endsOk_iff_oEndsOk_none {ω : ℕ → Bool} {s : Stmt} {Q : Outcome → Regs → Assn}
    {st : State} {hf : Heap} {c : ℤ} :
    EndsOk w p ω s Q st hf c ↔
      OEndsOk Oracle.none w p ω s (fun o ρ _ => Q o ρ) st () hf c := by
  constructor
  · rintro ⟨o, st', k, h', c', hrun, hq, hd, hin, hok, hk⟩
    exact ⟨o, st', (), k, h', c', (runsO_none_iff).mpr hrun, hq, hd, hin,
      Heap.addrOkO_false_iff.mpr hok, hk⟩
  · rintro ⟨o, st', ⟨⟩, k, h', c', hrun, hq, hd, hin, hok, hk⟩
    exact ⟨o, st', k, h', c', (runsO_none_iff).mp hrun, hq, hd, hin, hok.addrOk, hk⟩

/-- At `Oracle.none`, `OTriP` is equivalent to `TriP`. -/
theorem triP_iff_otriP_none {P : Regs → Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    {δ : ENNReal} :
    TriP w p P s Q δ ↔
      OTriP Oracle.none w p (fun ρ _ => P ρ) s (fun o ρ _ => Q o ρ) δ := by
  constructor
  · intro ht st ⟨⟩ h hf c hP hd hin hok hw
    have hset : {ω | ¬ OEndsOk Oracle.none w p ω s (fun o ρ _ => Q o ρ) st () hf c} =
        {ω | ¬ EndsOk w p ω s Q st hf c} := by
      ext ω; exact not_congr endsOk_iff_oEndsOk_none.symm
    rw [hset]
    exact ht st h hf c hP hd hin hok.addrOk hw
  · intro ht st h hf c hP hd hin hok hw
    have hset : {ω | ¬ EndsOk w p ω s Q st hf c} =
        {ω | ¬ OEndsOk Oracle.none w p ω s (fun o ρ _ => Q o ρ) st () hf c} := by
      ext ω; exact not_congr endsOk_iff_oEndsOk_none
    rw [hset]
    exact ht st () h hf c hP hd hin (Heap.addrOkO_false_iff.mpr hok) hw

end Basic

/-! ### One sequence at a time -/

namespace OEndsOk

variable {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program} {ω : ℕ → Bool} {s : Stmt}
  {Q Q' : Outcome → Regs → σ → Assn} {st : State} {ds : σ} {hf : Heap} {c : ℤ}

/-- Weaken the postcondition, up to garbage. -/
theorem mono_post (he : OEndsOk O w p ω s Q st ds hf c)
    (hQ : ∀ o ρ ds', Q o ρ ds' ≤ Q' o ρ ds' * Assn.gc) :
    OEndsOk O w p ω s Q' st ds hf c := by
  obtain ⟨o, st', ds', k, h', c', hrun, hq, rest⟩ := he
  refine ⟨o, st', ds', k, h', c', hrun, ?_, rest⟩
  rw [← Assn.mul_gc_mul_gc]
  exact Assn.mul_le_mul_of_le (hQ _ _ _) le_rfl _ _ hq

/-- More credits at the start. -/
theorem mono_credits (he : OEndsOk O w p ω s Q st ds hf c) {c' : ℤ} (hc : c ≤ c') :
    OEndsOk O w p ω s Q st ds hf c' := by
  obtain ⟨o, st', ds', k, h', c'', hrun, hq, hd, hin, hok, hk⟩ := he
  exact ⟨o, st', ds', k, h', c'', hrun, hq, hd, hin, hok, by omega⟩

/-- The frame rule for one sequence. -/
theorem frame {R : Assn} {h₂ : Heap} {c₁ c₂ : ℤ}
    (he : OEndsOk O w p ω s Q st ds (h₂.union hf) c₁) (hR : R h₂ c₂)
    (hok₂ : h₂.AddrOkO O.isPriv w) (hd₂ : h₂.Disjoint hf) :
    OEndsOk O w p ω s (fun o ρ ds' => Q o ρ ds' * R) st ds hf (c₁ + c₂) := by
  obtain ⟨o, st', ds', k, h', c', hrun, hq, hd', hin', hok', hk⟩ := he
  rw [Heap.disjoint_union_right] at hd'
  refine ⟨o, st', ds', k, h'.union h₂, c' + c₂, hrun, ?_,
    Heap.disjoint_union_left.mpr ⟨hd'.2, hd₂⟩,
    by rwa [Heap.union_assoc], Heap.addrOkO_union.mpr ⟨hok', hok₂⟩, by omega⟩
  rw [mul_right_comm]
  exact Assn.mul_intro hd'.1 hq hR

/-- Whether a start ends well depends only on the bits from `st.pos` on. -/
theorem congr_bits_ge (he : OEndsOk O w p ω s Q st ds hf c) {ω' : ℕ → Bool}
    (heq : ∀ i, st.pos ≤ i → ω' i = ω i) : OEndsOk O w p ω' s Q st ds hf c := by
  obtain ⟨o, st', ds', k, h', c', hrun, rest⟩ := he
  exact ⟨o, st', ds', k, h', c', hrun.congr_bits_ge heq, rest⟩

end OEndsOk

/-- The failure event of a start depends only on the bits from its position on. -/
theorem dependsOn_not_oEndsOk {σ : Type} (O : Oracle σ) (w : ℕ) (p : Program) (s : Stmt)
    (Q : Outcome → Regs → σ → Assn) (st : State) (ds : σ) (hf : Heap) (c : ℤ) :
    DependsOn (· ∈ {ω | ¬ OEndsOk O w p ω s Q st ds hf c}) {i | st.pos ≤ i} := by
  intro ω₁ ω₂ heq
  apply propext
  constructor
  · exact fun h₁ h₂ => h₁ (h₂.congr_bits_ge heq)
  · exact fun h₁ h₂ => h₁ (h₂.congr_bits_ge fun i hi => (heq i hi).symm)

/-- The event that a start ends well under an oracle is measurable. -/
theorem measurableSet_oEndsOk {σ : Type} (O : Oracle σ) (w : ℕ) (p : Program) (s : Stmt)
    (Q : Outcome → Regs → σ → Assn) (st : State) (ds : σ) (hf : Heap) (c : ℤ) :
    MeasurableSet {ω | OEndsOk O w p ω s Q st ds hf c} := by
  have heq : {ω | OEndsOk O w p ω s Q st ds hf c} =
      {ω | ∃ o st' ds' k, RunsO O w p ω s st ds o st' ds' k ∧
        ∃ h' c', (Q o st'.regs ds' * Assn.gc) h' c' ∧
          h'.Disjoint hf ∧ (h'.union hf).In st'.mem ∧ h'.AddrOkO O.isPriv w ∧
          (k : ℤ) + c' ≤ c} := by
    ext ω
    constructor
    · rintro ⟨o, st', ds', k, h', c', hrun, rest⟩
      exact ⟨o, st', ds', k, hrun, h', c', rest⟩
    · rintro ⟨o, st', ds', k, hrun, h', c', rest⟩
      exact ⟨o, st', ds', k, h', c', hrun, rest⟩
  rw [heq]
  exact measurableSet_exists_runsO O w p s st ds _

/-- A start that ends well for every sequence fails with probability `0`. -/
theorem coins_not_oEndsOk_of_forall {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program}
    {s : Stmt} {Q : Outcome → Regs → σ → Assn} {st : State} {ds : σ} {hf : Heap} {c : ℤ}
    (he : ∀ ω, OEndsOk O w p ω s Q st ds hf c) (δ : ENNReal) :
    coins {ω | ¬ OEndsOk O w p ω s Q st ds hf c} ≤ δ :=
  (measure_mono_null (t := ∅) (fun ω hω => (hω (he ω)).elim) measure_empty).le.trans zero_le

/-! ### Sequencing with fresh bits -/

/-- **A start that runs `s`, then `t` on a normal end under an oracle.** Reuses `coins_bind` from
`WordRAM/Sep/Prob.lean` with middle result `(st₁, ds₁, k₁) : State × σ × ℕ`. -/
theorem coins_not_oEndsOk_bind {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program}
    {s t S : Stmt} {R Q Q' : Outcome → Regs → σ → Assn} {st : State} {ds : σ}
    {hf : Heap} {c₀ c : ℤ} {δ₁ δ₂ : ENNReal} (hw : WordsOk w st)
    (hs : coins {ω | ¬ OEndsOk O w p ω s R st ds hf c₀} ≤ δ₁)
    (ht : OTriP O w p (fun ρ ds' => R .normal ρ ds' * Assn.gc) t Q δ₂)
    (hret : ∀ ω v st₁ ds₁ k₁, RunsO O w p ω s st ds (.returned v) st₁ ds₁ k₁ → ∀ h₁ c₁,
      (R (.returned v) st₁.regs ds₁ * Assn.gc) h₁ c₁ → h₁.Disjoint hf →
      (h₁.union hf).In st₁.mem → h₁.AddrOkO O.isPriv w → (k₁ : ℤ) + c₁ ≤ c₀ →
      OEndsOk O w p ω S Q' st ds hf c)
    (hnorm : ∀ ω st₁ ds₁ k₁ c₁, RunsO O w p ω s st ds .normal st₁ ds₁ k₁ →
      (k₁ : ℤ) + c₁ ≤ c₀ → OEndsOk O w p ω t Q st₁ ds₁ hf c₁ →
      OEndsOk O w p ω S Q' st ds hf c) :
    coins {ω | ¬ OEndsOk O w p ω S Q' st ds hf c} ≤ δ₁ + δ₂ := by
  classical
  let M : State × σ × ℕ → Heap × ℤ → Prop := fun x m =>
    (R .normal x.1.regs x.2.1 * Assn.gc) m.1 m.2 ∧ m.1.Disjoint hf ∧
      (m.1.union hf).In x.1.mem ∧ m.1.AddrOkO O.isPriv w ∧ (x.2.2 : ℤ) + m.2 ≤ c₀
  have hmid : ∀ x, ∃ m, (∃ m', M x m') → M x m := fun x => by
    by_cases hx : ∃ m', M x m'
    · obtain ⟨m, hm⟩ := hx
      exact ⟨m, fun _ => hm⟩
    · exact ⟨(Heap.empty, 0), fun h' => absurd h' hx⟩
  choose mid hmid using hmid
  let F : (ℕ → Bool) → State × σ × ℕ → Prop := fun ω x =>
    RunsO O w p ω s st ds .normal x.1 x.2.1 x.2.2 ∧ ∃ m, M x m
  let G : State × σ × ℕ → Set (ℕ → Bool) := fun x =>
    {ω | ¬ OEndsOk O w p ω t Q x.1 x.2.1 hf (mid x).2}
  have hB₂ : coins {ω | ∃ x, F ω x ∧ ω ∈ G x} ≤ δ₂ := by
    refine coins_bind (fun x => x.1.pos) F ?_ ?_ G
      (fun x => dependsOn_not_oEndsOk O w p t Q x.1 x.2.1 hf _) ?_
    · rintro ω x y ⟨hx, -⟩ ⟨hy, -⟩
      obtain ⟨-, h1, h2, h3⟩ := hx.det hy
      exact Prod.ext h1 (Prod.ext h2 h3)
    · rintro ω ω' x ⟨hx, hm⟩ heq
      exact ⟨hx.congr_bits fun i _ hi => heq i hi, hm⟩
    · rintro ω x ⟨hx, hm⟩
      obtain ⟨hR, hd, hin, hok, -⟩ := hmid x hm
      exact ht x.1 x.2.1 (mid x).1 hf (mid x).2 hR hd hin hok (RunsO.wordsOk hx hw).1
  refine le_trans (measure_mono ?_) (le_trans (measure_union_le _ _) (add_le_add hs hB₂))
  intro ω hω
  have hω : ¬ OEndsOk O w p ω S Q' st ds hf c := hω
  by_cases hend : OEndsOk O w p ω s R st ds hf c₀
  · obtain ⟨o, st₁, ds₁, k₁, h₁, c₁, hrun, hq, hd, hin, hok, hk⟩ := hend
    cases o with
    | returned v => exact absurd (hret ω v st₁ ds₁ k₁ hrun h₁ c₁ hq hd hin hok hk) hω
    | normal =>
      have hm : ∃ m, M (st₁, ds₁, k₁) m := ⟨(h₁, c₁), hq, hd, hin, hok, hk⟩
      exact Or.inr ⟨(st₁, ds₁, k₁), ⟨hrun, hm⟩, fun ht' =>
        hω (hnorm ω st₁ ds₁ k₁ _ hrun (hmid _ hm).2.2.2.2 ht')⟩
  · exact Or.inl hend

/-! ### Structural rules -/

namespace OTriP

variable {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program} {s : Stmt}

/-- **The pattern of pointwise rules.** -/
theorem of_imp {s' : Stmt} {P P' : Regs → σ → Assn} {Q Q' : Outcome → Regs → σ → Assn}
    {δ : ENNReal} (ht : OTriP O w p P s Q δ)
    (himp : ∀ st ds h hf c, P' st.regs ds h c → h.Disjoint hf → (h.union hf).In st.mem →
      h.AddrOkO O.isPriv w → WordsOk w st →
      ∃ st₁ ds₁ h₁ hf₁ c₁, P st₁.regs ds₁ h₁ c₁ ∧ h₁.Disjoint hf₁ ∧
        (h₁.union hf₁).In st₁.mem ∧ h₁.AddrOkO O.isPriv w ∧ WordsOk w st₁ ∧
        ∀ ω, OEndsOk O w p ω s Q st₁ ds₁ hf₁ c₁ → OEndsOk O w p ω s' Q' st ds hf c) :
    OTriP O w p P' s' Q' δ := by
  intro st ds h hf c hP hd hin hok hw
  obtain ⟨st₁, ds₁, h₁, hf₁, c₁, hP₁, hd₁, hin₁, hok₁, hw₁, himp⟩ :=
    himp st ds h hf c hP hd hin hok hw
  refine le_trans (measure_mono ?_) (ht st₁ ds₁ h₁ hf₁ c₁ hP₁ hd₁ hin₁ hok₁ hw₁)
  exact fun ω hω h' => hω (himp ω h')

/-- **From `OTri`.** An oracle triple that holds for every sequence fails with probability `0`. -/
theorem of_otri {P : Regs → σ → Assn} {Q : Outcome → Regs → σ → Assn} (ht : OTri O w p P s Q) :
    OTriP O w p P s Q 0 :=
  fun st ds h hf c hP hd hin hok hw =>
    coins_not_oEndsOk_of_forall (fun ω => ht st ds ω h hf c hP hd hin hok hw) 0

/-- An oracle triple that holds outside a set `B` fails with probability at most `coins B`. -/
theorem of_otriAt {P : Regs → σ → Assn} {Q : Outcome → Regs → σ → Assn} (B : Set (ℕ → Bool))
    (ht : ∀ ω, ω ∉ B → OTriAt O w p ω P s Q) : OTriP O w p P s Q (coins B) := by
  intro st ds h hf c hP hd hin hok hw
  refine measure_mono fun ω hω => ?_
  by_contra hB
  exact hω (ht ω hB st ds h hf c hP hd hin hok hw)

/-- A larger failure bound. -/
theorem mono_bound {P : Regs → σ → Assn} {Q : Outcome → Regs → σ → Assn} {δ δ' : ENNReal}
    (ht : OTriP O w p P s Q δ) (hδ : δ ≤ δ') : OTriP O w p P s Q δ' :=
  fun st ds h hf c hP hd hin hok hw => le_trans (ht st ds h hf c hP hd hin hok hw) hδ

/-- Every triple holds with bound at least `1`. -/
theorem of_one_le {P : Regs → σ → Assn} {Q : Outcome → Regs → σ → Assn} {δ : ENNReal}
    (hδ : 1 ≤ δ) : OTriP O w p P s Q δ :=
  fun _ _ _ _ _ _ _ _ _ _ => le_trans prob_le_one hδ

/-- Weaken the postcondition. -/
theorem mono_post {P : Regs → σ → Assn} {Q Q' : Outcome → Regs → σ → Assn} {δ : ENNReal}
    (ht : OTriP O w p P s Q δ) (hQ : ∀ o ρ ds', Q o ρ ds' ≤ Q' o ρ ds') :
    OTriP O w p P s Q' δ :=
  ht.of_imp fun st ds h hf c hP hd hin hok hw => ⟨st, ds, h, hf, c, hP, hd, hin, hok, hw,
    fun _ he => he.mono_post fun o ρ ds' => le_trans (hQ o ρ ds') (Assn.le_mul_gc _)⟩

/-- Strengthen the precondition. -/
theorem mono_pre {P P' : Regs → σ → Assn} {Q : Outcome → Regs → σ → Assn} {δ : ENNReal}
    (ht : OTriP O w p P s Q δ) (hP : ∀ ρ ds, P' ρ ds ≤ P ρ ds) : OTriP O w p P' s Q δ :=
  fun st ds h hf c hP' => ht st ds h hf c (hP _ _ _ _ hP')

/-- Garbage in the postcondition may be left implicit. -/
theorem post_gc {P : Regs → σ → Assn} {Q : Outcome → Regs → σ → Assn} {δ : ENNReal}
    (ht : OTriP O w p P s (fun o ρ ds' => Q o ρ ds' * Assn.gc) δ) : OTriP O w p P s Q δ :=
  ht.of_imp fun st ds h hf c hP hd hin hok hw => ⟨st, ds, h, hf, c, hP, hd, hin, hok, hw,
    fun _ he => he.mono_post fun _ _ _ => le_rfl⟩

/-- **The frame rule**, with the same failure bound. -/
theorem frame {P : Regs → σ → Assn} {Q : Outcome → Regs → σ → Assn} {δ : ENNReal}
    (ht : OTriP O w p P s Q δ) (R : Assn) :
    OTriP O w p (fun ρ ds => P ρ ds * R) s (fun o ρ ds' => Q o ρ ds' * R) δ := by
  refine ht.of_imp fun st ds h hf c hpre hd hin hok hw => ?_
  obtain ⟨h₁, h₂, c₁, c₂, hd₁₂, rfl, rfl, hP, hR⟩ := hpre
  rw [Heap.disjoint_union_left] at hd
  rw [Heap.union_assoc] at hin
  rw [Heap.addrOkO_union] at hok
  exact ⟨st, ds, h₁, h₂.union hf, c₁, hP, Heap.disjoint_union_right.mpr ⟨hd₁₂, hd.1⟩, hin, hok.1,
    hw, fun _ he => he.frame hR hok.2 hd.2⟩

/-- The frame rule with the frame on the left. -/
theorem frame_left {P : Regs → σ → Assn} {Q : Outcome → Regs → σ → Assn} {δ : ENNReal}
    (ht : OTriP O w p P s Q δ) (R : Assn) :
    OTriP O w p (fun ρ ds => R * P ρ ds) s (fun o ρ ds' => R * Q o ρ ds') δ := by
  simpa only [mul_comm R] using ht.frame R

/-- Garbage in the precondition may be thrown away. -/
theorem gc_pre {P : Regs → σ → Assn} {Q : Outcome → Regs → σ → Assn} {δ : ENNReal}
    (ht : OTriP O w p P s Q δ) : OTriP O w p (fun ρ ds => P ρ ds * Assn.gc) s Q δ :=
  post_gc (ht.frame Assn.gc)

/-- **Consequence** with affine entailment on both sides and a larger failure bound. -/
theorem conseq {P P' : Regs → σ → Assn} {Q Q' : Outcome → Regs → σ → Assn} {δ δ' : ENNReal}
    (ht : OTriP O w p P s Q δ) (hP : ∀ ρ ds, P' ρ ds ≤ P ρ ds * Assn.gc)
    (hQ : ∀ o ρ ds', Q o ρ ds' ≤ Q' o ρ ds' * Assn.gc) (hδ : δ ≤ δ') :
    OTriP O w p P' s Q' δ' :=
  (post_gc ((gc_pre ht).mono_pre hP |>.mono_post hQ)).mono_bound hδ

/-- A pure fact of the precondition may be assumed. -/
theorem pure_pre {φ : Prop} {P : Regs → σ → Assn} {Q : Outcome → Regs → σ → Assn} {δ : ENNReal}
    (ht : φ → OTriP O w p P s Q δ) : OTriP O w p (fun ρ ds => ⌜φ⌝ * P ρ ds) s Q δ := by
  intro st ds h hf c hP
  obtain ⟨hφ, hP⟩ := Assn.pure_mul_apply.mp hP
  exact ht hφ st ds h hf c hP

/-- An existential (`⨆`) in the precondition may be opened. -/
theorem exists_pre {α : Sort*} {P : α → Regs → σ → Assn} {Q : Outcome → Regs → σ → Assn}
    {δ : ENNReal} (ht : ∀ x, OTriP O w p (P x) s Q δ) :
    OTriP O w p (fun ρ ds => ⨆ x, P x ρ ds) s Q δ := by
  intro st ds h hf c hP
  obtain ⟨x, hx⟩ := (Assn.iSup_apply _ h c).mp hP
  exact ht x st ds h hf c hx

/-- The registers at the start may be fixed, and they hold words. -/
theorem of_regs {P : Regs → σ → Assn} {Q : Outcome → Regs → σ → Assn} {δ : ENNReal}
    (ht : ∀ ρ₀, (∀ r, ρ₀ r < 2 ^ w) → OTriP O w p (fun ρ ds => ⌜ρ = ρ₀⌝ * P ρ ds) s Q δ) :
    OTriP O w p P s Q δ := by
  intro st ds h hf c hP hd hin hok hw
  exact ht st.regs hw.1 st ds h hf c (Assn.pure_mul_apply.mpr ⟨rfl, hP⟩) hd hin hok hw

/-- The oracle state at the start may be fixed. -/
theorem of_oracle {P : Regs → σ → Assn} {Q : Outcome → Regs → σ → Assn} {δ : ENNReal}
    (ht : ∀ ds₀, OTriP O w p (fun ρ ds => ⌜ds = ds₀⌝ * P ρ ds) s Q δ) :
    OTriP O w p P s Q δ := by
  intro st ds h hf c hP hd hin hok hw
  exact ht ds st ds h hf c (Assn.pure_mul_apply.mpr ⟨rfl, hP⟩) hd hin hok hw

/-- Word facts of the precondition may be assumed (`WordFact`). -/
theorem of_wordFact {P : Regs → σ → Assn} {Q : Outcome → Regs → σ → Assn} {φ : Prop}
    {δ : ENNReal} (hφ : ∀ ρ ds, WordFact w (P ρ ds) φ) (ht : φ → OTriP O w p P s Q δ) :
    OTriP O w p P s Q δ := by
  intro st ds h hf c hP hd hin hok hw
  exact ht (hφ _ _ h c hP hok.addrOk st.mem hin.of_union_left hw.2) st ds h hf c hP hd hin hok hw

/-- Lower bound on the probability of success, using `measurableSet_oEndsOk`. -/
theorem one_sub_le {P : Regs → σ → Assn} {Q : Outcome → Regs → σ → Assn} {δ : ENNReal}
    (ht : OTriP O w p P s Q δ) {st : State} {ds : σ} {h hf : Heap} {c : ℤ}
    (hP : P st.regs ds h c) (hd : h.Disjoint hf) (hin : (h.union hf).In st.mem)
    (hok : h.AddrOkO O.isPriv w) (hw : WordsOk w st) :
    1 - δ ≤ coins {ω | OEndsOk O w p ω s Q st ds hf c} := by
  have hm := measurableSet_oEndsOk O w p s Q st ds hf c
  have hcompl : coins {ω | OEndsOk O w p ω s Q st ds hf c}ᶜ ≤ δ :=
    ht st ds h hf c hP hd hin hok hw
  rw [tsub_le_iff_right, ← measure_univ (μ := coins), ← measure_add_measure_compl hm]
  gcongr

/-! ### Sequence and conditional -/

/-- **The sequence rule.** The failure bounds add. -/
theorem seq {t : Stmt} {P : Regs → σ → Assn} {R Q : Outcome → Regs → σ → Assn}
    {δ₁ δ₂ : ENNReal} (hs : OTriP O w p P s R δ₁) (ht : OTriP O w p (R .normal) t Q δ₂)
    (hret : ∀ v ρ ds', R (.returned v) ρ ds' ≤ Q (.returned v) ρ ds' * Assn.gc) :
    OTriP O w p (fun ρ ds => $ 1 * P ρ ds) (.seq s t) Q (δ₁ + δ₂) := by
  intro st ds h hf c hpre hd hin hok hw
  have hP := Assn.credits_mul_apply.mp hpre
  refine coins_not_oEndsOk_bind hw (hs st ds h hf (c - 1) hP hd hin hok hw) ht.gc_pre ?_ ?_
  · intro ω v st₁ ds₁ k₁ hrun h₁ c₁ hq hd₁ hin₁ hok₁ hk
    refine ⟨.returned v, st₁, ds₁, k₁ + 1, h₁, c₁,
      runsO_seq_iff.mpr (Or.inl ⟨v, k₁, hrun, rfl, rfl⟩), ?_, hd₁, hin₁, hok₁,
      by push_cast; omega⟩
    rw [← Assn.mul_gc_mul_gc]
    exact Assn.mul_le_mul_of_le (hret v _ _) le_rfl _ _ hq
  · rintro ω st₁ ds₁ k₁ c₁ hrun hk ⟨o₂, st₂, ds₂, k₂, h₂, c₂, hrun₂, hq₂, hd₂, hin₂, hok₂, hk₂⟩
    exact ⟨o₂, st₂, ds₂, k₁ + k₂ + 1, h₂, c₂,
      runsO_seq_iff.mpr (Or.inr ⟨st₁, ds₁, k₁, k₂, hrun, hrun₂, rfl⟩), hq₂, hd₂, hin₂, hok₂,
      by push_cast; omega⟩

/-- A sequence whose first statement ends normally. -/
theorem seq_normal {t : Stmt} {P R : Regs → σ → Assn} {Q : Outcome → Regs → σ → Assn}
    {δ₁ δ₂ : ENNReal} (hs : OTriP O w p P s (fun o ρ ds' => ⌜o = .normal⌝ * R ρ ds') δ₁)
    (ht : OTriP O w p R t Q δ₂) :
    OTriP O w p (fun ρ ds => $ 1 * P ρ ds) (.seq s t) Q (δ₁ + δ₂) := by
  refine seq hs (ht.mono_pre fun ρ ds' => ?_) fun v ρ ds' => ?_
  · exact Assn.pure_mul_le.mpr fun _ => le_rfl
  · exact Assn.pure_mul_le.mpr fun h => absurd h (by simp)

/-- **The conditional.** The precondition fixes both registers and oracle state, so only one branch
runs and its failure bound applies. -/
theorem cond {ρ : Regs} {ds : σ} {c : ℤ} {H : Assn} {e : Expr} {v : ℕ} {t : Stmt}
    {Q : Outcome → Regs → σ → Assn} {δ : ENNReal} (he : EvalsToO O.isPriv w ρ H e v)
    (hs : v ≠ 0 → OTriP O w p (fun ρ' ds' => ⌜ρ' = ρ ∧ ds' = ds⌝ * $ (c - (e.size + 1)) * H) s Q δ)
    (ht : v = 0 → OTriP O w p (fun ρ' ds' => ⌜ρ' = ρ ∧ ds' = ds⌝ * $ (c - (e.size + 1)) * H) t Q δ) :
    OTriP O w p (fun ρ' ds' => ⌜ρ' = ρ ∧ ds' = ds⌝ * $ c * H) (.cond e s t) Q δ := by
  have hbr : OTriP O w p (fun ρ' ds' => ⌜ρ' = ρ ∧ ds' = ds⌝ * $ (c - (e.size + 1)) * H)
      (if v = 0 then t else s) Q δ := by
    by_cases hv : v = 0
    · rw [ite_eq_left hv]; exact ht hv
    · rw [ite_eq_right hv]; exact hs hv
  refine hbr.of_imp fun st ds₀ h hf c₀ hpre hd hin hok hw => ?_
  obtain ⟨⟨hρ, hds⟩, hH⟩ := Assn.pure_credits_apply.mp hpre
  have hev := he.eval hρ hH hok hin.of_union_left
  refine ⟨st, ds₀, h, hf, c₀ - (e.size + 1),
    Assn.pure_credits_apply.mpr ⟨⟨hρ, hds⟩, by rwa [sub_sub_sub_cancel_right]⟩,
    hd, hin, hok, hw, ?_⟩
  rintro ω ⟨o, st', ds', k, h', c', hrun, hq, hd', hin', hok', hk⟩
  exact ⟨o, st', ds', e.size + k + 1, h', c', runsO_cond_iff.mpr ⟨v, k, hev, hrun, rfl⟩, hq,
    hd', hin', hok', by push_cast; omega⟩

/-- The conditional with a separate bound for each branch. -/
theorem cond_max {ρ : Regs} {ds : σ} {c : ℤ} {H : Assn} {e : Expr} {v : ℕ} {t : Stmt}
    {Q : Outcome → Regs → σ → Assn} {δ₁ δ₂ : ENNReal} (he : EvalsToO O.isPriv w ρ H e v)
    (hs : v ≠ 0 → OTriP O w p (fun ρ' ds' => ⌜ρ' = ρ ∧ ds' = ds⌝ * $ (c - (e.size + 1)) * H) s Q δ₁)
    (ht : v = 0 → OTriP O w p (fun ρ' ds' => ⌜ρ' = ρ ∧ ds' = ds⌝ * $ (c - (e.size + 1)) * H) t Q δ₂) :
    OTriP O w p (fun ρ' ds' => ⌜ρ' = ρ ∧ ds' = ds⌝ * $ c * H) (.cond e s t) Q (max δ₁ δ₂) :=
  cond he (fun hv => (hs hv).mono_bound (le_max_left _ _))
    (fun hv => (ht hv).mono_bound (le_max_right _ _))

/-! ### Transfer across oracles -/

/-- **Transfer between two oracles with the same `isPriv`** for statements that never reach an
oracle procedure of either oracle. -/
theorem transfer {σ₁ σ₂ : Type} {O₁ : Oracle σ₁} {O₂ : Oracle σ₂}
    (hpriv : O₁.isPriv = O₂.isPriv) {P : Regs → Assn} {Q : Outcome → Regs → Assn} {δ : ENNReal}
    (ds₁ : σ₁) (ds₂ : σ₂)
    (hall : s.AllCalls p (fun g => O₁.call g = none ∧ O₂.call g = none))
    (ht : OTriP O₁ w p (fun ρ ds => ⌜ds = ds₁⌝ * P ρ) s (fun o ρ _ => Q o ρ) δ) :
    OTriP O₂ w p (fun ρ ds => ⌜ds = ds₂⌝ * P ρ) s
      (fun o ρ ds => ⌜ds = ds₂⌝ * Q o ρ) δ := by
  intro st ds h hf c hpre hd hin hok hw
  obtain ⟨rfl, hP⟩ := Assn.pure_mul_apply.mp hpre
  have hok₁ : h.AddrOkO O₁.isPriv w := hpriv ▸ hok
  refine le_trans (measure_mono ?_)
    (ht st ds₁ h hf c (Assn.pure_mul_apply.mpr ⟨rfl, hP⟩) hd hin hok₁ hw)
  intro ω hω hend
  apply hω
  obtain ⟨o, st', ds₁', k, h', c', hrun, hq, hd', hin', hok', hk⟩ := hend
  obtain ⟨_, hrun₂⟩ := hrun.transfer hpriv (ds₂ := ds) hall
  refine ⟨o, st', ds, k, h', c', hrun₂, ?_, hd', hin', hpriv ▸ hok', hk⟩
  rw [mul_assoc]; exact Assn.pure_mul_apply.mpr ⟨rfl, hq⟩

end OTriP

/-- **Transfer from plain `TriP`** to any oracle with `O.isPriv = fun _ => false` when `s` never
reaches an oracle index. -/
theorem TriP.toOracle {σ : Type} {O : Oracle σ} (hpriv : O.isPriv = fun _ => false)
    {w : ℕ} {p : Program} {s : Stmt} {P : Regs → Assn} {Q : Outcome → Regs → Assn} {δ : ENNReal}
    (ds₀ : σ) (hall : s.AllCalls p (fun g => O.call g = none)) (ht : TriP w p P s Q δ) :
    OTriP O w p (fun ρ ds => ⌜ds = ds₀⌝ * P ρ) s (fun o ρ ds => ⌜ds = ds₀⌝ * Q o ρ) δ := by
  have h1 : OTriP Oracle.none w p (fun ρ ds => ⌜ds = ()⌝ * P ρ) s (fun o ρ _ => Q o ρ) δ :=
    (triP_iff_otriP_none.mp ht).mono_pre fun _ _ => Assn.pure_mul_le.mpr fun _ => le_rfl
  exact h1.transfer hpriv.symm () ds₀ (fun g hg k hgk => ⟨rfl, hall g hg k hgk⟩)

end WordRAM
