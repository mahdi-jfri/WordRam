module

public import WordRAM.Sep.Rules
public import WordRAM.CoinsFresh
public import WordRAM.ProbRuns

/-!
# Triples that may fail with a small probability

`Tri w p P s Q` says what `s` does for every sequence of random bits. A randomized statement
that is wrong for a few sequences has no such triple. This file gives the triple that may fail.

* `EndsOk w p ω s Q st hf c`: the conclusion of `Tri` for one start and one sequence `ω`.
* `TriAt w p ω P s Q`: the triple for one fixed sequence `ω`. A `Tri` is a `TriAt` for every
  `ω` (`tri_iff_forall_triAt`).
* `TriP w p P s Q δ`: from every start, the sequences on which `s` does not end as the triple
  says have probability at most `δ` under `coins`.

The structural rules (consequence, frame, extraction from the pre) hold with the same bound,
since their proofs for `Tri` work for one sequence at a time (`TriP.of_imp`). The sequence rule
adds the bounds (`TriP.seq`). It rests on `coins_bind`: when a first part ends in a state that
depends only on the bits it read, the second part reads fresh bits, so its failure bound holds
again. The conditional keeps the bound (`TriP.cond`). The loop and the rule for a random word
are in `WordRAM/Sep/ProbLoop.lean`, and procedures in `WordRAM/Sep/ProbSpec.lean`.

No rule needs a measurability side condition, since `coins` is applied to every set as an outer
measure. The sets of good sequences are measurable all the same (`measurableSet_endsOk`), so the
bound also gives success with probability at least `1 - δ` (`TriP.one_sub_le`).
-/

@[expose] public section

open WordRAM.Sep MeasureTheory

namespace WordRAM

/-- The conclusion of `Tri`, for one start and one sequence of bits `ω`: `s` ends; the post
holds of the new registers, with some garbage, on new owned cells `h'` and credits `c'`; the
frame `hf` is unchanged; and the cost `k` satisfies `k + c' ≤ c`. -/
def EndsOk (w : ℕ) (p : Program) (ω : ℕ → Bool) (s : Stmt) (Q : Outcome → Regs → Assn)
    (st : State) (hf : Heap) (c : ℤ) : Prop :=
  ∃ o st' k h' c', Runs w p ω s st o st' k ∧ (Q o st'.regs * Assn.gc) h' c' ∧
    h'.Disjoint hf ∧ (h'.union hf).In st'.mem ∧ h'.AddrOk w ∧ (k : ℤ) + c' ≤ c

/-- The triple for one fixed sequence of random bits `ω`. -/
def TriAt (w : ℕ) (p : Program) (ω : ℕ → Bool) (P : Regs → Assn) (s : Stmt)
    (Q : Outcome → Regs → Assn) : Prop :=
  ∀ st h hf c, P st.regs h c → h.Disjoint hf → (h.union hf).In st.mem → h.AddrOk w →
    WordsOk w st → EndsOk w p ω s Q st hf c

/-- **The triple that may fail with probability at most `δ`.** The start is fixed first, and
then the bits are drawn. The failure event holds every way to go wrong: no end, a wrong post, a
changed frame, or too many steps. -/
def TriP (w : ℕ) (p : Program) (P : Regs → Assn) (s : Stmt) (Q : Outcome → Regs → Assn)
    (δ : ENNReal) : Prop :=
  ∀ st h hf c, P st.regs h c → h.Disjoint hf → (h.union hf).In st.mem → h.AddrOk w →
    WordsOk w st → coins {ω | ¬ EndsOk w p ω s Q st hf c} ≤ δ

variable {w : ℕ} {p : Program}

/-- `Tri` is `TriAt` for every sequence of bits: only the order of `∀ st` and `∀ ω` differs. -/
theorem tri_iff_forall_triAt {P : Regs → Assn} {s : Stmt} {Q : Outcome → Regs → Assn} :
    Tri w p P s Q ↔ ∀ ω, TriAt w p ω P s Q :=
  ⟨fun ht ω st h hf c => ht st ω h hf c, fun ht st ω h hf c => ht ω st h hf c⟩

/-! ### One sequence at a time -/

namespace EndsOk

variable {ω : ℕ → Bool} {s : Stmt} {Q Q' : Outcome → Regs → Assn} {st : State} {h hf : Heap}
  {c : ℤ}

/-- Weaken the post, up to garbage. -/
theorem mono_post (he : EndsOk w p ω s Q st hf c) (hQ : ∀ o ρ, Q o ρ ≤ Q' o ρ * Assn.gc) :
    EndsOk w p ω s Q' st hf c := by
  obtain ⟨o, st', k, h', c', hrun, hq, rest⟩ := he
  refine ⟨o, st', k, h', c', hrun, ?_, rest⟩
  rw [← Assn.mul_gc_mul_gc]
  exact Assn.mul_le_mul_of_le (hQ _ _) le_rfl _ _ hq

/-- More credits at the start. -/
theorem mono_credits (he : EndsOk w p ω s Q st hf c) {c' : ℤ} (hc : c ≤ c') :
    EndsOk w p ω s Q st hf c' := by
  obtain ⟨o, st', k, h', c'', hrun, hq, hd, hin, hok, hk⟩ := he
  exact ⟨o, st', k, h', c'', hrun, hq, hd, hin, hok, by omega⟩

/-- The frame rule for one sequence: cells `h₂` and credits `c₂` that satisfy `R` and lie in the
frame of the run may be moved from the frame to the post. -/
theorem frame {R : Assn} {h₂ : Heap} {c₁ c₂ : ℤ}
    (he : EndsOk w p ω s Q st (h₂.union hf) c₁) (hR : R h₂ c₂) (hok₂ : h₂.AddrOk w)
    (hd₂ : h₂.Disjoint hf) :
    EndsOk w p ω s (fun o ρ => Q o ρ * R) st hf (c₁ + c₂) := by
  obtain ⟨o, st', k, h', c', hrun, hq, hd', hin', hok', hk⟩ := he
  rw [Heap.disjoint_union_right] at hd'
  refine ⟨o, st', k, h'.union h₂, c' + c₂, hrun, ?_, Heap.disjoint_union_left.mpr ⟨hd'.2, hd₂⟩,
    by rwa [Heap.union_assoc], Heap.addrOk_union.mpr ⟨hok', hok₂⟩, by omega⟩
  rw [mul_right_comm]
  exact Assn.mul_intro hd'.1 hq hR

/-- Whether a start ends well depends only on the bits from its position on. -/
theorem congr_bits_ge (he : EndsOk w p ω s Q st hf c) {ω' : ℕ → Bool}
    (heq : ∀ i, st.pos ≤ i → ω' i = ω i) : EndsOk w p ω' s Q st hf c := by
  obtain ⟨o, st', k, h', c', hrun, rest⟩ := he
  exact ⟨o, st', k, h', c', hrun.congr_bits_ge heq, rest⟩

end EndsOk

/-- The failure event of a start depends only on the bits from its position on. -/
theorem dependsOn_not_endsOk (s : Stmt) (Q : Outcome → Regs → Assn) (st : State) (hf : Heap)
    (c : ℤ) :
    DependsOn (· ∈ {ω | ¬ EndsOk w p ω s Q st hf c}) {i | st.pos ≤ i} := by
  intro ω₁ ω₂ heq
  apply propext
  constructor
  · exact fun h₁ h₂ => h₁ (h₂.congr_bits_ge heq)
  · exact fun h₁ h₂ => h₁ (h₂.congr_bits_ge fun i hi => (heq i hi).symm)

/-- The event that a start ends well is measurable. -/
theorem measurableSet_endsOk (s : Stmt) (Q : Outcome → Regs → Assn) (st : State) (hf : Heap)
    (c : ℤ) : MeasurableSet {ω | EndsOk w p ω s Q st hf c} := by
  have heq : {ω | EndsOk w p ω s Q st hf c} =
      {ω | ∃ o st' k, Runs w p ω s st o st' k ∧ ∃ h' c', (Q o st'.regs * Assn.gc) h' c' ∧
        h'.Disjoint hf ∧ (h'.union hf).In st'.mem ∧ h'.AddrOk w ∧ (k : ℤ) + c' ≤ c} := by
    ext ω
    constructor
    · rintro ⟨o, st', k, h', c', hrun, rest⟩
      exact ⟨o, st', k, hrun, h', c', rest⟩
    · rintro ⟨o, st', k, hrun, h', c', rest⟩
      exact ⟨o, st', k, h', c', hrun, rest⟩
  rw [heq]
  exact measurableSet_exists_runs w p s st _

/-- A start that ends well for every sequence fails with probability `0`. -/
theorem coins_not_endsOk_of_forall {s : Stmt} {Q : Outcome → Regs → Assn} {st : State}
    {hf : Heap} {c : ℤ} (he : ∀ ω, EndsOk w p ω s Q st hf c) (δ : ENNReal) :
    coins {ω | ¬ EndsOk w p ω s Q st hf c} ≤ δ :=
  (measure_mono_null (t := ∅) (fun ω hω => (hω (he ω)).elim) measure_empty).le.trans
    zero_le

/-! ### The pattern lemma: a first part, then fresh bits -/

/-- **Fresh bits after a first part.** `F ω x` says that a first part, run on the bits `ω`, ends
with the middle result `x`, which has the position `pos x`. It has at most one end for each
`ω`, and it keeps it when `ω` changes only at positions `pos x` or above. The event `G x` of the
second part depends only on the bits from `pos x` on, and has probability at most `δ` for every
middle result that can occur. Then the first part ends with some `x` and `G x` follows with
probability at most `δ`. -/
theorem coins_bind {X : Type*} (pos : X → ℕ) (F : (ℕ → Bool) → X → Prop)
    (huniq : ∀ ω x y, F ω x → F ω y → x = y)
    (hkeep : ∀ ω ω' x, F ω x → (∀ i < pos x, ω' i = ω i) → F ω' x)
    (G : X → Set (ℕ → Bool)) (hG : ∀ x, DependsOn (· ∈ G x) {i | pos x ≤ i}) {δ : ENNReal}
    (hδ : ∀ ω x, F ω x → coins (G x) ≤ δ) :
    coins {ω | ∃ x, F ω x ∧ ω ∈ G x} ≤ δ := by
  classical
  let τ : (ℕ → Bool) → Option (ℕ × X) := fun ω =>
    if hx : ∃ x, F ω x then some (pos hx.choose, hx.choose) else none
  have hτ_some : ∀ ω q x, τ ω = some (q, x) → q = pos x ∧ F ω x := by
    intro ω q x hω
    simp only [τ] at hω
    split_ifs at hω with hx
    simp only [Option.some.injEq, Prod.mk.injEq] at hω
    obtain ⟨rfl, rfl⟩ := hω
    exact ⟨rfl, hx.choose_spec⟩
  have hτ_of : ∀ ω x, F ω x → τ ω = some (pos x, x) := by
    intro ω x hFx
    have hx : ∃ x, F ω x := ⟨x, hFx⟩
    have hc : hx.choose = x := huniq ω _ _ hx.choose_spec hFx
    show (if hx : ∃ x, F ω x then some (pos hx.choose, hx.choose) else none) = some (pos x, x)
    rw [dite_eq_left hx, hc]
  have hτ : PrefixDetermined τ := by
    intro ω ω' q x hω heq
    obtain ⟨rfl, hFx⟩ := hτ_some ω q x hω
    exact hτ_of ω' x (hkeep ω ω' x hFx heq)
  let E : ℕ → X → Set (ℕ → Bool) := fun q x => {ω | q = pos x ∧ ω ∈ G x}
  have hE_dep : ∀ q x, DependsOn (· ∈ E q x) {i | q ≤ i} := by
    intro q x ω₁ ω₂ heq
    apply propext
    constructor
    · rintro ⟨rfl, hm⟩
      exact ⟨rfl, cast (hG x heq) hm⟩
    · rintro ⟨rfl, hm⟩
      exact ⟨rfl, cast (hG x heq).symm hm⟩
  have hE_prob : ∀ ω q x, τ ω = some (q, x) → coins (E q x) ≤ δ := fun ω q x hω =>
    le_trans (measure_mono fun _ hm => hm.2) (hδ ω x (hτ_some ω q x hω).2)
  refine le_trans (measure_mono ?_) (coins_fresh_bits τ hτ E hE_dep hE_prob)
  rintro ω ⟨x, hFx, hGx⟩
  exact ⟨pos x, x, hτ_of ω x hFx, rfl, hGx⟩

/-- **A start that runs `s`, then `t` on a normal end.** The failure of the whole statement `S`
from the start is at most the failure `δ₁` of `s` plus the bound `δ₂` of the triple of `t`. The
two hypotheses `hret` and `hnorm` say how a good end of `s` (by a return) or of `s` then `t`
gives a good end of `S`; they are about one sequence. The owned cells and credits of the middle
start are chosen from the middle state and the cost alone, so they do not depend on the bits
that `t` reads. Used for the sequence and for the loop. -/
theorem coins_not_endsOk_bind {s t S : Stmt} {R Q Q' : Outcome → Regs → Assn} {st : State}
    {hf : Heap} {c₀ c : ℤ} {δ₁ δ₂ : ENNReal} (hw : WordsOk w st)
    (hs : coins {ω | ¬ EndsOk w p ω s R st hf c₀} ≤ δ₁)
    (ht : TriP w p (fun ρ => R .normal ρ * Assn.gc) t Q δ₂)
    (hret : ∀ ω v st₁ k₁, Runs w p ω s st (.returned v) st₁ k₁ → ∀ h₁ c₁,
      (R (.returned v) st₁.regs * Assn.gc) h₁ c₁ → h₁.Disjoint hf → (h₁.union hf).In st₁.mem →
      h₁.AddrOk w → (k₁ : ℤ) + c₁ ≤ c₀ → EndsOk w p ω S Q' st hf c)
    (hnorm : ∀ ω st₁ k₁ c₁, Runs w p ω s st .normal st₁ k₁ → (k₁ : ℤ) + c₁ ≤ c₀ →
      EndsOk w p ω t Q st₁ hf c₁ → EndsOk w p ω S Q' st hf c) :
    coins {ω | ¬ EndsOk w p ω S Q' st hf c} ≤ δ₁ + δ₂ := by
  classical
  -- A middle start, for the middle state and the cost so far.
  let M : State × ℕ → Heap × ℤ → Prop := fun x m =>
    (R .normal x.1.regs * Assn.gc) m.1 m.2 ∧ m.1.Disjoint hf ∧ (m.1.union hf).In x.1.mem ∧
      m.1.AddrOk w ∧ (x.2 : ℤ) + m.2 ≤ c₀
  have hmid : ∀ x, ∃ m, (∃ m', M x m') → M x m := fun x => by
    by_cases hx : ∃ m', M x m'
    · obtain ⟨m, hm⟩ := hx
      exact ⟨m, fun _ => hm⟩
    · exact ⟨(Heap.empty, 0), fun h' => absurd h' hx⟩
  choose mid hmid using hmid
  let F : (ℕ → Bool) → State × ℕ → Prop := fun ω x =>
    Runs w p ω s st .normal x.1 x.2 ∧ ∃ m, M x m
  let G : State × ℕ → Set (ℕ → Bool) := fun x =>
    {ω | ¬ EndsOk w p ω t Q x.1 hf (mid x).2}
  have hB₂ : coins {ω | ∃ x, F ω x ∧ ω ∈ G x} ≤ δ₂ := by
    refine coins_bind (fun x => x.1.pos) F ?_ ?_ G
      (fun x => dependsOn_not_endsOk t Q x.1 hf _) ?_
    · rintro ω x y ⟨hx, -⟩ ⟨hy, -⟩
      obtain ⟨-, h1, h2⟩ := hx.det hy
      exact Prod.ext h1 h2
    · rintro ω ω' x ⟨hx, hm⟩ heq
      exact ⟨hx.congr_bits fun i _ hi => heq i hi, hm⟩
    · rintro ω x ⟨hx, hm⟩
      obtain ⟨hR, hd, hin, hok, -⟩ := hmid x hm
      exact ht x.1 (mid x).1 hf (mid x).2 hR hd hin hok (Runs.wordsOk hx hw).1
  refine le_trans (measure_mono ?_) (le_trans (measure_union_le _ _) (add_le_add hs hB₂))
  intro ω hω
  have hω : ¬ EndsOk w p ω S Q' st hf c := hω
  by_cases hend : EndsOk w p ω s R st hf c₀
  · obtain ⟨o, st₁, k₁, h₁, c₁, hrun, hq, hd, hin, hok, hk⟩ := hend
    cases o with
    | returned v => exact absurd (hret ω v st₁ k₁ hrun h₁ c₁ hq hd hin hok hk) hω
    | normal =>
      have hm : ∃ m, M (st₁, k₁) m := ⟨(h₁, c₁), hq, hd, hin, hok, hk⟩
      exact Or.inr ⟨(st₁, k₁), ⟨hrun, hm⟩, fun ht' =>
        hω (hnorm ω st₁ k₁ _ hrun (hmid _ hm).2.2.2.2 ht')⟩
  · exact Or.inl hend

/-! ### Structural rules -/

namespace TriP

variable {s : Stmt}

/-- **The pattern of the pointwise rules.** Each start of the new triple gives a start of the
old one such that, on every sequence, a good end of the old start gives a good end of the new
one. Then the bound carries over. -/
theorem of_imp {s' : Stmt} {P P' : Regs → Assn} {Q Q' : Outcome → Regs → Assn} {δ : ENNReal}
    (ht : TriP w p P s Q δ)
    (himp : ∀ st h hf c, P' st.regs h c → h.Disjoint hf → (h.union hf).In st.mem →
      h.AddrOk w → WordsOk w st →
      ∃ st₁ h₁ hf₁ c₁, P st₁.regs h₁ c₁ ∧ h₁.Disjoint hf₁ ∧ (h₁.union hf₁).In st₁.mem ∧
        h₁.AddrOk w ∧ WordsOk w st₁ ∧
        ∀ ω, EndsOk w p ω s Q st₁ hf₁ c₁ → EndsOk w p ω s' Q' st hf c) :
    TriP w p P' s' Q' δ := by
  intro st h hf c hP hd hin hok hw
  obtain ⟨st₁, h₁, hf₁, c₁, hP₁, hd₁, hin₁, hok₁, hw₁, himp⟩ := himp st h hf c hP hd hin hok hw
  refine le_trans (measure_mono ?_) (ht st₁ h₁ hf₁ c₁ hP₁ hd₁ hin₁ hok₁ hw₁)
  exact fun ω hω h' => hω (himp ω h')

/-- **From `Tri`.** A triple for every sequence fails with probability `0`. -/
theorem of_tri {P : Regs → Assn} {Q : Outcome → Regs → Assn} (ht : Tri w p P s Q) :
    TriP w p P s Q 0 :=
  fun st h hf c hP hd hin hok hw =>
    coins_not_endsOk_of_forall (fun ω => ht st ω h hf c hP hd hin hok hw) 0

/-- A triple that holds for every sequence outside a set `B` fails with probability at most
`coins B`. -/
theorem of_triAt {P : Regs → Assn} {Q : Outcome → Regs → Assn} (B : Set (ℕ → Bool))
    (ht : ∀ ω, ω ∉ B → TriAt w p ω P s Q) : TriP w p P s Q (coins B) := by
  intro st h hf c hP hd hin hok hw
  refine measure_mono fun ω hω => ?_
  by_contra hB
  exact hω (ht ω hB st h hf c hP hd hin hok hw)

/-- A larger bound. -/
theorem mono_bound {P : Regs → Assn} {Q : Outcome → Regs → Assn} {δ δ' : ENNReal}
    (ht : TriP w p P s Q δ) (hδ : δ ≤ δ') : TriP w p P s Q δ' :=
  fun st h hf c hP hd hin hok hw => le_trans (ht st h hf c hP hd hin hok hw) hδ

/-- Every triple holds with a bound of at least `1`, since `coins` is a probability measure. -/
theorem of_one_le {P : Regs → Assn} {Q : Outcome → Regs → Assn} {δ : ENNReal} (hδ : 1 ≤ δ) :
    TriP w p P s Q δ :=
  fun _ _ _ _ _ _ _ _ _ => le_trans prob_le_one hδ

/-- Weaken the post. -/
theorem mono_post {P : Regs → Assn} {Q Q' : Outcome → Regs → Assn} {δ : ENNReal}
    (ht : TriP w p P s Q δ) (hQ : ∀ o ρ, Q o ρ ≤ Q' o ρ) : TriP w p P s Q' δ :=
  ht.of_imp fun st h hf c hP hd hin hok hw => ⟨st, h, hf, c, hP, hd, hin, hok, hw,
    fun _ he => he.mono_post fun o ρ => le_trans (hQ o ρ) (Assn.le_mul_gc _)⟩

/-- Strengthen the pre. -/
theorem mono_pre {P P' : Regs → Assn} {Q : Outcome → Regs → Assn} {δ : ENNReal}
    (ht : TriP w p P s Q δ) (hP : ∀ ρ, P' ρ ≤ P ρ) : TriP w p P' s Q δ :=
  fun st h hf c hP' => ht st h hf c (hP _ _ _ hP')

/-- Garbage in the post may be left implicit. -/
theorem post_gc {P : Regs → Assn} {Q : Outcome → Regs → Assn} {δ : ENNReal}
    (ht : TriP w p P s (fun o ρ => Q o ρ * Assn.gc) δ) : TriP w p P s Q δ :=
  ht.of_imp fun st h hf c hP hd hin hok hw => ⟨st, h, hf, c, hP, hd, hin, hok, hw,
    fun _ he => he.mono_post fun _ _ => le_rfl⟩

/-- **The frame rule**, with the same bound. -/
theorem frame {P : Regs → Assn} {Q : Outcome → Regs → Assn} {δ : ENNReal}
    (ht : TriP w p P s Q δ) (R : Assn) :
    TriP w p (fun ρ => P ρ * R) s (fun o ρ => Q o ρ * R) δ := by
  refine ht.of_imp fun st h hf c hpre hd hin hok hw => ?_
  obtain ⟨h₁, h₂, c₁, c₂, hd₁₂, rfl, rfl, hP, hR⟩ := hpre
  rw [Heap.disjoint_union_left] at hd
  rw [Heap.union_assoc] at hin
  rw [Heap.addrOk_union] at hok
  exact ⟨st, h₁, h₂.union hf, c₁, hP, Heap.disjoint_union_right.mpr ⟨hd₁₂, hd.1⟩, hin, hok.1, hw,
    fun _ he => he.frame hR hok.2 hd.2⟩

/-- The frame rule with the frame on the left. -/
theorem frame_left {P : Regs → Assn} {Q : Outcome → Regs → Assn} {δ : ENNReal}
    (ht : TriP w p P s Q δ) (R : Assn) :
    TriP w p (fun ρ => R * P ρ) s (fun o ρ => R * Q o ρ) δ := by
  simpa only [mul_comm R] using ht.frame R

/-- Garbage in the pre may be thrown away. -/
theorem gc_pre {P : Regs → Assn} {Q : Outcome → Regs → Assn} {δ : ENNReal}
    (ht : TriP w p P s Q δ) : TriP w p (fun ρ => P ρ * Assn.gc) s Q δ :=
  post_gc (ht.frame Assn.gc)

/-- **Consequence** with the affine entailment on both sides, and a larger bound. -/
theorem conseq {P P' : Regs → Assn} {Q Q' : Outcome → Regs → Assn} {δ δ' : ENNReal}
    (ht : TriP w p P s Q δ) (hP : ∀ ρ, P' ρ ≤ P ρ * Assn.gc)
    (hQ : ∀ o ρ, Q o ρ ≤ Q' o ρ * Assn.gc) (hδ : δ ≤ δ') : TriP w p P' s Q' δ' :=
  (post_gc ((gc_pre ht).mono_pre hP |>.mono_post hQ)).mono_bound hδ

/-- A pure fact of the pre may be assumed. -/
theorem pure_pre {φ : Prop} {P : Regs → Assn} {Q : Outcome → Regs → Assn} {δ : ENNReal}
    (ht : φ → TriP w p P s Q δ) : TriP w p (fun ρ => ⌜φ⌝ * P ρ) s Q δ := by
  intro st h hf c hP
  obtain ⟨hφ, hP⟩ := Assn.pure_mul_apply.mp hP
  exact ht hφ st h hf c hP

/-- A choice made in the pre (`⨆`) may be fixed. The bound is the same for every choice. -/
theorem exists_pre {α : Sort*} {P : α → Regs → Assn} {Q : Outcome → Regs → Assn} {δ : ENNReal}
    (ht : ∀ x, TriP w p (P x) s Q δ) : TriP w p (fun ρ => ⨆ x, P x ρ) s Q δ := by
  intro st h hf c hP
  obtain ⟨x, hx⟩ := (Assn.iSup_apply _ h c).mp hP
  exact ht x st h hf c hx

/-- The registers at the start may be fixed, and they hold words. -/
theorem of_regs {P : Regs → Assn} {Q : Outcome → Regs → Assn} {δ : ENNReal}
    (ht : ∀ ρ₀, (∀ r, ρ₀ r < 2 ^ w) → TriP w p (fun ρ => ⌜ρ = ρ₀⌝ * P ρ) s Q δ) :
    TriP w p P s Q δ := by
  intro st h hf c hP hd hin hok hw
  exact ht st.regs hw.1 st h hf c (Assn.pure_mul_apply.mpr ⟨rfl, hP⟩) hd hin hok hw

/-- Word facts of the pre may be assumed (`WordFact`). -/
theorem of_wordFact {P : Regs → Assn} {Q : Outcome → Regs → Assn} {φ : Prop} {δ : ENNReal}
    (hφ : ∀ ρ, WordFact w (P ρ) φ) (ht : φ → TriP w p P s Q δ) : TriP w p P s Q δ := by
  intro st h hf c hP hd hin hok hw
  exact ht (hφ _ h c hP hok st.mem hin.of_union_left hw.2) st h hf c hP hd hin hok hw

/-- With measurability (`measurableSet_endsOk`), the bound is a bound from below on success. -/
theorem one_sub_le {P : Regs → Assn} {Q : Outcome → Regs → Assn} {δ : ENNReal}
    (ht : TriP w p P s Q δ) {st : State} {h hf : Heap} {c : ℤ} (hP : P st.regs h c)
    (hd : h.Disjoint hf) (hin : (h.union hf).In st.mem) (hok : h.AddrOk w) (hw : WordsOk w st) :
    1 - δ ≤ coins {ω | EndsOk w p ω s Q st hf c} := by
  have hm := measurableSet_endsOk (w := w) (p := p) s Q st hf c
  have hcompl : coins {ω | EndsOk w p ω s Q st hf c}ᶜ ≤ δ := ht st h hf c hP hd hin hok hw
  rw [tsub_le_iff_right, ← measure_univ (μ := coins), ← measure_add_measure_compl hm]
  gcongr

/-! ### Sequence and conditional -/

/-- **The sequence rule.** The bounds add. A sequence pays one step. If `s` returns, the
sequence returns, so the post of `s` for a return must give the post of the sequence. -/
theorem seq {t : Stmt} {P : Regs → Assn} {R Q : Outcome → Regs → Assn} {δ₁ δ₂ : ENNReal}
    (hs : TriP w p P s R δ₁) (ht : TriP w p (R .normal) t Q δ₂)
    (hret : ∀ v ρ, R (.returned v) ρ ≤ Q (.returned v) ρ * Assn.gc) :
    TriP w p (fun ρ => $ 1 * P ρ) (.seq s t) Q (δ₁ + δ₂) := by
  intro st h hf c hpre hd hin hok hw
  have hP := Assn.credits_mul_apply.mp hpre
  refine coins_not_endsOk_bind hw (hs st h hf (c - 1) hP hd hin hok hw) ht.gc_pre ?_ ?_
  · intro ω v st₁ k₁ hrun h₁ c₁ hq hd₁ hin₁ hok₁ hk
    refine ⟨.returned v, st₁, k₁ + 1, h₁, c₁, runs_seq_iff.mpr (Or.inl ⟨v, k₁, hrun, rfl, rfl⟩),
      ?_, hd₁, hin₁, hok₁, by push_cast; omega⟩
    rw [← Assn.mul_gc_mul_gc]
    exact Assn.mul_le_mul_of_le (hret v _) le_rfl _ _ hq
  · rintro ω st₁ k₁ c₁ hrun hk ⟨o₂, st₂, k₂, h₂, c₂, hrun₂, hq₂, hd₂, hin₂, hok₂, hk₂⟩
    exact ⟨o₂, st₂, k₁ + k₂ + 1, h₂, c₂,
      runs_seq_iff.mpr (Or.inr ⟨st₁, k₁, k₂, hrun, hrun₂, rfl⟩), hq₂, hd₂, hin₂, hok₂,
      by push_cast; omega⟩

/-- A sequence whose first part ends normally. -/
theorem seq_normal {t : Stmt} {P R : Regs → Assn} {Q : Outcome → Regs → Assn} {δ₁ δ₂ : ENNReal}
    (hs : TriP w p P s (fun o ρ => ⌜o = .normal⌝ * R ρ) δ₁) (ht : TriP w p R t Q δ₂) :
    TriP w p (fun ρ => $ 1 * P ρ) (.seq s t) Q (δ₁ + δ₂) := by
  refine seq hs (ht.mono_pre fun ρ => ?_) fun v ρ => ?_
  · exact Assn.pure_mul_le.mpr fun _ => le_rfl
  · exact Assn.pure_mul_le.mpr fun h => absurd h (by simp)

/-- **The conditional.** The pre fixes the registers, so the value of the test is the same on
every sequence, and only one branch runs. The bound is the bound of that branch. -/
theorem cond {ρ : Regs} {c : ℤ} {H : Assn} {e : Expr} {v : ℕ} {t : Stmt}
    {Q : Outcome → Regs → Assn} {δ : ENNReal} (he : EvalsTo w ρ H e v)
    (hs : v ≠ 0 → TriP w p (fun ρ' => ⌜ρ' = ρ⌝ * $ (c - (e.size + 1)) * H) s Q δ)
    (ht : v = 0 → TriP w p (fun ρ' => ⌜ρ' = ρ⌝ * $ (c - (e.size + 1)) * H) t Q δ) :
    TriP w p (fun ρ' => ⌜ρ' = ρ⌝ * $ c * H) (.cond e s t) Q δ := by
  have hbr : TriP w p (fun ρ' => ⌜ρ' = ρ⌝ * $ (c - (e.size + 1)) * H)
      (if v = 0 then t else s) Q δ := by
    by_cases hv : v = 0
    · rw [ite_eq_left hv]; exact ht hv
    · rw [ite_eq_right hv]; exact hs hv
  refine hbr.of_imp fun st h hf c₀ hpre hd hin hok hw => ?_
  obtain ⟨hρ, hH⟩ := Assn.pure_credits_apply.mp hpre
  have hev := he.eval hρ hH hin.of_union_left
  refine ⟨st, h, hf, c₀ - (e.size + 1),
    Assn.pure_credits_apply.mpr ⟨hρ, by rwa [sub_sub_sub_cancel_right]⟩, hd, hin, hok, hw, ?_⟩
  rintro ω ⟨o, st', k, h', c', hrun, hq, hd', hin', hok', hk⟩
  exact ⟨o, st', e.size + k + 1, h', c', runs_cond_iff.mpr ⟨v, k, hev, hrun, rfl⟩, hq, hd', hin',
    hok', by push_cast; omega⟩

/-- The conditional with a bound for each branch: the larger one holds. -/
theorem cond_max {ρ : Regs} {c : ℤ} {H : Assn} {e : Expr} {v : ℕ} {t : Stmt}
    {Q : Outcome → Regs → Assn} {δ₁ δ₂ : ENNReal} (he : EvalsTo w ρ H e v)
    (hs : v ≠ 0 → TriP w p (fun ρ' => ⌜ρ' = ρ⌝ * $ (c - (e.size + 1)) * H) s Q δ₁)
    (ht : v = 0 → TriP w p (fun ρ' => ⌜ρ' = ρ⌝ * $ (c - (e.size + 1)) * H) t Q δ₂) :
    TriP w p (fun ρ' => ⌜ρ' = ρ⌝ * $ c * H) (.cond e s t) Q (max δ₁ δ₂) :=
  cond he (fun hv => (hs hv).mono_bound (le_max_left _ _))
    (fun hv => (ht hv).mono_bound (le_max_right _ _))

end TriP

end WordRAM
