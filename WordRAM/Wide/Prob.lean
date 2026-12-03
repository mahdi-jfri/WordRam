module

public import WordRAM.Wide.Main
public import WordRAM.Coins

/-!
# The random bits of the guest keep their distribution

The guest reads its random bits from the host bits through `wideBits w w' h D`. This file shows
that this map sends the fair coins `coins` to `coins` (`coins_map_wideBits`), since `wideBit` is
injective (`wideBit_injective`). So any statement "except with probability `δ`" about the guest
gives the same statement about the host (`coins_not_le_of_wideBits`, and `wide_prob` for the
main theorem).
-/

@[expose] public section

open MeasureTheory

namespace WordRAM.Wide

/-- `wideBit` is injective: bit `i` of the guest is `q * w' + j * h + t` with `j < D` and
`t < h`, and it goes to `q * (D * w) + j * w + t`, from which `q`, `j` and `t` can be read. -/
theorem wideBit_injective {w w' h D : ℕ} (hh : 1 ≤ h) (hhw : h ≤ w) (hw' : 1 ≤ w')
    (hD : w' ≤ h * D) : Function.Injective (wideBit w w' h D) := by
  -- the low part `s i = j * w + t` is below `D * w`
  have hs : ∀ i, (i % w') / h * w + (i % w') % h < D * w := by
    intro i
    have hr : i % w' < h * D := lt_of_lt_of_le (Nat.mod_lt _ (by wr_omega)) hD
    have hj : (i % w') / h < D := by
      rw [Nat.div_lt_iff_lt_mul (by wr_omega)]; rw [mul_comm]; exact hr
    have ht : (i % w') % h < w := lt_of_lt_of_le (Nat.mod_lt _ (by wr_omega)) hhw
    calc (i % w') / h * w + (i % w') % h < (i % w') / h * w + w := by wr_omega
      _ = ((i % w') / h + 1) * w := by ring
      _ ≤ D * w := Nat.mul_le_mul_right _ hj
  have hDw : 0 < D * w := lt_of_le_of_lt (Nat.zero_le _) (hs 0)
  intro i i' he
  simp only [wideBit] at he
  rw [add_assoc, add_assoc] at he
  -- the block of `D` host words
  have hq : i / w' = i' / w' := by
    have := congrArg (· / (D * w)) he
    rwa [mul_comm (i / w'), mul_comm (i' / w'), Nat.mul_add_div hDw, Nat.mul_add_div hDw,
      Nat.div_eq_of_lt (hs i), Nat.div_eq_of_lt (hs i'), add_zero, add_zero] at this
  have hlow : (i % w') / h * w + (i % w') % h = (i' % w') / h * w + (i' % w') % h := by
    rw [hq] at he; wr_omega
  have hw0 : 0 < w := by wr_omega
  have ht : (i % w') % h = (i' % w') % h := by
    have := congrArg (· % w) hlow
    rwa [mul_comm, Nat.mul_add_mod, mul_comm, Nat.mul_add_mod,
      Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by wr_omega)) hhw),
      Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by wr_omega)) hhw)] at this
  have hj : (i % w') / h = (i' % w') / h := by
    rw [ht] at hlow
    exact Nat.eq_of_mul_eq_mul_right hw0 (by wr_omega)
  have hr : i % w' = i' % w' := by
    rw [← Nat.div_add_mod (i % w') h, ← Nat.div_add_mod (i' % w') h, hj, ht]
  rw [← Nat.div_add_mod i w', ← Nat.div_add_mod i' w', hq, hr]

theorem measurable_wideBits (w w' h D : ℕ) : Measurable (wideBits w w' h D) :=
  measurable_pi_iff.mpr fun i => measurable_pi_apply (wideBit w w' h D i)

/-- **The guest bits are fair coins.** Under the host coins, the bits `wideBits w w' h D ω` that
the guest reads are again independent fair bits. -/
theorem coins_map_wideBits {w w' h D : ℕ} (hh : 1 ≤ h) (hhw : h ≤ w) (hw' : 1 ≤ w')
    (hD : w' ≤ h * D) : coins.map (wideBits w w' h D) = coins :=
  coins_map_of_injective (wideBit_injective hh hhw hw' hD)

/-- **From the guest to the host, except with probability `δ`.** If the host succeeds on `ω`
whenever the guest succeeds on `wideBits w w' h D ω`, and the guest fails with probability at most
`δ`, then the host fails with probability at most `δ`. The two events need not be measurable. -/
theorem coins_not_le_of_wideBits {w w' h D : ℕ} (hh : 1 ≤ h) (hhw : h ≤ w) (hw' : 1 ≤ w')
    (hD : w' ≤ h * D) {Guest Host : (ℕ → Bool) → Prop}
    (himp : ∀ ω, Guest (wideBits w w' h D ω) → Host ω) {δ : ENNReal}
    (hδ : coins {ω | ¬ Guest ω} ≤ δ) : coins {ω | ¬ Host ω} ≤ δ := by
  refine le_trans (measure_mono fun ω hω => ?_)
    (le_trans (coins_preimage_le_of_map_eq (measurable_wideBits w w' h D)
      (coins_map_wideBits hh hhw hw' hD) {ω | ¬ Guest ω}) hδ)
  exact fun hg => hω (himp ω hg)

/-! ### The main theorem, except with probability `δ` -/

/-- **The main theorem, in probability.** Let `Good` be any set of outputs. If the guest program
`Q` on input `x`, with fair random bits, ends with an output in `Good` within cost `k` except
with probability at most `δ`, then the host program `P.prog Q` on the encoded input, with fair
random bits, ends with the encoded output of some `y` in `Good` within cost
`P.cost x.length y.length k`, except with probability at most `δ`. The space bound must hold for
every output in `Good`. -/
theorem wide_prob (P : Par) {w w' : ℕ} {Q : Program}
    (hs : P.SizeOk w w') (hW : P.WordOk w') (hQ : P.GuestFits Q)
    {x : List ℕ} (hx : ∀ v ∈ x, v < 2 ^ w') {Good : List ℕ → Prop} {k : ℕ} {δ : ENNReal}
    (hsp : ∀ y, Good y → P.need x.length y.length k < 2 ^ w)
    (hδ : coins {ω | ¬ ∃ y k', RunsTo w' Q x ω y k' ∧ Good y ∧ k' ≤ k} ≤ δ) :
    coins {ω | ¬ ∃ y cost, RunsTo w (P.prog Q) (encode P.L P.h x) ω (encode P.L P.h y) cost ∧
      Good y ∧ cost ≤ P.cost x.length y.length k} ≤ δ := by
  have hw' : 1 ≤ w' := by have := hW.w'_eq; have := hW.one_le_top; wr_omega
  refine coins_not_le_of_wideBits (w := w) hs.one_le_h (by have := hs.two_h; wr_omega) hw' hs.w'_le
    (fun ω ⟨y, k', hrun, hgood, hk⟩ => ?_) hδ
  obtain ⟨cost, hR, hc⟩ := wide_main P hs hW hQ hrun hx
    (lt_of_le_of_lt (P.need_mono _ _ hk) (hsp y hgood))
  exact ⟨y, cost, hR, hgood, le_trans hc (P.cost_mono _ _ hk)⟩

end WordRAM.Wide
