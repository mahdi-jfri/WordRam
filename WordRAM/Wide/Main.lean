module

public import WordRAM.Wide.Link

/-!
# The main theorem for the linked host program

`wide_main`: every run of a guest program `Q` with words of `w'` bits is a run of the host
program `P.prog Q` with words of `w` bits, on the input and output written as `L` limbs of `h`
bits per guest word. The host program is one linked program, so the theorem has no hypothesis
about a procedure. Its hypotheses are sizes only.

The guest random bits are read from the host bits `ω` by `wideBits`. The cost is at most
`P.cost`, which is linear in the length of the input, of the output and in the guest cost `k`,
with a factor `P.A + 90 D + 57 L + 200` per guest step. Here `P.A` is the cost of one wide
operation, of order `h * L ^ 2` because of the long division. One host program serves inputs
of every length: the only bound is that the memory it uses, `P.need`, has addresses below
`2 ^ w`.
-/

@[expose] public section

open WordRAM.Sep WordRAM.Std

namespace WordRAM.Wide

namespace Par

variable (P : Par)

/-- The cost bound of the host run, for an input of `n` words, an output of `l` words and a
guest run of cost `k`. -/
def cost (n l k : ℕ) : ℕ :=
  (72 * P.D + 17 * P.L + 80) * n + (P.A + 90 * P.D + 57 * P.L + 200) * k +
    (62 * P.D + 37 * P.L + 80) * l + 56 * P.L + 185

/-- The new host cells of one guest step. -/
def space : ℕ := P.N * P.L + P.D * (P.L + 2 ^ P.h)

/-- The memory that the host uses, for an input of `n` words, an output of `l` words and a guest
run of cost `k`: the encoded input, the root, the key buffer and the main frame, the trie of the
input, `P.space` cells per guest step, the output, and one cell more. -/
def need (n l k : ℕ) : ℕ :=
  P.L * n + P.lay.oH + n * (P.D * (P.L + 2 ^ P.h)) + P.space * k + P.L * l + 1

/-- The sizes of a guest word: `D` limbs of `h` bits, the last of `top` bits. -/
structure WordOk (w' : ℕ) : Prop where
  w'_eq : w' = (P.D - 1) * P.h + P.top
  one_le_top : 1 ≤ P.top
  top_le : P.top ≤ P.h

/-- The procedures of the guest program `Q` use registers below `R` and need at most `N` frame
slots. -/
def GuestFits (Q : Program) : Prop :=
  ∀ (f : ℕ) (body : Stmt), Q.procs[f]? = some body → body.regBound ≤ P.R ∧
    P.R + 2 + stmtDepth body ≤ P.N

theorem entryCost_eq (idx : WName → ℕ) (n l k : ℕ) :
    entryCost (P.cfg idx) P.A n l k = P.cost n l k := by
  simp only [entryCost, entryCostA, KS, KE, cfg_L, cfg_D, cost]
  ring

theorem cost_mono (n l : ℕ) {k k' : ℕ} (hk : k' ≤ k) : P.cost n l k' ≤ P.cost n l k := by
  have := Nat.mul_le_mul_left (P.A + 90 * P.D + 57 * P.L + 200) hk
  simp only [cost]; wr_omega

theorem need_mono (n l : ℕ) {k k' : ℕ} (hk : k' ≤ k) : P.need n l k' ≤ P.need n l k := by
  have := Nat.mul_le_mul_left P.space hk
  simp only [need]; wr_omega

end Par

/-- **The main theorem.** Let `Q` be a guest program whose procedures use at most `R` registers
and need at most `N` frame slots. Every run of `Q` with words of `w'` bits, on input `x`, with
the random bits `wideBits w w' h D ω`, output `y` and cost `k`, gives a run of the linked host
program `P.prog Q` with words of `w` bits, on the input `encode L h x`, with the random bits
`ω`, output `encode L h y` and cost at most `P.cost x.length y.length k`. The memory that the
host uses, `P.need x.length y.length k` cells, must have addresses below `2 ^ w`. There is no
other bound on the input or on the output. -/
theorem wide_main (P : Par) {w w' : ℕ} {Q : Program} {ω : ℕ → Bool}
    (hs : P.SizeOk w w') (hW : P.WordOk w') (hQ : P.GuestFits Q)
    {x y : List ℕ} {k : ℕ} (hrun : RunsTo w' Q x (wideBits w w' P.h P.D ω) y k)
    (hx : ∀ v ∈ x, v < 2 ^ w') (hsp : P.need x.length y.length k < 2 ^ w) :
    ∃ cost, RunsTo w (P.prog Q) (encode P.L P.h x) ω (encode P.L P.h y) cost ∧
      cost ≤ P.cost x.length y.length k := by
  have hW' : (P.cfg (linkIndex (P.mods Q))).OkW w' := ⟨hW.w'_eq, hW.one_le_top, hW.top_le⟩
  have eH : P.lay.oH = 1 + (P.L + 2 ^ P.h) + P.D + P.N * P.L := rfl
  have h3L : 3 * P.L ≤ P.N * P.L := Nat.mul_le_mul_right _ (by have := hs.R_N; wr_omega)
  have hn : P.need x.length y.length k = spaceNeed (P.cfg (linkIndex (P.mods Q))) x.length
      y.length k := rfl
  have hLB : P.L + 2 ^ P.h < 2 ^ w := by simp only [Par.need] at hsp; sep_omega
  have hLL : P.L + P.L < 2 ^ w := by simp only [Par.need] at hsp; sep_omega
  have hWm := P.placed_entry Q
  have hput := putLimbs_meets (w := w) (h := P.h)
    (hWm.get (n := "putK") (b := fun _ => putLimbs P.D (2 ^ P.h)) (by simp [Par.entryProcs, entryProcsMod]))
  have hputL := putLimbs_meets (w := w) (h := P.h)
    (hWm.get (n := "putL") (b := fun _ => putLimbs P.L (2 ^ P.h)) (by simp [Par.entryProcs, entryProcsMod]))
  have hget := getLimbs_meets (w := w) (h := P.h)
    (hWm.get (n := "getL") (b := fun _ => getLimbs P.L (2 ^ P.h)) (by simp [Par.entryProcs, entryProcsMod]))
  have hmv := moveDown_meets (w := w)
    (hWm.get (n := "moveDown") (b := fun _ => moveDown) (by simp [Par.entryProcs, entryProcsMod]))
  have hpre := hWm.get (n := "entryPre") (b := fun i => entryPre P.L P.lay.oR P.lay.oK P.lay.oF
    P.lay.oH (i "wideBuild") (i "putL")) (by simp [Par.entryProcs, entryProcsMod])
  have hb := hWm.get (n := "wideBuild") (b := fun i => wideBuild P.L P.D (i "putK")
    (i "trieWrite")) (by simp [Par.entryProcs, entryProcsMod])
  have hpost := hWm.get (n := "entryPost") (b := fun i => entryPost P.L P.lay.oR P.lay.oK
    P.lay.oS (i "getL") (i "wideOut")) (by simp [Par.entryProcs, entryProcsMod])
  have hout := hWm.get (n := "wideOut") (b := fun i => wideOut P.L P.D (i "putK")
    (i "trieRead")) (by simp [Par.entryProcs, entryProcsMod])
  have h0 : (P.prog Q).procs[0]? = some (entryBody (P.cfg (linkIndex (P.mods Q))).lay.oR
      (P.cfg (linkIndex (P.mods Q))).lay.oF (linkIndex (P.mods Q) (.inl "entryPre"))
      (P.cfg (linkIndex (P.mods Q))).base (linkIndex (P.mods Q) (.inl "entryPost"))
      (linkIndex (P.mods Q) (.inl "moveDown"))) := by
    rw [Par.cfg_lay, Par.cfg_base]
    exact P.prog_entry Q
  obtain ⟨cost, hR, hc⟩ := wide_runsTo (c := P.cfg (linkIndex (P.mods Q)))
    (P.ok hs hLL) (P.okPos w Q) hW' hLB (P.guestOk Q hQ) h0 hpre hb hpost hout
    hput hputL hget hmv (P.keepsPos w Q (by simp [Par.hostNames]))
    (P.keepsPos w Q (by simp [Par.hostNames])) hrun hx (by rw [← hn]; exact hsp)
  exact ⟨cost, hR, le_of_le_of_eq hc (P.entryCost_eq _ _ _ _)⟩

end WordRAM.Wide
