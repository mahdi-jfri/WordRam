module

public import WordRAM.Wide.SimulateCallStmt
public import WordRAM.Wide.EntryProcs
public import WordRAM.Sep.Entry

/-!
# The main theorem for any host program with the right procedures

`wide_runsTo`: the entry of the host (procedure `0`) builds the trie of the input after the
encoded input, runs the guest code, writes the output at the heap pointer, and moves it down to
address `0`. The layout is fixed by offsets from the end of the input, so one host program works
for inputs of every length.

The proof has two parts. The first part (`entry_triPos`) is proved with `TriPos`, since the guest
code reads random bits. At its end the proof no longer owns all the cells below the heap pointer
(the dead frames of calls were given away), so the second part (`entryB_tri`, the move of the
output) is proved with `Tri` from a heap made afresh from the memory at that point
(`Assn.exists_list_of_listAt`). The two runs are joined with `runs_seq_iff`.
-/

@[expose] public section

open WordRAM.Sep

namespace WordRAM.Wide

/-! ### The layout of the entry -/

/-- The sizes that fix the layout of the host memory after the encoded input. If the encoded
input has `G` cells, then the cell `G` is not used, the trie root is at `G + oR`, the key buffer
at `G + oK`, the main frame at `G + oF` (its slot `R` at `G + oS`), and the heap starts at
`G + oH`. The host code holds only the offsets, so it does not depend on the input. -/
structure Lay where
  L : ℕ
  h : ℕ
  D : ℕ
  N : ℕ
  R : ℕ

namespace Lay

variable (l : Lay)

def oR (_l : Lay) : ℕ := 1
def oK : ℕ := l.oR + (l.L + 2 ^ l.h)
def oF : ℕ := l.oK + l.D
def oH : ℕ := l.oF + l.N * l.L
def oS : ℕ := l.oF + l.R * l.L

end Lay

theorem free_add_at (a n r b : ℕ) (hb : b = a + n) :
    Assn.free a (n + r) = Assn.free a n * Assn.free b r := by
  subst hb; exact Assn.free_add' a n r

/-- The cells after the input, cut along the layout. -/
theorem free_lay (l : Lay) {w G : ℕ} (hw : G + l.oH + 1 < 2 ^ w) :
    Assn.free G (2 ^ w - G) =
      Assn.free G 1 * Assn.free (G + l.oR) (l.L + 2 ^ l.h) * Assn.free (G + l.oK) l.D *
      Assn.free (G + l.oF) (l.N * l.L) * Assn.free (G + l.oH) (2 ^ w - (G + l.oH) - 1) *
      Assn.free (2 ^ w - 1) 1 := by
  have e1 : l.oR = 1 := rfl
  have e2 : l.oK = l.oR + (l.L + 2 ^ l.h) := rfl
  have e3 : l.oF = l.oK + l.D := rfl
  have e4 : l.oH = l.oF + l.N * l.L := rfl
  simp only [mul_assoc]
  rw [← free_add_at (G + l.oH) (2 ^ w - (G + l.oH) - 1) 1 (2 ^ w - 1) (by wr_omega),
    ← free_add_at (G + l.oF) (l.N * l.L) _ (G + l.oH) (by wr_omega),
    ← free_add_at (G + l.oK) l.D _ (G + l.oF) (by wr_omega),
    ← free_add_at (G + l.oR) (l.L + 2 ^ l.h) _ (G + l.oK) (by wr_omega),
    ← free_add_at G 1 _ (G + l.oR) (by wr_omega)]
  congr 1
  sep_omega

/-- The layout of the configuration `c`. It is reducible, so that `c.lay.L` is `c.L` for
`omega` and the tactics. -/
abbrev Cfg.lay (c : Cfg) : Lay := ⟨c.L, c.h, c.D, c.N, c.R⟩

/-! ### The entry -/

/-- The first part of the body of procedure `0`: the host code before the guest code, the call
of the guest procedure `0`, and `entryPost`, which writes the output at the heap pointer. -/
def entryA (oR oF pre base post : ℕ) : Stmt :=
  .seq (.call 1 pre [.reg 0])
    (.seq (.call 3 base [.bin .add (.reg 0) (.const oF), .reg 1, .bin .add (.reg 0) (.const oR)])
      (.call 4 post [.reg 0, .reg 3]))

/-- The second part: the output is moved down to address `0`, and its length returned. -/
def entryB (mv : ℕ) : Stmt := .seq (.call 5 mv [.reg 3, .const 0, .reg 4]) (.ret (.reg 4))

/-- The body of procedure `0` of the host. -/
def entryBody (oR oF pre base post mv : ℕ) : Stmt := .seq (entryA oR oF pre base post) (entryB mv)

/-- The steps of `entryA`: the code before the guest code, the guest code (`KS` host steps for
each guest step), and the code after it. -/
def entryCostA (c : Cfg) (A n l k : ℕ) : ℕ :=
  ((72 * c.D + 17 * c.L + 80) * n + 22 * c.L + 60) + KS c A * k +
    ((62 * c.D + 17 * c.L + 80) * l + 20 * c.L + 60) + 14 * c.L + 45

theorem buildF_initMem (x : List ℕ) : buildF x x.length = initMem x := by
  funext q
  simp only [buildF, initMem]
  split_ifs with hq
  · rfl
  · rw [List.getD_eq_default _ _ (by wr_omega)]

theorem keepsPosS_call {w : ℕ} {p : Program} {r f : ℕ} {args : List Expr} (hf : KeepsPos w p f) :
    KeepsPosS w p (.call r f args) :=
  keepsPosS_of (K := {f}) trivial (Set.mem_singleton f) fun _ hg => hg ▸ hf

set_option maxHeartbeats 1000000 in
/-- **The entry simulates the guest run.** Started with the encoded input at `0`, `entryA` ends
with the encoded guest output at the address in register `3`, and its length in register `4`. -/
theorem entry_triPos {c : Cfg} {w w' : ℕ} {p Q : Program} {ω : ℕ → Bool} {A : ℕ}
    (hc : c.Ok w w' p A) (hk : c.OkPos w p) (hW : c.OkW w') (hLB : c.L + 2 ^ c.h < 2 ^ w)
    (hQ : GuestOk c Q p) {pre post build out putK putL getL : ℕ}
    (hpre : p.procs[pre]? = some (entryPre c.L c.lay.oR c.lay.oK c.lay.oF c.lay.oH build putL))
    (hb : p.procs[build]? = some (wideBuild c.L c.D putK c.wr))
    (hpost : p.procs[post]? = some (entryPost c.L c.lay.oR c.lay.oK c.lay.oS getL out))
    (hout : p.procs[out]? = some (wideOut c.L c.D putK c.rd))
    (hput : Meets w p putK ((putLimbsSpec w c.D c.h).withCost fun _ _ => 22 * c.D + 10))
    (hputL : Meets w p putL ((putLimbsSpec w c.L c.h).withCost fun _ _ => 22 * c.L + 10))
    (hget : Meets w p getL ((getLimbsSpec w c.L c.h).withCost fun _ _ => 20 * c.L + 11))
    (hkpre : KeepsPos w p pre) (hkpost : KeepsPos w p post)
    {x : List ℕ} {body : Stmt} {o₁ : Outcome} {st₁ : State} {k₁ : ℕ}
    (hbody : Q.procs[0]? = some body)
    (hrun : Runs w' Q (wideBits w w' c.h c.D ω) body (startState [x.length] (initMem x) 0) o₁
      st₁ k₁)
    (hlen : x.length < 2 ^ w') (hx : ∀ v ∈ x, v < 2 ^ w')
    (hsp : c.L * x.length + c.lay.oH + x.length * (c.D * (c.L + 2 ^ c.h)) + Sp c * k₁ +
      c.L * o₁.value + 1 < 2 ^ w) :
    TriPos w p ω (fun n ρ => ⌜ρ = argRegs [c.L * x.length] ∧ n = 0⌝ *
        $ ((entryCostA c A x.length o₁.value k₁ : ℕ) : ℤ) *
        (Assn.list 0 (encode c.L c.h x) * Assn.free (c.L * x.length) (2 ^ w - c.L * x.length)))
      (entryA c.lay.oR c.lay.oF pre c.base post)
      (fun o _ ρ => ⌜o = .normal ∧ ρ 4 = o₁.value * c.L ∧ ρ 3 + c.L * o₁.value < 2 ^ w⌝ *
        Assn.list (ρ 3) (encode c.L c.h ((List.range o₁.value).map st₁.mem))) := by
  -- the layout
  have eR : c.lay.oR = 1 := rfl
  have eK : c.lay.oK = 1 + (c.L + 2 ^ c.h) := rfl
  have eF : c.lay.oF = 1 + (c.L + 2 ^ c.h) + c.D := rfl
  have eH : c.lay.oH = c.lay.oF + c.N * c.L := rfl
  have eS : c.lay.oS = c.lay.oF + c.R * c.L := rfl
  have hRN := hc.R_N
  have hD1 := hc.one_le_D
  have hDL := hc.D_le
  have hN : 1 ≤ c.N := by wr_omega
  have hL1 : 1 ≤ c.L := by wr_omega
  have hw1 : 1 < 2 ^ w := Nat.one_lt_two_pow (by have := hc.h_lt; wr_omega)
  have hpowD : 2 ^ w' ≤ 2 ^ (c.h * c.D) := Nat.pow_le_pow_right (by norm_num) hc.w'_le
  have hpowL : 2 ^ (c.h * c.D) ≤ 2 ^ (c.h * c.L) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hDL)
  obtain ⟨hproc0, hreg, hdep⟩ := hQ 0 body hbody
  rw [add_zero] at hproc0
  -- the guest start
  have hgw : WordsOk w' (startState [x.length] (initMem x) 0) := by
    refine ⟨fun r => ?_, fun a => ?_⟩
    · simp only [startState]
      rcases r with _ | r
      · simpa using hlen
      · simp
    · simp only [startState, initMem]
      rcases Nat.lt_or_ge a x.length with ha | ha
      · rw [List.getD_eq_getElem _ _ ha]; exact hx _ (List.getElem_mem ha)
      · rw [List.getD_eq_default _ _ ha]; exact Nat.two_pow_pos w'
  have hlo : o₁.value < 2 ^ w' := (Runs.wordsOk hrun hgw).2
  have hlw : o₁.value < 2 ^ w := by
    have : o₁.value ≤ c.L * o₁.value := Nat.le_mul_of_pos_left _ hL1
    wr_omega
  have hRL : c.R * c.L ≤ c.N * c.L := Nat.mul_le_mul_right _ (by wr_omega)
  have hpos0 : hostPos c w w' (startState [x.length] (initMem x) 0).pos = 0 := by
    simp [hostPos, startState]
  obtain ⟨M, hM⟩ : ∃ M, M = 2 ^ w - (c.L * x.length + c.lay.oH) - 1 := ⟨_, rfl⟩
  have hpreM := entryPre_meets (N := c.N) (h := c.h) hpre hb hput hputL hc.hwr
  have hpostM := entryPost_meets (D := c.D) (N := c.N) (R := c.R) (oF := c.lay.oF) hpost hout
    hput hget hc.hrd
  -- the credits after the first call
  obtain ⟨Cr, hCr⟩ : ∃ Cr, Cr = KS c A * k₁ + ((62 * c.D + 17 * c.L + 80) * o₁.value +
      20 * c.L + 60) + 14 * c.L + 42 := ⟨_, rfl⟩
  -- the code after the first call
  have hT2 : TriPos w p ω (fun n ρ => ⌜n = 0⌝ * ⨆ hp₁ : ℕ,
        ⌜ρ = Function.update (argRegs [c.L * x.length]) 1 hp₁⌝ * ($ ((Cr : ℕ) : ℤ) *
        (entryPreSpec w c.L c.h c.D c.N c.lay.oR c.lay.oK c.lay.oF c.lay.oH).post (x, M)
          [c.L * x.length] hp₁))
      (.seq (.call 3 c.base [.bin .add (.reg 0) (.const c.lay.oF), .reg 1,
          .bin .add (.reg 0) (.const c.lay.oR)])
        (.call 4 post [.reg 0, .reg 3]))
      (fun o _ ρ => ⌜o = .normal ∧ ρ 4 = o₁.value * c.L ∧ ρ 3 + c.L * o₁.value < 2 ^ w⌝ *
        Assn.list (ρ 3) (encode c.L c.h ((List.range o₁.value).map st₁.mem))) := by
    refine (TriPos.exists_pre (P := fun hp₁ n ρ => ⌜n = 0⌝ *
        (⌜ρ = Function.update (argRegs [c.L * x.length]) 1 hp₁⌝ * ($ ((Cr : ℕ) : ℤ) *
        (entryPreSpec w c.L c.h c.D c.N c.lay.oR c.lay.oK c.lay.oF c.lay.oH).post (x, M)
          [c.L * x.length] hp₁))) fun hp₁ => ?_).mono_pre
      fun n ρ => le_of_eq (Assn.mul_iSup _ _)
    refine (TriPos.exists_pre (P := fun ks' n ρ =>
        ⌜c.L * x.length + c.lay.oH ≤ hp₁ ∧
          hp₁ ≤ c.L * x.length + c.lay.oH + x.length * (c.D * (c.L + 2 ^ c.h)) ∧
          ks'.length = c.D⌝ * (⌜n = 0⌝ *
        (⌜ρ = Function.update (argRegs [c.L * x.length]) 1 hp₁⌝ * ($ ((Cr : ℕ) : ℤ) *
        (Assn.list 0 (encode c.L c.h x) *
          trie c.L c.h c.D (c.L * x.length + c.lay.oR) (buildF x x.length) *
          Assn.list (c.L * x.length + c.lay.oK) ks' *
          wides c.L c.h (c.L * x.length + c.lay.oF) c.N
            (Function.update (fun _ => 0) 0 x.length) *
          Assn.free hp₁ (c.L * x.length + c.lay.oH + M - hp₁))))))
      fun ks' => TriPos.pure_pre fun hhh => ?_).conseq (fun n ρ => ?_)
        fun o n ρ => Assn.le_mul_gc _
    rotate_left
    · simp only [entryPreSpec]
      sep_entail
    obtain ⟨hh1, hh2, hh3⟩ := hhh
    -- the guest code
    have hF : c.L * x.length + c.lay.oF + c.N * c.L < 2 ^ w := by wr_omega
    have hS := stmt_sim (ω := ω) hc hk hW hLB hQ k₁ body (startState [x.length] (initMem x) 0) o₁
      st₁ hrun hgw (dvd_zero _) hreg hdep (c.L * x.length + c.lay.oF)
      (c.L * x.length + c.lay.oR) hp₁ (c.L * x.length + c.lay.oH + M - hp₁) hF (by wr_omega)
      (by wr_omega) (by wr_omega) (by wr_omega)
    have hP := proc_sim (ω := ω) hc hk hF hS
    have hcall := TriPos.call_body (r := 3) (ρ := Function.update (argRegs [c.L * x.length]) 1 hp₁)
      (c := ((8 + ((62 * c.D + 17 * c.L + 80) * o₁.value + 20 * c.L + 60 + 3) : ℕ) : ℤ))
      (Fr := Assn.list 0 (encode c.L c.h x) * Assn.list (c.L * x.length + c.lay.oK) ks')
      (args := [.bin .add (.reg 0) (.const c.lay.oF), .reg 1,
        .bin .add (.reg 0) (.const c.lay.oR)]) hproc0 hP
      (fun n => EvalsArgs.cons
        (EvalsTo.add (EvalsTo.reg_eq (r := 0) (by simp [argRegs])) (EvalsTo.const (by wr_omega))
          (by wr_omega))
        (EvalsArgs.cons (EvalsTo.reg_eq (r := 1) (by simp))
          (EvalsArgs.cons
            (EvalsTo.add (EvalsTo.reg_eq (r := 0) (by simp [argRegs])) (EvalsTo.const (by wr_omega))
              (by wr_omega)) EvalsArgs.nil)))
    -- the code after the guest code
    have hrest : TriPos w p ω (fun n ρ => ⨆ v : ℕ,
          ⌜ρ = Function.update (Function.update (argRegs [c.L * x.length]) 1 hp₁) 3 v⌝ *
          ($ (((62 * c.D + 17 * c.L + 80) * o₁.value + 20 * c.L + 60 + 3 : ℕ) : ℤ) *
          (procPost c w w' st₁ o₁.value (c.L * x.length + c.lay.oF) (c.L * x.length + c.lay.oR)
            hp₁ (c.L * x.length + c.lay.oH + M - hp₁) (Sp c * k₁) v n *
          (Assn.list 0 (encode c.L c.h x) * Assn.list (c.L * x.length + c.lay.oK) ks'))))
        (.call 4 post [.reg 0, .reg 3])
        (fun o _ ρ => ⌜o = .normal ∧ ρ 4 = o₁.value * c.L ∧ ρ 3 + c.L * o₁.value < 2 ^ w⌝ *
          Assn.list (ρ 3) (encode c.L c.h ((List.range o₁.value).map st₁.mem))) := by
      refine TriPos.exists_pre fun v => ?_
      have hkS : KeepsPosS w p (.call 4 post [.reg 0, .reg 3]) := keepsPosS_call hkpost
      refine (TriPos.of_tri (ω := ω) (Tri.exists_pre (P := fun vals ρ => ⨆ g : ℕ → ℕ,
          ⌜(∀ a < 2 ^ w', g a = st₁.mem a) ∧ hp₁ ≤ v ∧ v ≤ hp₁ + Sp c * k₁⌝ *
          (⌜ρ = Function.update (Function.update (argRegs [c.L * x.length]) 1 hp₁) 3 v⌝ *
            $ (((62 * c.D + 17 * c.L + 80) * o₁.value + 20 * c.L + 60 + 3 : ℕ) : ℤ) *
            ((entryPostSpec w c.L c.h c.D c.N c.R c.lay.oR c.lay.oK c.lay.oF c.lay.oS).pre
              (o₁.value, vals, g, hp₁ + (c.L * x.length + c.lay.oH + M - hp₁) - v, ks')
              [c.L * x.length, v] * Assn.gc)))
          fun vals => Tri.exists_pre fun g => Tri.pure_pre fun hgv => ?_) hkS
          (hostPos c w w' st₁.pos)).conseq (fun n ρ => ?_)
        fun o n ρ => Assn.pure_mul_le.mpr fun _ => Assn.le_mul_gc _
      · obtain ⟨hg, hv1, hv2⟩ := hgv
        have hgm : (List.range o₁.value).map g = (List.range o₁.value).map st₁.mem :=
          List.map_congr_left fun a ha => hg a (by rw [List.mem_range] at ha; wr_omega)
        refine (tri_call_of (r := 4) hpostM
          (x := (o₁.value, vals, g, hp₁ + (c.L * x.length + c.lay.oH + M - hp₁) - v, ks'))
          (vs := [c.L * x.length, v])
          (ρ := Function.update (Function.update (argRegs [c.L * x.length]) 1 hp₁) 3 v)
          (c := ((3 : ℕ) : ℤ))
          (H := (entryPostSpec w c.L c.h c.D c.N c.R c.lay.oR c.lay.oK c.lay.oF c.lay.oS).pre
              (o₁.value, vals, g, hp₁ + (c.L * x.length + c.lay.oH + M - hp₁) - v, ks') [c.L * x.length, v] *
            $ (((62 * c.D + 17 * c.L + 80) * o₁.value + 20 * c.L + 60 : ℕ) : ℤ) * Assn.gc)
          (Fr := 1)
          (Q := fun ρ => ⌜ρ 4 = o₁.value * c.L ∧ ρ 3 + c.L * o₁.value < 2 ^ w⌝ *
            Assn.list (ρ 3) (encode c.L c.h ((List.range o₁.value).map g)))
          (EvalsArgs.cons (EvalsTo.reg_eq (by simp [argRegs]))
            (EvalsArgs.cons (EvalsTo.reg_eq (by simp)) EvalsArgs.nil))
          ?_ fun r => ?_).conseq (fun ρ => ?_) fun o ρ => ?_
        · simp only [Spec.withCost, mul_one]
          sep_entail
        · simp only [entryPostSpec, argsSize, Expr.size]
          sep_entail
        · sep_entail
        · rw [hgm]
          sep_entail
      · simp only [procPost, simInv, entryPostSpec]
        sep_entail
    refine (TriPos.seq_normal (hcall.conseq (fun n ρ => le_of_eq' rfl) fun o n ρ => ?_)
      hrest).conseq (fun n ρ => ?_) fun o n ρ => Assn.le_mul_gc _
    · simp only [argsSize, Expr.size]
      sep_entail
    · simp only [procPre, simInv]
      sep_entail
      · intro i _
        rcases i with _ | i <;> simp [startState]
      · intro i _
        rcases i with _ | i <;> simp [hlen]
      · intro a _
        rw [buildF_initMem]; rfl
  -- the first call
  have ht1 := tri_call_of (r := 1) hpreM (x := (x, M)) (vs := [c.L * x.length])
    (ρ := argRegs [c.L * x.length]) (c := ((Cr + 2 : ℕ) : ℤ))
    (H := (entryPreSpec w c.L c.h c.D c.N c.lay.oR c.lay.oK c.lay.oF c.lay.oH).pre (x, M)
      [c.L * x.length] *
      $ ((((72 * c.D + 17 * c.L + 80) * x.length + 22 * c.L + 60 : ℕ)) : ℤ))
    (Fr := 1)
    (Q := fun ρ => ⨆ hp₁ : ℕ,
        ⌜ρ = Function.update (argRegs [c.L * x.length]) 1 hp₁⌝ * ($ ((Cr : ℕ) : ℤ) *
        (entryPreSpec w c.L c.h c.D c.N c.lay.oR c.lay.oK c.lay.oF c.lay.oH).post (x, M)
          [c.L * x.length] hp₁))
    (EvalsArgs.cons (EvalsTo.reg_eq (r := 0) (by simp [argRegs])) EvalsArgs.nil)
    (by simp only [Spec.withCost, mul_one]; exact Assn.le_mul_gc _) (fun v => ?_)
  rotate_left
  · simp only [argsSize, Expr.size, Spec.withCost]
    sep_entail
  have hT1 := (TriPos.of_tri (ω := ω) ht1 (keepsPosS_call hkpre) 0).mono_post
    fun o n ρ => le_of_eq (mul_left_comm _ _ _)
  refine (TriPos.seq_normal hT1 hT2).conseq (fun n ρ => ?_) fun o n ρ => Assn.le_mul_gc _
  have hEC : entryCostA c A x.length o₁.value k₁ =
      ((72 * c.D + 17 * c.L + 80) * x.length + 22 * c.L + 60) + (Cr + 2) + 1 := by
    rw [entryCostA, hCr]; ring
  rw [free_lay c.lay (G := c.L * x.length) (w := w) (by wr_omega), hEC]
  simp only [entryPreSpec]
  sep_entail

theorem mem_encode_lt {L h w : ℕ} {x : List ℕ} (hh : 2 ^ h ≤ 2 ^ w) :
    ∀ v ∈ encode L h x, v < 2 ^ w := by
  intro v hv
  simp only [encode, List.mem_flatMap] at hv
  obtain ⟨_, -, hv⟩ := hv
  exact lt_of_lt_of_le (lt_of_mem_limbsOf hv) hh

/-! ### The end of the entry -/

/-- **The end of the entry**: the `m` cells at `k` of the list `zs` at `0` are moved down to `0`,
and `m` is returned. -/
theorem entryB_tri {w : ℕ} {p : Program} {mv : ℕ}
    (hmv : Meets w p mv ((moveDownSpec w).withCost fun x _ => 20 * x.2.2.2 + 10))
    (hw : 1 < 2 ^ w) {zs : List ℕ} {k m : ℕ} (hz : zs.length = k + m) {ρ₂ : Regs}
    (h3 : ρ₂ 3 = k) (h4 : ρ₂ 4 = m) :
    Tri w p (fun ρ => ⌜ρ = ρ₂⌝ * $ ((20 * m + 17 : ℕ) : ℤ) * Assn.list 0 zs) (entryB mv)
      (fun o _ => ⌜o = .returned m⌝ * Assn.list 0 (zs.drop k ++ zs.drop m)) := by
  have h2 : Tri w p (fun ρ => ⨆ r : ℕ, ⌜ρ = Function.update ρ₂ 5 r⌝ * $ ((2 : ℕ) : ℤ) *
      Assn.list 0 (zs.drop k ++ zs.drop m)) (.ret (.reg 4))
      (fun o _ => ⌜o = .returned m⌝ * Assn.list 0 (zs.drop k ++ zs.drop m)) := by
    refine Tri.exists_pre fun r => ?_
    refine (Tri.ret (ρ := Function.update ρ₂ 5 r) (c := ((2 : ℕ) : ℤ))
      (H := Assn.list 0 (zs.drop k ++ zs.drop m))
      (EvalsTo.reg_eq (r := 4) (v := m) (by simp [h4]))).conseq (fun ρ => le_of_eq' rfl) fun o ρ => ?_
    simp only [Expr.size]
    sep_entail
  have h1 := tri_call_of (r := 5) hmv (x := (0, zs, k, m)) (vs := [0 + k, 0, m]) (ρ := ρ₂)
    (c := ((6 : ℕ) : ℤ)) (H := (moveDownSpec w).pre (0, zs, k, m) [0 + k, 0, m] *
      $ ((20 * m + 10 : ℕ) : ℤ)) (Fr := 1)
    (Q := fun ρ => ⨆ r : ℕ, ⌜ρ = Function.update ρ₂ 5 r⌝ * $ ((2 : ℕ) : ℤ) *
      Assn.list 0 (zs.drop k ++ zs.drop m))
    (EvalsArgs.cons (EvalsTo.reg_eq (r := 3) (v := 0 + k) (by simp [h3]))
      (EvalsArgs.cons (EvalsTo.const (by wr_omega)) (EvalsArgs.cons (EvalsTo.reg_eq h4)
        EvalsArgs.nil)))
    (by simp only [Spec.withCost, mul_one]; exact Assn.le_mul_gc _) fun v => ?_
  · refine (Tri.seq_normal h1 h2).conseq (fun ρ => ?_) fun o ρ => Assn.le_mul_gc _
    simp only [moveDownSpec]
    sep_entail
  · simp only [moveDownSpec, argsSize, Expr.size]
    sep_entail

/-! ### The main theorem -/

/-- The steps of the host: `entryCostA`, the move of the `L * l` output cells, and the call of
procedure `0`. -/
def entryCost (c : Cfg) (A n l k : ℕ) : ℕ := entryCostA c A n l k + 20 * (l * c.L) + 20

/-- The memory that the host uses must have addresses below `2 ^ w`: the input, the layout, the
trie of the input, `Sp c` new cells for each guest step, and the output. -/
def spaceNeed (c : Cfg) (n l k : ℕ) : ℕ :=
  c.L * n + c.lay.oH + n * (c.D * (c.L + 2 ^ c.h)) + Sp c * k + c.L * l + 1

/-- **The wide machine.** Let the host program `p` hold the compiled guest program `Q` (from
`c.base` on, `GuestOk`), the host procedures of `c` (`c.Ok`, `c.OkPos`), the entry `entryBody`
as procedure `0`, and the host code before and after the guest code. If the guest, on input
`x` and with the random bits `wideBits w w' c.h c.D ω`, runs to the output `y` in `k` steps,
then the host, on the input `x` with each word cut into `c.L` limbs of `c.h` bits and with the
random bits `ω`, runs to the output `y` cut in the same way, in at most
`entryCost c A x.length y.length k` steps. The memory it uses, `spaceNeed c x.length y.length k`
cells, must have addresses below `2 ^ w`. -/
theorem wide_runsTo {c : Cfg} {w w' : ℕ} {p Q : Program} {ω : ℕ → Bool} {A : ℕ}
    (hc : c.Ok w w' p A) (hk : c.OkPos w p) (hW : c.OkW w') (hLB : c.L + 2 ^ c.h < 2 ^ w)
    (hQ : GuestOk c Q p) {pre post build out putK putL getL mv : ℕ}
    (h0 : p.procs[0]? = some (entryBody c.lay.oR c.lay.oF pre c.base post mv))
    (hpre : p.procs[pre]? = some (entryPre c.L c.lay.oR c.lay.oK c.lay.oF c.lay.oH build putL))
    (hb : p.procs[build]? = some (wideBuild c.L c.D putK c.wr))
    (hpost : p.procs[post]? = some (entryPost c.L c.lay.oR c.lay.oK c.lay.oS getL out))
    (hout : p.procs[out]? = some (wideOut c.L c.D putK c.rd))
    (hput : Meets w p putK ((putLimbsSpec w c.D c.h).withCost fun _ _ => 22 * c.D + 10))
    (hputL : Meets w p putL ((putLimbsSpec w c.L c.h).withCost fun _ _ => 22 * c.L + 10))
    (hget : Meets w p getL ((getLimbsSpec w c.L c.h).withCost fun _ _ => 20 * c.L + 11))
    (hmv : Meets w p mv ((moveDownSpec w).withCost fun x _ => 20 * x.2.2.2 + 10))
    (hkpre : KeepsPos w p pre) (hkpost : KeepsPos w p post)
    {x y : List ℕ} {k : ℕ} (hrun : RunsTo w' Q x (wideBits w w' c.h c.D ω) y k)
    (hx : ∀ v ∈ x, v < 2 ^ w') (hsp : spaceNeed c x.length y.length k < 2 ^ w) :
    ∃ cost, RunsTo w p (encode c.L c.h x) ω (encode c.L c.h y) cost ∧
      cost ≤ entryCost c A x.length y.length k := by
  -- the guest run is a call of procedure `0`
  obtain ⟨o, st, hcall, hy⟩ := runsTo_iff_exists_runs.mp hrun
  obtain ⟨vs, body, o₁, st₁, k₁, hargs, hbody, hrun₁, -, rfl, rfl⟩ := runs_call_iff.mp hcall
  have hlen : x.length < 2 ^ w' := by
    by_contra hn
    simp [evalArgs, Expr.eval, hn] at hargs
  have hvs : vs = [x.length] := by
    simp [evalArgs, Expr.eval, hlen] at hargs
    exact hargs.symm
  subst hvs
  have hy' : y = (List.range o₁.value).map st₁.mem := by
    rw [← hy]; simp
  have hyl : y.length = o₁.value := by rw [hy']; simp
  have hk₁ : k₁ ≤ argsSize [.const x.length] + k₁ + 1 := by wr_omega
  have hRN := hc.R_N
  have hDL := hc.D_le
  have hL1 : 1 ≤ c.L := by have := hc.one_le_D; wr_omega
  have hw1 : 1 < 2 ^ w := Nat.one_lt_two_pow (by have := hc.h_lt; wr_omega)
  have hSk : Sp c * k₁ ≤ Sp c * (argsSize [.const x.length] + k₁ + 1) :=
    Nat.mul_le_mul_left _ hk₁
  have hKk : KS c A * k₁ ≤ KS c A * (argsSize [.const x.length] + k₁ + 1) :=
    Nat.mul_le_mul_left _ hk₁
  simp only [spaceNeed] at hsp
  rw [hyl] at hsp
  have hEL : (encode c.L c.h x).length = c.L * x.length := length_encode _ _ _
  have ht := entry_triPos (ω := ω) hc hk hW hLB hQ hpre hb hpost hout hput hputL hget hkpre
    hkpost hbody hrun₁ hlen hx (by wr_omega)
  rw [← hEL] at ht
  -- the start of the host run
  generalize hin : encode c.L c.h x = input at ht hEL
  obtain ⟨T, hT⟩ : ∃ T, T = entryCostA c A x.length o₁.value k₁ := ⟨_, rfl⟩
  rw [← hT] at ht
  have hlenI : input.length < 2 ^ w := by wr_omega
  have hwords : ∀ v ∈ input, v < 2 ^ w := by
    rw [← hin]; exact mem_encode_lt (Nat.pow_le_pow_right (by norm_num) hc.h_lt.le)
  have hlist : ListAt (initMem input) 0 (input ++ List.replicate (2 ^ w - input.length) 0) :=
    listAt_append.mpr ⟨listAt_initMem input,
      (zeroFrom_initMem input).listAt_replicate (by wr_omega)⟩
  obtain ⟨h, hl, hinh, hok⟩ := Assn.exists_list_of_listAt (w := w) hlist (by simp; wr_omega)
  rw [Assn.list_append, zero_add] at hl
  have hmem : ∀ a, initMem input a < 2 ^ w := by
    intro a
    simp only [initMem]
    rcases Nat.lt_or_ge a input.length with ha | ha
    · rw [List.getD_eq_getElem _ _ ha]; exact hwords _ (List.getElem_mem ha)
    · rw [List.getD_eq_default _ _ ha]; exact Nat.two_pow_pos w
  have hpreA : (⌜argRegs [input.length] = argRegs [input.length] ∧ 0 = 0⌝ * $ (T : ℤ) *
      (Assn.list 0 input * Assn.free input.length (2 ^ w - input.length))) h (T : ℤ) :=
    Assn.pure_credits_apply.mpr ⟨⟨rfl, rfl⟩, by rw [sub_self]; exact hl⟩
  have hw0 : WordsOk w (startState [input.length] (initMem input) 0) :=
    wordsOk_startState (by simpa using hlenI) hmem
  -- the first part: the output at the heap pointer
  obtain ⟨oA, stA, kA, h', c', hrunA, hq, -, hin', -, hkA⟩ :=
    ht (startState [input.length] (initMem input) 0) h Heap.empty (T : ℤ) hpreA
      (Heap.disjoint_empty_right _) (by rwa [Heap.union_empty]) hok hw0
  rw [Heap.union_empty] at hin'
  obtain ⟨h₁, h₂, c₁, c₂, hd, rfl, rfl, hpost', hgc⟩ := hq
  obtain ⟨⟨hoA, h4, h3⟩, hlo⟩ := Assn.pure_mul_apply.mp hpost'
  subst hoA
  have hc₁ : 0 ≤ c₁ := Assn.noDebt_list _ _ _ _ hlo
  have hc₂ : 0 ≤ c₂ := hgc
  have hat : ListAt stA.mem (stA.regs 3) (encode c.L c.h ((List.range o₁.value).map st₁.mem)) :=
    Assn.listAt_of_list hlo ((Heap.in_union hd).mp hin').1
  have hwA : WordsOk w stA := (Runs.wordsOk hrunA hw0).1
  -- the second part: a new heap that owns the cells up to the end of the output
  obtain ⟨hp', hhp⟩ : ∃ hp', hp' = stA.regs 3 := ⟨_, rfl⟩
  rw [← hhp] at hat h3
  obtain ⟨m, hm⟩ : ∃ m, m = o₁.value * c.L := ⟨_, rfl⟩
  rw [← hm] at h4
  have hmL : c.L * o₁.value = m := by rw [hm, mul_comm]
  rw [hmL] at h3
  have hz : ((List.range (hp' + m)).map stA.mem).length = hp' + m := by simp
  have hlz : ListAt stA.mem 0 ((List.range (hp' + m)).map stA.mem) := fun i hi => by
    simp only [List.getElem_map, List.getElem_range, zero_add]
  obtain ⟨hB, hlB, hinB, hokB⟩ := Assn.exists_list_of_listAt (w := w) hlz (by rw [hz]; wr_omega)
  have htB := entryB_tri hmv hw1 hz (ρ₂ := stA.regs) hhp.symm h4
  obtain ⟨oB, stB, kB, h'', hrunB, ⟨c'', hq''⟩, hin'', -, -, -, hkB⟩ :=
    Tri.runs htB (fun o ρ => (Assn.noDebt_pure _).mul (Assn.noDebt_list _ _)) (st := stA)
      (Assn.pure_credits_apply.mpr ⟨rfl, by rw [sub_self]; exact hlB⟩) hinB hokB hwA ω
  obtain ⟨g₁, g₂, d₁, d₂, hdg, rfl, rfl, hpostB, -⟩ := hq''
  obtain ⟨hoB, hloB⟩ := Assn.pure_mul_apply.mp hpostB
  subst hoB
  have hatB := Assn.listAt_of_list hloB ((Heap.in_union hdg).mp hin'').1
  have hdrop : ((List.range (hp' + m)).map stA.mem).drop hp' =
      encode c.L c.h ((List.range o₁.value).map st₁.mem) := by
    refine List.ext_getElem (by simp [hmL]) fun i hi _ => ?_
    simp only [List.getElem_drop, List.getElem_map, List.getElem_range]
    exact hat i (by simp [hmL] at hi ⊢; wr_omega)
  rw [hdrop] at hatB
  have hrunBody : Runs w p ω (entryBody c.lay.oR c.lay.oF pre c.base post mv)
      (startState [input.length] (initMem input) 0) (.returned m) stB (kA + kB + 1) :=
    runs_seq_iff.mpr (Or.inr ⟨stA, kA, kB, hrunA, hrunB, rfl⟩)
  refine ⟨argsSize [.const input.length] + (kA + kB + 1) + 1, ?_, ?_⟩
  · refine runsTo_iff_exists_runs.mpr ⟨.normal,
      { stB with regs := Function.update (fun _ => 0) 0 (Outcome.returned m).value },
      runs_call_iff.mpr ⟨[input.length], _, .returned m, stB, kA + kB + 1,
        by simp [evalArgs, Expr.eval, hlenI], h0, hrunBody, rfl, rfl, rfl⟩, ?_⟩
    simp only [Function.update_self, Outcome.value]
    rw [hy']
    refine List.ext_getElem (by simp [hmL]) fun i hi _ => ?_
    simp only [List.getElem_map, List.getElem_range]
    simp only [List.length_map, List.length_range] at hi
    have hi' : i < (encode c.L c.h ((List.range o₁.value).map st₁.mem)).length := by
      simp only [length_encode, List.length_map, List.length_range]; wr_omega
    have := hatB i (by simp at hi' ⊢; wr_omega)
    rw [zero_add, List.getElem_append_left hi'] at this
    exact this
  · have hA : kA ≤ T := by wr_omega
    have hBk : kB ≤ 20 * m + 17 := by wr_omega
    have hmono : entryCostA c A x.length o₁.value k₁ ≤
        entryCostA c A x.length o₁.value (argsSize [.const x.length] + k₁ + 1) := by
      simp only [entryCostA]; wr_omega
    have ha : argsSize [Expr.const input.length] = 1 := rfl
    rw [entryCost, hyl, ← hm]
    wr_omega

end WordRAM.Wide
