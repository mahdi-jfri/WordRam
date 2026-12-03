module

public import WordRAM.Wide.Theorem
public import WordRAM.Wide.Ops
public import WordRAM.Module

/-!
# The linked host program

This file puts all procedures of the host in one program: the entry, the procedures of the
entry (`entryProcsMod`) and of the operations (`opsMod`), the trie (`trieMod`), the procedures of
`WordRAM/Std/` that these call, and the compiled guest procedures (`guestMod`). The linker
`link` of `WordRAM/Module.lean` chooses the indices.

The host procedures have names of type `String`, and guest procedure `f` has the name
`Sum.inr f`. So the names are distinct for every guest program, by `mods_nodup`.

The result used later is `Par.ok`: the linked program meets all assumptions of `wide_runsTo`
on the callees.
-/

@[expose] public section

open WordRAM.Sep WordRAM.Std

namespace WordRAM.Wide

/-! ### Statements without calls -/

/-- The statement calls no procedure. -/
def _root_.WordRAM.Stmt.noCall : Stmt → Bool
  | .call _ _ _ => false
  | .seq s t => s.noCall && t.noCall
  | .cond _ s t => s.noCall && t.noCall
  | .loop _ b => b.noCall
  | _ => true

theorem noCall_callsIn {S : Set ℕ} {s : Stmt} (h : s.noCall = true) : s.CallsIn S := by
  induction s with
  | call => simp [Stmt.noCall] at h
  | seq s t ihs iht =>
    simp only [Stmt.noCall, Bool.and_eq_true] at h
    exact ⟨ihs h.1, iht h.2⟩
  | cond e s t ihs iht =>
    simp only [Stmt.noCall, Bool.and_eq_true] at h
    exact ⟨ihs h.1, iht h.2⟩
  | loop e b ih => exact ih h
  | _ => trivial

/-! ### Names and modules -/

/-- Names of host procedures are strings. Guest procedure `f` is `Sum.inr f`. -/
abbrev WName := String ⊕ ℕ

/-- A module with string names, as a module with names of type `WName`. -/
def liftMod (m : Module String) : Module WName :=
  ⟨m.procs.map fun q => (.inl q.1, fun idx => q.2 fun n => idx (.inl n))⟩

theorem liftMod_placed {m : Module String} {p : Program} {idx : WName → ℕ}
    (h : (liftMod m).Placed p idx) : m.Placed p fun n => idx (.inl n) := by
  intro n b hq
  exact h (.inl n) _ (List.mem_map.mpr ⟨(n, b), hq, rfl⟩)

theorem linkNames_map_liftMod (ms : List (Module String)) :
    linkNames (ms.map liftMod) = (linkNames ms).map Sum.inl := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    simp only [List.map_cons, linkNames, linkProcs_cons, List.map_append] at ih ⊢
    rw [ih]
    simp [liftMod]

/-- The sizes of the simulation: `L` limbs of `h` bits for a wide value, keys of `D` limbs,
`top` bits in the last limb of a key, `R` guest registers, and frames of `N` slots. -/
structure Par where
  L : ℕ
  h : ℕ
  D : ℕ
  top : ℕ
  R : ℕ
  N : ℕ

namespace Par

variable (P : Par)

/-- The procedure for each operation. -/
def opName : BinOp → String
  | .add => "opAdd"
  | .sub => "opSub"
  | .mul => "opMul"
  | .div => "opDiv"
  | .mod => "opMod"
  | .lt => "opLt"
  | .eq => "opEq"
  | .and => "opAnd"
  | .or => "opOr"
  | .xor => "opXor"
  | .shiftLeft => "opShl"
  | .shiftRight => "opShr"

/-- The configuration of the compiler, for the indices `idx`. -/
def cfg (idx : WName → ℕ) : Cfg where
  L := P.L
  h := P.h
  D := P.D
  top := P.top
  R := P.R
  N := P.N
  cp := idx (.inl "copy")
  fl := idx (.inl "fill")
  rd := idx (.inl "trieRead")
  wr := idx (.inl "trieWrite")
  test := idx (.inl "opTest")
  ops := fun op => idx (.inl (opName op))
  base := idx (.inr 0)

/-- The layout of the memory. It is reducible, so that `P.lay.L` is `P.L` for `omega` and the
tactics. -/
abbrev lay : Lay := ⟨P.L, P.h, P.D, P.N, P.R⟩

@[simp] theorem cfg_L (idx : WName → ℕ) : (P.cfg idx).L = P.L := rfl
@[simp] theorem cfg_h (idx : WName → ℕ) : (P.cfg idx).h = P.h := rfl
@[simp] theorem cfg_D (idx : WName → ℕ) : (P.cfg idx).D = P.D := rfl
@[simp] theorem cfg_R (idx : WName → ℕ) : (P.cfg idx).R = P.R := rfl
@[simp] theorem cfg_N (idx : WName → ℕ) : (P.cfg idx).N = P.N := rfl

theorem cfg_base (idx : WName → ℕ) : (P.cfg idx).base = idx (.inr 0) := rfl

theorem cfg_lay (idx : WName → ℕ) : (P.cfg idx).lay = P.lay := rfl

/-- The procedures of the entry. -/
def entryProcs : Module String :=
  entryProcsMod P.L P.h P.D P.lay.oR P.lay.oK P.lay.oF P.lay.oH P.lay.oS

/-- The host modules with string names. -/
def hostMods : List (Module String) :=
  [opsMod, P.entryProcs, trieMod P.L P.h, arrayMod, limbsMod, limbsBitsMod, limbsMulMod, limbsDivModMod]

/-- Procedure `0`. -/
def entryMod : Module WName := ⟨[(.inl "entry", fun i =>
  entryBody P.lay.oR P.lay.oF (i (.inl "entryPre")) (i (.inr 0)) (i (.inl "entryPost"))
    (i (.inl "moveDown")))]⟩

/-- The compiled guest procedures. -/
def guestMod (Q : Program) : Module WName :=
  ⟨(List.range Q.procs.length).map fun f =>
    (.inr f, fun i => (P.cfg i).proc (Q.procs[f]?.getD .nop))⟩

/-- All modules, the entry first and the guest last. -/
def mods (Q : Program) : List (Module WName) :=
  (P.entryMod :: P.hostMods.map liftMod) ++ [P.guestMod Q]

/-- **The host program** for the guest program `Q`. -/
def prog (Q : Program) : Program := link (P.mods Q)

/-! ### Distinct names -/

/-- The names of the host modules. -/
def hostNames : List String := ["opAdd", "opSub", "opMul", "opDiv", "opMod", "opLt", "opEq",
  "opAnd", "opOr", "opXor", "opShl", "opShr", "opTest", "getL", "putL", "putK", "wideBuild",
  "wideOut", "moveDown", "entryPre", "entryPost", "trieRead", "trieWrite", "copy", "copyDown", "fill",
  "equal", "reverse", "sum", "argmax", "prefixSums", "copySlice", "limbsAdd", "limbsSub",
  "limbsMulLimb", "limbsCmp", "limbsIsZero", "limbsEq", "limbsOfWord", "limbsTrunc", "limbsAnd",
  "limbsOr", "limbsXor", "limbsShr", "limbsShl", "limbsLtPow", "limbsMul", "limbsShl1",
  "limbsDivMod"]

theorem linkNames_hostMods : linkNames P.hostMods = hostNames := rfl

theorem hostNames_nodup : ("entry" :: hostNames).Nodup := nodup_of_check (by decide)

theorem linkNames_guestMod (Q : Program) :
    (P.guestMod Q).names = (List.range Q.procs.length).map Sum.inr := by
  simp [guestMod, Module.names]

theorem mods_nodup (Q : Program) : (linkNames (P.mods Q)).Nodup := by
  have e : linkNames (P.mods Q) = ("entry" :: hostNames).map Sum.inl ++
      (List.range Q.procs.length).map Sum.inr := by
    simp only [mods, linkNames, linkProcs_append, linkProcs_cons, linkProcs_nil, List.append_nil,
      List.map_append, List.cons_append]
    have h1 := linkNames_map_liftMod P.hostMods
    rw [linkNames_hostMods] at h1
    simp only [linkNames] at h1
    rw [h1]
    simp [entryMod, guestMod]
  rw [e]
  refine List.Nodup.append (hostNames_nodup.map Sum.inl_injective)
    ((List.nodup_range).map Sum.inr_injective) ?_
  intro a ha hb
  simp only [List.mem_map] at ha hb
  obtain ⟨_, -, rfl⟩ := ha
  obtain ⟨_, -, hb⟩ := hb
  cases hb

/-! ### Placement -/

theorem mem_mods_host {Q : Program} {m : Module String} (hm : m ∈ P.hostMods) :
    liftMod m ∈ P.mods Q :=
  List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hm))

theorem placed_host {Q : Program} {m : Module String} (hm : m ∈ P.hostMods) :
    m.Placed (P.prog Q) fun n => linkIndex (P.mods Q) (.inl n) :=
  liftMod_placed (link_placed (P.mods_nodup Q) (P.mem_mods_host hm))

theorem placed_ops (Q : Program) : opsMod.Placed (P.prog Q) fun n => linkIndex (P.mods Q) (.inl n) :=
  P.placed_host (by simp [hostMods])

theorem placed_entry (Q : Program) :
    P.entryProcs.Placed (P.prog Q) fun n => linkIndex (P.mods Q) (.inl n) :=
  P.placed_host (by simp [hostMods])

theorem placed_trie (Q : Program) :
    (trieMod P.L P.h).Placed (P.prog Q) fun n => linkIndex (P.mods Q) (.inl n) :=
  P.placed_host (by simp [hostMods])

theorem placed_array (Q : Program) : arrayMod.Placed (P.prog Q) fun n => linkIndex (P.mods Q) (.inl n) :=
  P.placed_host (by simp [hostMods])

theorem placed_limbs (Q : Program) : limbsMod.Placed (P.prog Q) fun n => linkIndex (P.mods Q) (.inl n) :=
  P.placed_host (by simp [hostMods])

theorem placed_bits (Q : Program) : limbsBitsMod.Placed (P.prog Q) fun n => linkIndex (P.mods Q) (.inl n) :=
  P.placed_host (by simp [hostMods])

theorem placed_mul (Q : Program) : limbsMulMod.Placed (P.prog Q) fun n => linkIndex (P.mods Q) (.inl n) :=
  P.placed_host (by simp [hostMods])

theorem placed_div (Q : Program) : limbsDivModMod.Placed (P.prog Q) fun n => linkIndex (P.mods Q) (.inl n) :=
  P.placed_host (by simp [hostMods])

/-- The entry is procedure `0`. -/
theorem prog_entry (Q : Program) : (P.prog Q).procs[0]? = some (entryBody P.lay.oR P.lay.oF
    (linkIndex (P.mods Q) (.inl "entryPre")) (linkIndex (P.mods Q) (.inr 0))
    (linkIndex (P.mods Q) (.inl "entryPost")) (linkIndex (P.mods Q) (.inl "moveDown"))) := by
  have h := (link_hasAt [] (P.hostMods.map liftMod ++ [P.guestMod Q]) P.entryMod).head
  exact h

/-- Guest procedure `f` is at the index of guest procedure `0` plus `f`. -/
theorem idx_guest (Q : Program) {f : ℕ} (hf : f < Q.procs.length) :
    linkIndex (P.mods Q) (.inr f) = linkIndex (P.mods Q) (.inr 0) + f := by
  have hnd := P.mods_nodup Q
  have e : ∀ i (hi : i < Q.procs.length), linkIndex (P.mods Q) (.inr i) =
      (linkProcs (P.entryMod :: P.hostMods.map liftMod)).length + i := by
    intro i hi
    have := linkIndex_eq (pre := P.entryMod :: P.hostMods.map liftMod) (post := [])
      (m := P.guestMod Q) hnd i (by simp [guestMod]; exact hi)
    rw [show (P.guestMod Q).procs[i]'(by simp [guestMod]; exact hi) = (.inr i, fun j =>
      (P.cfg j).proc (Q.procs[i]?.getD .nop)) by simp [guestMod]] at this
    exact this
  rw [e f hf, e 0 (by wr_omega), Nat.add_zero]

theorem guestOk (Q : Program)
    (hQ : ∀ (f : ℕ) (body : Stmt), Q.procs[f]? = some body → body.regBound ≤ P.R ∧
      P.R + 2 + stmtDepth body ≤ P.N) :
    GuestOk (P.cfg (linkIndex (P.mods Q))) Q (P.prog Q) := by
  intro f body hf
  have hlt : f < Q.procs.length := by
    by_contra hn
    rw [List.getElem?_eq_none (by wr_omega)] at hf
    cases hf
  refine ⟨?_, (hQ f body hf).1, (hQ f body hf).2⟩
  have hpl := link_placed (P.mods_nodup Q) (m := P.guestMod Q)
    (List.mem_append_right _ (List.mem_singleton_self _))
  have h := hpl (.inr f) (fun i => (P.cfg i).proc (Q.procs[f]?.getD .nop))
    (by simp [guestMod]; exact hlt)
  have e := P.idx_guest Q hlt
  rw [e, hf] at h
  simpa only [prog, cfg, Option.getD_some] using h

/-! ### The callees meet their specifications -/

/-- The cost bound for every operation and the test. -/
def A : ℕ := limbsMulCost P.L P.L + limbsDivModCost 30 50 60 17 P.L P.h + 203 * P.L + 200

/-- The procedures of `WordRAM/Std/` that the host calls, with their costs. -/
structure StdOk (w : ℕ) (p : Program) (s : String → ℕ) : Prop where
  copy : Meets w p (s "copy") ((copySpec w).withCost fun x _ => 17 * x.1.length + 10)
  fill : Meets w p (s "fill") ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10)
  add : Meets w p (s "limbsAdd") ((limbsAddSpec w).withCost fun x _ => 50 * x.2.1.length + 30)
  sub : Meets w p (s "limbsSub") ((limbsSubSpec w).withCost fun x _ => 60 * x.2.1.length + 30)
  isz : Meets w p (s "limbsIsZero") ((limbsIsZeroSpec w).withCost fun x _ => 30 * x.2.length + 20)
  eq : Meets w p (s "limbsEq") ((limbsEqSpec w).withCost fun x _ => 30 * x.2.1.length + 20)
  ofWord : Meets w p (s "limbsOfWord")
    ((limbsOfWordSpec w).withCost fun x _ => 30 * x.2.2.length + 20)
  trunc : Meets w p (s "limbsTrunc") ((limbsTruncSpec w).withCost fun x _ => 30 * x.2.2.length + 20)
  and : Meets w p (s "limbsAnd") (limbsAndSpec.withCost fun x _ => 25 * x.2.1.length + 15)
  or : Meets w p (s "limbsOr") (limbsOrSpec.withCost fun x _ => 25 * x.2.1.length + 15)
  xor : Meets w p (s "limbsXor") (limbsXorSpec.withCost fun x _ => 25 * x.2.1.length + 15)
  shl : Meets w p (s "limbsShl") ((limbsShlSpec w).withCost fun x _ => 65 * x.2.1.length + 40)
  shr : Meets w p (s "limbsShr") ((limbsShrSpec w).withCost fun x _ => 65 * x.2.1.length + 40)
  mul : Meets w p (s "limbsMul")
    ((limbsMulSpec w).withCost fun x _ => limbsMulCost x.2.1.length x.2.2.length)
  dm : Meets w p (s "limbsDivMod")
    ((limbsDivModSpec w).withCost fun x _ => limbsDivModCost 30 50 60 17 x.2.1.length x.1)

theorem stdOk {w : ℕ} (hw : 1 < 2 ^ w) (Q : Program) :
    StdOk w (P.prog Q) fun n => linkIndex (P.mods Q) (.inl n) := by
  have ha := P.placed_array Q
  have hl := P.placed_limbs Q
  have hb := P.placed_bits Q
  have hm := P.placed_mul Q
  have hd := P.placed_div Q
  have hcp := copy_meets (w := w) (ha.get (n := "copy") (b := fun _ => copy) (by simp [arrayMod]))
  have hsub := limbsSub_meets (w := w)
    (hl.get (n := "limbsSub") (b := fun _ => limbsSub) (by simp [limbsMod]))
  have hisz := limbsIsZero_meets (w := w)
    (hb.get (n := "limbsIsZero") (b := fun _ => limbsIsZero) (by simp [limbsBitsMod]))
  have hsh1 := limbsShl1_meets (w := w)
    (hd.get (n := "limbsShl1") (b := fun _ => limbsShl1) (by simp [limbsDivModMod]))
  refine ⟨hcp,
    fill_meets (ha.get (n := "fill") (b := fun _ => fill) (by simp [arrayMod])),
    limbsAdd_meets (hl.get (n := "limbsAdd") (b := fun _ => limbsAdd) (by simp [limbsMod])),
    hsub, hisz,
    limbsEq_meets (hb.get (n := "limbsEq") (b := fun _ => limbsEq) (by simp [limbsBitsMod])),
    limbsOfWord_meets
      (hb.get (n := "limbsOfWord") (b := fun _ => limbsOfWord) (by simp [limbsBitsMod])),
    limbsTrunc_meets
      (hb.get (n := "limbsTrunc") (b := fun _ => limbsTrunc) (by simp [limbsBitsMod])),
    limbsAnd_meets hw (hb.get (n := "limbsAnd") (b := fun _ => limbsAnd) (by simp [limbsBitsMod])),
    limbsOr_meets hw (hb.get (n := "limbsOr") (b := fun _ => limbsOr) (by simp [limbsBitsMod])),
    limbsXor_meets hw (hb.get (n := "limbsXor") (b := fun _ => limbsXor) (by simp [limbsBitsMod])),
    limbsShl_meets (hb.get (n := "limbsShl") (b := fun _ => limbsShl) (by simp [limbsBitsMod])),
    limbsShr_meets (hb.get (n := "limbsShr") (b := fun _ => limbsShr) (by simp [limbsBitsMod])),
    limbsMul_meets (hm.get (n := "limbsMul") (b := fun _ => limbsMul) (by simp [limbsMulMod])),
    ?_⟩
  exact limbsDivMod_meets (hd.get (n := "limbsDivMod") (b := fun idx => limbsDivMod
      (idx "limbsIsZero") (idx "limbsShl1") (idx "limbsSub") (idx "copy")) (by simp [limbsDivModMod]))
    (hisz.withCost_mono fun _ _ => by wr_omega)
    (hsh1.withCost_mono fun _ _ => by wr_omega)
    (hsub.withCost_mono fun _ _ => by wr_omega)
    (hcp.withCost_mono fun _ _ => by wr_omega)

/-- The sizes that the procedures of the host need. The bound `L + L < 2 ^ w` that the
multiplication needs is not here: it follows from the space bound of the main theorem. -/
structure SizeOk (w w' : ℕ) : Prop where
  one_le_h : 1 ≤ P.h
  two_h : 2 * P.h ≤ w
  one_le_D : 1 ≤ P.D
  D_le : P.D ≤ P.L
  w'_le : w' ≤ P.h * P.D
  R_N : P.R + 3 ≤ P.N
  hL : P.h * P.L < 2 ^ w

theorem ok {w w' : ℕ} {Q : Program} (hs : P.SizeOk w w') (hLL : P.L + P.L < 2 ^ w) :
    (P.cfg (linkIndex (P.mods Q))).Ok w w' (P.prog Q) P.A := by
  have h1 := hs.one_le_h
  have h2 := hs.two_h
  have hw : 1 < 2 ^ w := Nat.one_lt_two_pow (by wr_omega)
  have hL1 : 1 ≤ P.L := by have := hs.one_le_D; have := hs.D_le; wr_omega
  have hS := P.stdOk hw Q
  have hW := P.placed_ops Q
  have ht := trieMod_meets (w := w) (P.placed_trie Q) hS.copy hS.fill
  have hget := getLimbs_meets (w := w) (h := P.h)
    ((P.placed_entry Q).get (n := "getL") (b := fun _ => getLimbs P.L (2 ^ P.h))
      (by simp [entryProcs, entryProcsMod]))
  refine ⟨h1, show P.h < w by wr_omega, hs.one_le_D, hs.D_le, hs.w'_le, hs.R_N, hS.copy, hS.fill, ht.1, ht.2,
    ?_, ?_⟩
  · intro op
    cases op
    · exact (opAdd_meets (hW.get (n := "opAdd") (b := fun i => opAdd (i "limbsAdd") (i "fill"))
        (by simp [opsMod])) h1 h2 hS.add hS.fill).withCost_mono fun _ _ => by
          simp only [A, cfg_L]; wr_omega
    · exact (opSub_meets (hW.get (n := "opSub") (b := fun i => opSub (i "limbsSub") (i "fill"))
        (by simp [opsMod])) h1 h2 hS.sub hS.fill).withCost_mono fun _ _ => by
          simp only [A, cfg_L]; wr_omega
    · exact (opMul_meets (hW.get (n := "opMul")
        (b := fun i => opMul (i "fill") (i "limbsMul") (i "limbsTrunc"))
        (by simp [opsMod])) h1 h2 hLL hS.fill hS.mul hS.trunc).withCost_mono fun _ _ => by
          simp only [A]; wr_omega
    · exact (opDiv_meets (hW.get (n := "opDiv") (b := fun i => opDiv (i "fill") (i "limbsDivMod"))
        (by simp [opsMod])) h1 h2 hs.hL hS.fill hS.dm).withCost_mono fun _ _ => by
          simp only [A]; wr_omega
    · exact (opMod_meets (hW.get (n := "opMod") (b := fun i => opMod (i "fill") (i "limbsDivMod"))
        (by simp [opsMod])) h1 h2 hs.hL hS.fill hS.dm).withCost_mono fun _ _ => by
          simp only [A]; wr_omega
    · exact (opLt_meets (hW.get (n := "opLt")
        (b := fun i => opLt (i "limbsSub") (i "limbsOfWord") (i "fill"))
        (by simp [opsMod])) h1 h2 hS.sub hS.ofWord hS.fill).withCost_mono fun _ _ => by
          simp only [A, cfg_L]; wr_omega
    · exact (opEq_meets (hW.get (n := "opEq")
        (b := fun i => opEq (i "limbsEq") (i "limbsOfWord") (i "fill"))
        (by simp [opsMod])) h1 h2 hS.eq hS.ofWord hS.fill).withCost_mono fun _ _ => by
          simp only [A, cfg_L]; wr_omega
    · exact (opAnd_meets (hW.get (n := "opAnd") (b := fun i => opAnd (i "limbsAnd") (i "fill"))
        (by simp [opsMod])) hw hS.and hS.fill).withCost_mono fun _ _ => by
          simp only [A, cfg_L]; wr_omega
    · exact (opOr_meets (hW.get (n := "opOr") (b := fun i => opOr (i "limbsOr") (i "fill"))
        (by simp [opsMod])) hw hS.or hS.fill).withCost_mono fun _ _ => by
          simp only [A, cfg_L]; wr_omega
    · exact (opXor_meets (hW.get (n := "opXor") (b := fun i => opXor (i "limbsXor") (i "fill"))
        (by simp [opsMod])) hw hS.xor hS.fill).withCost_mono fun _ _ => by
          simp only [A, cfg_L]; wr_omega
    · exact (opShl_meets (hW.get (n := "opShl") (b := fun i => opShl (i "limbsOfWord")
        (i "limbsSub") (i "getL") (i "limbsShl") (i "fill"))
        (by simp [opsMod])) h1 h2 hs.hL hL1 hS.ofWord hS.sub hget hS.shl hS.fill).withCost_mono
        fun _ _ => by simp only [A]; wr_omega
    · exact (opShr_meets (hW.get (n := "opShr") (b := fun i => opShr (i "limbsOfWord")
        (i "limbsSub") (i "getL") (i "limbsShr") (i "fill"))
        (by simp [opsMod])) h1 h2 hs.hL hL1 hS.ofWord hS.sub hget hS.shr hS.fill).withCost_mono
        fun _ _ => by simp only [A]; wr_omega
  · exact (opTest_meets (hW.get (n := "opTest") (b := fun i => opTest (i "limbsIsZero"))
      (by simp [opsMod])) hw hS.isz).withCost_mono fun _ _ => by simp only [A, cfg_L]; wr_omega

/-! ### The host procedures keep the position -/

/-- The indices of the host procedures other than the entry. -/
def hostSet (s : String → ℕ) : Set ℕ := {f | ∃ n ∈ hostNames, f = s n}

theorem mem_hostSet {s : String → ℕ} {n : String} (h : n ∈ hostNames) : s n ∈ hostSet s :=
  ⟨n, h, rfl⟩

theorem hostMods_noRand : ∀ m ∈ P.hostMods, m.NoRand := by
  simp only [hostMods, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_no_rand

theorem hostMods_callsIn (s : String → ℕ) :
    ∀ m ∈ P.hostMods, ∀ q ∈ m.procs, (q.2 s).CallsIn (hostSet s) := by
  simp only [hostMods, opsMod, entryProcs, entryProcsMod, trieMod, arrayMod, limbsMod, limbsBitsMod, limbsMulMod,
    limbsDivModMod, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  and_intros
  all_goals first
    | exact noCall_callsIn rfl
    | (simp only [Stmt.CallsIn]
       all_goals first | trivial | exact mem_hostSet (by simp [hostNames]))

/-- Every host procedure other than the entry keeps the position. -/
theorem keepsPos (w : ℕ) (Q : Program) {n : String} (hn : n ∈ hostNames) :
    KeepsPos w (P.prog Q) (linkIndex (P.mods Q) (.inl n)) := by
  have hS : ∀ f ∈ hostSet (fun n => linkIndex (P.mods Q) (.inl n)), ∃ body,
      (P.prog Q).procs[f]? = some body ∧ body.NoRand ∧
        body.CallsIn (hostSet (fun n => linkIndex (P.mods Q) (.inl n)) ∪ ∅) := by
    rintro f ⟨n, hn, rfl⟩
    rw [← linkNames_hostMods] at hn
    simp only [linkNames, List.mem_map] at hn
    obtain ⟨q, hq, rfl⟩ := hn
    obtain ⟨m, hm, hqm⟩ := List.mem_flatMap.mp hq
    refine ⟨q.2 fun n => linkIndex (P.mods Q) (.inl n), P.placed_host hm q.1 q.2 hqm,
      P.hostMods_noRand m hm q hqm _, ?_⟩
    rw [Set.union_empty]
    exact P.hostMods_callsIn _ m hm q hqm
  exact keepsPos_of_closed hS (fun f hf => absurd hf (Set.notMem_empty f)) _ (mem_hostSet hn)

theorem okPos (w : ℕ) (Q : Program) : (P.cfg (linkIndex (P.mods Q))).OkPos w (P.prog Q) where
  cp := P.keepsPos w Q (n := "copy") (by simp [hostNames])
  fl := P.keepsPos w Q (n := "fill") (by simp [hostNames])
  rd := P.keepsPos w Q (n := "trieRead") (by simp [hostNames])
  wr := P.keepsPos w Q (n := "trieWrite") (by simp [hostNames])
  test := P.keepsPos w Q (n := "opTest") (by simp [hostNames])
  ops := fun op => P.keepsPos w Q (n := opName op) (by cases op <;> simp [opName, hostNames])

end Par

end WordRAM.Wide
