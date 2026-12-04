module

public import WordRAM.Sep.Tactic
public import WordRAM.Sep.OracleProbSpec
public import WordRAM.Std.ListFacts
public import WordRAM.Syntax

/-!
# Worked examples of the oracle separation logic and tactics

Demonstrates end-to-end verification of WordRAM programs calling an abstract dictionary oracle,
using the symbolic executor tactics (`sep_enter`, `sep_for`, `sep_while`, `sep_run`), the oracle
call rule (`OMeets.of_oracle_pure`), the transfer theorem (`Meets.toOracle`), and the adequacy
bridges (`runsToO_of_omeets_entryFull`, `runsToO_of_omeetsP_entryFull`).

1. `dictOracle`: an oracle with state `DictState := ℕ → ℕ` providing two procedures:
   `fPut(k, v)` updates the map at `k` to `v` and returns `0`; `fGet(k)` returns `ds k`.
   Both specs (`dictPutSpec`, `dictGetSpec`) are proved in a few lines via `OMeets.of_oracle_pure`.
2. `zeroArr`: a standard non-oracle procedure proved with `Meets` and transferred to
   `OMeets (dictOracle ...)` via `Meets.toOracle`.
3. `fillAndQuery`: calls the transferred helper `zeroArr`, inserts key-value pairs from two arrays
   into the oracle dictionary in a `for` loop, and reads them back into an output array in a second
   `for` loop. Proved with `sep_enter`, `sep_for`, and `sep_run`.
4. `chaseDict`: a `while` loop repeatedly querying the oracle dictionary (`k := fGet(k)`), proved
   with `sep_enter`, `sep_while`, and `sep_run`.
5. `dictCopyMain`: a whole program calling the oracle dictionary from procedure `0`, proved down
   to `RunsToO` via `runsToO_of_omeets_entryFull` and `runsToO_of_omeetsP_entryFull`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace WordRAM.OracleExamples

/-! ### 1. An oracle dictionary -/

/-- Abstract dictionary state: a total map from keys to values. -/
abbrev DictState := ℕ → ℕ

/-- An oracle answering `fPut(k, v)` by updating the dictionary and `fGet(k)` by looking up `k`. -/
def dictOracle (w fPut fGet : ℕ) : Oracle DictState where
  isPriv := fun _ => false
  call f :=
    if f = fPut then
      some fun ds args =>
        match args with
        | [k, v] => some (0, Function.update ds k v)
        | _ => none
    else if f = fGet then
      some fun ds args =>
        match args with
        | [k] => if ds k < 2 ^ w then some (ds k, ds) else none
        | _ => none
    else
      none

/-- Specification of `fPut(k, v)`: updates `ds` at `k` to `v` and returns `0`. -/
def dictPutSpec : OSpec DictState (ℕ × ℕ) :=
  OSpec.ofOraclePure
    (fun (k, v) args _ => args = [k, v])
    (fun (k, v) _ ds r ds' => r = 0 ∧ ds' = Function.update ds k v)

/-- Specification of `fGet(k)`: requires `ds k < 2 ^ w`, leaves `ds` unchanged, returns `ds k`. -/
def dictGetSpec (w : ℕ) : OSpec DictState ℕ :=
  OSpec.ofOraclePure
    (fun k args ds => args = [k] ∧ ds k < 2 ^ w)
    (fun k _ ds r ds' => r = ds k ∧ ds' = ds)

theorem dictPut_omeets {w fPut fGet : ℕ} {p : Program} :
    OMeets (dictOracle w fPut fGet) w p fPut dictPutSpec := by
  have hO : (dictOracle w fPut fGet).call fPut =
      some (fun ds args => match args with | [k, v] => some (0, Function.update ds k v) | _ => none) := by
    simp [dictOracle]; rfl
  refine OMeets.of_oracle_pure hO fun ⟨k, v⟩ args ds _ hargs => ?_
  subst hargs
  exact ⟨0, Function.update ds k v, rfl, Nat.two_pow_pos w, rfl, rfl⟩

theorem dictGet_omeets {w fPut fGet : ℕ} {p : Program} (hne : fGet ≠ fPut) :
    OMeets (dictOracle w fPut fGet) w p fGet (dictGetSpec w) := by
  have hO : (dictOracle w fPut fGet).call fGet =
      some (fun ds args => match args with | [k] => if ds k < 2 ^ w then some (ds k, ds) else none | _ => none) := by
    simp [dictOracle, hne]; rfl
  refine OMeets.of_oracle_pure hO fun k args ds _ hpre => ?_
  obtain ⟨rfl, hlt⟩ := hpre
  exact ⟨ds k, ds, by simp [hlt], hlt, rfl, rfl⟩

/-! ### 2. A standard non-oracle helper, transferred via `Meets.toOracle` -/

wram_def zeroArr (a, n) {
  for i in 0 .. n {
    mem[a + i] := 0
  }
  return 0
}

/-- Specification of `zeroArr`: overwrites `xs` at `a` with zeros. -/
def zeroArrSpec : Spec (List ℕ) where
  pre xs args := ⨆ a, ⌜args = [a, xs.length]⌝ * Assn.list a xs * $ (14 * xs.length + 10)
  post xs args v := ⨆ a, ⌜args = [a, xs.length] ∧ v = 0⌝ *
    Assn.list a (List.replicate xs.length 0)

private theorem set_replicate_append_drop {xs : List ℕ} {i : ℕ} (v : ℕ) (h : i < xs.length) :
    (List.replicate i v ++ xs.drop i).set i v = List.replicate (i + 1) v ++ xs.drop (i + 1) := by
  rw [List.set_append_right _ _ (by simp), List.length_replicate, Nat.sub_self,
    List.drop_eq_getElem_cons h, List.set_cons_zero, List.replicate_succ', List.append_assoc]
  rfl

/-- `zeroArr` proved with standard `Meets` and tactics (no oracle needed). -/
theorem zeroArr_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some zeroArr) : Meets w p f zeroArrSpec := by
  sep_enter xs
  sep_for fun i => ⟨[a, xs.length, i], i ≤ xs.length, 5 * (xs.length - i) + 2,
    [Assn.list a (List.replicate i 0 ++ xs.drop i)]⟩
  · sep_run
    exact set_replicate_append_drop 0 hhi
  · sep_run

/-- `zeroArr` makes no procedure calls at all, so `p.NoOracle O f` holds whenever `O.call f = none`. -/
theorem zeroArr_noOracle {σ : Type} {O : Oracle σ} {p : Program} {f : ℕ}
    (hO : O.call f = none) (hp : p.procs[f]? = some zeroArr) : p.NoOracle O f := by
  intro g hreach
  have hg : g = f := by
    induction hreach with
    | refl => rfl
    | step _ hp' hdir ih =>
      subst ih
      rw [hp] at hp'; cases hp'
      simp [zeroArr, forRange, forUp, Stmt.DirectCalls] at hdir
  exact hg ▸ hO

/-- Transfer `zeroArr_meets` into `OMeets` under `dictOracle` using `Meets.toOracle`. -/
theorem zeroArr_omeets {w fZero fPut fGet : ℕ} {p : Program} (hw : 1 < 2 ^ w)
    (h1 : fZero ≠ fPut) (h2 : fZero ≠ fGet) (hp : p.procs[fZero]? = some zeroArr) :
    OMeets (dictOracle w fPut fGet) w p fZero (zeroArrSpec.toOSpec DictState) :=
  (zeroArr_meets hw hp).toOracle rfl
    (zeroArr_noOracle (by simp [dictOracle, h1, h2]) hp)

/-! ### 3. Inserting and querying an oracle dictionary in `for` loops -/

/-- Insert the first `i` pairs `(keys[j], vals[j])` into `ds`. -/
def insertPrefix (ds : DictState) (keys vals : List ℕ) : ℕ → DictState
  | 0 => ds
  | i + 1 => Function.update (insertPrefix ds keys vals i) keys[i]! vals[i]!

private theorem insertPrefix_succ_eq {ds : DictState} {keys vals : List ℕ} {i : ℕ}
    (hk : i < keys.length) (hv : i < vals.length) :
    Function.update (insertPrefix ds keys vals i) keys[i] vals[i] =
      insertPrefix ds keys vals (i + 1) := by
  simp [insertPrefix, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hk,
    List.getElem?_eq_getElem hv]

private theorem insertPrefix_get {ds : DictState} {keys vals : List ℕ}
    (hnd : keys.Nodup) (hlen : vals.length = keys.length) :
    ∀ m ≤ keys.length, ∀ i < m,
      insertPrefix ds keys vals m keys[i]! = vals[i]! := by
  intro m hm
  induction m with
  | zero => intro i hi; omega
  | succ m ih =>
    intro i hi
    have hm_lt : m < keys.length := by omega
    have hmv : m < vals.length := by omega
    simp only [insertPrefix]
    by_cases him : i = m
    · subst him
      simp
    · have him' : i < m := by omega
      have hki : i < keys.length := by omega
      have hne : keys[i]! ≠ keys[m]! := by
        simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hki,
          List.getElem?_eq_getElem hm_lt, Option.getD_some]
        exact fun heq => him (hnd.getElem_inj_iff.mp heq)
      rw [Function.update_of_ne hne]
      exact ih (by omega) i him'

wram_def fillAndQuery (fZero fPut fGet : ℕ) (keys, vals, out, n) {
  tmp := fZero(out, n)
  for i in 0 .. n {
    tmp := fPut(mem[keys + i], mem[vals + i])
  }
  for j in 0 .. n {
    tmp := fGet(mem[keys + j])
    mem[out + j] := tmp
  }
  return 0
}

/-- Specification of `fillAndQuery`: clears `out`, inserts all `(keys[i], vals[i])` into the
dictionary oracle, and copies each `vals[i]` back from the oracle into `out`. -/
def fillAndQuerySpec : OSpec DictState (List ℕ × List ℕ × List ℕ) where
  pre := fun (ks, vs, os) args _ => ⨆ (pk : ℕ) (pv : ℕ) (po : ℕ),
    ⌜args = [pk, pv, po, ks.length] ∧ vs.length = ks.length ∧ os.length = ks.length ∧ ks.Nodup⌝ *
      Assn.list pk ks * Assn.list pv vs * Assn.list po os * $ (54 * ks.length + 34)
  post := fun (ks, vs, _) args ds r ds' => ⨆ (pk : ℕ) (pv : ℕ) (po : ℕ),
    ⌜args = [pk, pv, po, ks.length] ∧ r = 0 ∧ ds' = insertPrefix ds ks vs ks.length⌝ *
      Assn.list pk ks * Assn.list pv vs * Assn.list po vs

/-- Proof of `fillAndQuery` using `sep_enter`, `sep_for`, and `sep_run` with:
- a transferred non-oracle helper `fZero` (`Meets.toOracle`),
- an oracle dictionary update `fPut` inside the first loop, and
- an oracle dictionary lookup `fGet` inside the second loop. -/
theorem fillAndQuery_omeets {w fMain fZero fPut fGet : ℕ} {p : Program}
    (hw : 1 < 2 ^ w)
    (hmain_ne_put : fMain ≠ fPut) (hmain_ne_get : fMain ≠ fGet)
    (hzero_ne_put : fZero ≠ fPut) (hzero_ne_get : fZero ≠ fGet)
    (hget_ne_put : fGet ≠ fPut)
    (hp_main : p.procs[fMain]? = some (fillAndQuery fZero fPut fGet))
    (hp_zero : p.procs[fZero]? = some zeroArr) :
    OMeets (dictOracle w fPut fGet) w p fMain fillAndQuerySpec := by
  have hZero := zeroArr_omeets (w := w) (p := p) hw hzero_ne_put hzero_ne_get hp_zero
  have hPut := dictPut_omeets (w := w) (fPut := fPut) (fGet := fGet) (p := p)
  have hGet := dictGet_omeets (w := w) (fPut := fPut) (fGet := fGet) (p := p) hget_ne_put
  have hOmain : (dictOracle w fPut fGet).call fMain = none := by
    simp [dictOracle, hmain_ne_put, hmain_ne_get]
  sep_enter ⟨ks, vs, os⟩ with hvs hos hnd
  sep_words
  sep_step
  -- First loop: insert each `(ks[i], vs[i])` into the oracle dictionary.
  sep_for fun i =>
    ⟨[pk, pv, po, ks.length, 0, i, 0],
      insertPrefix ds ks vs i,
      i ≤ ks.length,
      10 * (ks.length - i) + 21 * ks.length + 12,
      [Assn.list pk ks, Assn.list pv vs, Assn.list po (List.replicate ks.length 0)]⟩
  · -- Body of insert loop: `tmp := fPut(mem[keys + i], mem[vals + i])`
    sep_run
    rw [h_1]; exact insertPrefix_succ_eq hhi (by omega)
  · -- Second loop: look up each `ks[j]` from the oracle dictionary and write into `out[j]`.
    sep_for (fun j (t : ℕ) =>
      ⟨[pk, pv, po, ks.length, t, ks.length, j],
        insertPrefix ds ks vs ks.length,
        j ≤ ks.length,
        12 * (ks.length - j) + 2,
        [Assn.list pk ks, Assn.list pv vs,
          Assn.list po (vs.take j ++ (List.replicate ks.length 0).drop j)]⟩) with t
    · -- Body of query loop: `tmp := fGet(mem[keys + j]); mem[out + j] := tmp`
      have hlookup : insertPrefix ds ks vs ks.length ks[j] = vs[j]'(by omega) := by
        have := insertPrefix_get (ds := ds) hnd hvs ks.length le_rfl j hhi
        simpa [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hhi,
          List.getElem?_eq_getElem (by omega : j < vs.length)] using this
      have hv_word : insertPrefix ds ks vs ks.length ks[j] < 2 ^ w := by
        rw [hlookup]
        exact hwords_2_1 vs[j] (List.getElem_mem _)
      sep_run
      rw [htmp, hlookup]
      exact set_take_append_drop (by omega) (by simp [hvs]) rfl
    · -- After both loops: `return 0`
      sep_run
      simp [hvs]

/-! ### 4. Calling an oracle dictionary in a `while` loop -/

wram_def chaseDict (fGet : ℕ) (k, steps) {
  while 0 < steps {
    k := fGet(k)
    steps := steps - 1
  }
  return k
}

/-- Specification of `chaseDict(k, steps)`: applies the oracle map `steps` times starting from `k`,
assuming every visited value fits in a word. -/
def chaseDictSpec (w : ℕ) : OSpec DictState (ℕ × ℕ) where
  pre := fun (k₀, steps) args ds =>
    ⌜args = [k₀, steps] ∧ (∀ j ≤ steps, ds^[j] k₀ < 2 ^ w)⌝ * $ (15 * steps + 8)
  post := fun (k₀, steps) args ds r ds' =>
    ⌜args = [k₀, steps] ∧ r = ds^[steps] k₀ ∧ ds' = ds⌝

/-- Proof of `chaseDict` using `sep_enter`, `sep_while`, and `sep_run`. -/
theorem chaseDict_omeets {w fChase fPut fGet : ℕ} {p : Program}
    (hw : 1 < 2 ^ w)
    (hchase_ne_put : fChase ≠ fPut) (hchase_ne_get : fChase ≠ fGet)
    (hget_ne_put : fGet ≠ fPut)
    (hp : p.procs[fChase]? = some (chaseDict fGet)) :
    OMeets (dictOracle w fPut fGet) w p fChase (chaseDictSpec w) := by
  have hGet := dictGet_omeets (w := w) (fPut := fPut) (fGet := fGet) (p := p) hget_ne_put
  have hO : (dictOracle w fPut fGet).call fChase = none := by
    simp [dictOracle, hchase_ne_put, hchase_ne_get]
  sep_enter ⟨k₀, steps⟩ with hbound
  sep_while
    (fun (i : ℕ) =>
      ⟨[ds^[i] k₀, steps - i], ds, i ≤ steps, 15 * (steps - i) + 6, []⟩)
    (fun i => steps - i) from 0 with i
  · -- Loop body: `k := fGet(k); steps := steps - 1`
    have hnext_lt : ds (ds^[i] k₀) < 2 ^ w := by
      simpa only [← Function.iterate_succ_apply' ds i k₀] using hbound (i + 1) (by omega)
    sep_run
    sep_exists (i + 1)
    rw [Function.iterate_succ_apply']
    exact hk
  · -- After the loop: `return k`
    sep_run
    have hi : i = steps := by omega
    subst hi
    rfl

/-! ### 5. End-to-end entry example down to `RunsToO` -/

/-- Entry procedure `0`: reverses the input array using the oracle dictionary `fPut = 1, fGet = 2`
by inserting `(i, mem[i])` in a first loop and reading `n - 1 - j` in a second loop. -/
wram_def reverseByDict (fPut fGet : ℕ) (n) {
  for i in 0 .. n {
    t := fPut(i, mem[i])
  }
  for j in 0 .. n {
    v := fGet(n - 1 - j)
    mem[j] := v
  }
  return n
}

/-- Store `k ↦ xs[k]` for `0 ≤ k < m` into `ds`. -/
def storeIdxPrefix (ds : DictState) (xs : List ℕ) : ℕ → DictState
  | 0 => ds
  | m + 1 => Function.update (storeIdxPrefix ds xs m) m xs[m]!

private theorem storeIdxPrefix_succ {ds : DictState} {xs : List ℕ} {i : ℕ} (hi : i < xs.length) :
    Function.update (storeIdxPrefix ds xs i) i xs[i] = storeIdxPrefix ds xs (i + 1) := by
  simp [storeIdxPrefix, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi]

private theorem storeIdxPrefix_get {ds : DictState} {xs : List ℕ} :
    ∀ m ≤ xs.length, ∀ k < m, storeIdxPrefix ds xs m k = xs[k]! := by
  intro m hm
  induction m with
  | zero => intro k hk; omega
  | succ m ih =>
    intro k hk
    simp only [storeIdxPrefix]
    by_cases hkm : k = m
    · subst hkm; simp
    · rw [Function.update_of_ne hkm]; exact ih (by omega) k (by omega)

/-- Program whose entry procedure `0` calls oracle indices `fPut = 1` and `fGet = 2`. -/
def reverseByDictProgram : Program := ⟨[reverseByDict 1 2]⟩

/-- Oracle with `fPut = 1`, `fGet = 2`, and no private addresses. -/
def revOracle (w : ℕ) : Oracle DictState := dictOracle w 1 2

theorem reverseByDict_omeets {w : ℕ} (hw : 1 < 2 ^ w) :
    OMeets (revOracle w) w reverseByDictProgram 0
      (entryOSpecFull w (fun xs => 44 * xs.length + 24)
        (fun xs ds out ds' => out = xs.reverse ∧ ds' = storeIdxPrefix ds xs xs.length)) := by
  have hPut : OMeets (revOracle w) w reverseByDictProgram 1 dictPutSpec := dictPut_omeets
  have hGet : OMeets (revOracle w) w reverseByDictProgram 2 (dictGetSpec w) :=
    dictGet_omeets (by decide)
  have hO0 : (revOracle w).call 0 = none := by simp [revOracle, dictOracle]
  have hp0 : reverseByDictProgram.procs[0]? = some (reverseByDict 1 2) := rfl
  sep_enter xs
  sep_words
  sep_for fun i =>
    ⟨[xs.length, i, 0, 0, 0], storeIdxPrefix ds xs i, i ≤ xs.length,
      8 * (xs.length - i) + 23 * xs.length + 12,
      [Assn.list 0 xs]⟩
  · sep_run
    rw [h_1]; exact storeIdxPrefix_succ hhi
  · sep_for (fun j (v : ℕ) =>
      ⟨[xs.length, xs.length, 0, j, v], storeIdxPrefix ds xs xs.length, j ≤ xs.length,
        14 * (xs.length - j) + 2,
        [Assn.list 0 (xs.reverse.take j ++ xs.drop j)]⟩) with v
    · have hidx : xs.length - 1 - j < xs.length := by omega
      have hlookup : storeIdxPrefix ds xs xs.length (xs.length - 1 - j) = xs[xs.length - 1 - j] := by
        have := storeIdxPrefix_get (ds := ds) (xs := xs) xs.length le_rfl (xs.length - 1 - j) hidx
        simpa [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hidx] using this
      have hlt : storeIdxPrefix ds xs xs.length (xs.length - 1 - j) < 2 ^ w := by
        rw [hlookup]; exact hwords_1 _ (List.getElem_mem _)
      sep_run
      rw [hv_1, hlookup]
      have hrev : xs.reverse[j]'(by simp; omega) = xs[xs.length - 1 - j] := by
        rw [List.getElem_reverse]
      exact set_take_append_drop (by simpa using hhi) (by simp) hrev
    · sep_run

/-- Whole-program adequacy theorem for `reverseByDictProgram`, down to `RunsToO`. -/
theorem reverseByDict_runsToO {w : ℕ} (hw : 1 < 2 ^ w) (ds₀ : DictState) {input : List ℕ}
    (hlen : input.length < 2 ^ w) (hwords : ∀ x ∈ input, x < 2 ^ w) (ω : ℕ → Bool) :
    ∃ out ds' cost,
      RunsToO (revOracle w) w reverseByDictProgram ds₀ input ω out ds' cost ∧
      out = input.reverse ∧ ds' = storeIdxPrefix ds₀ input input.length ∧
      cost ≤ 44 * input.length + 26 := by
  obtain ⟨out, ds', cost, hrun, ⟨hout, hds'⟩, hcost⟩ :=
    runsToO_of_omeets_entryFull (O := revOracle w) rfl (by simp [revOracle, dictOracle])
      (reverseByDict_omeets hw) hlen hwords ds₀ ω
  exact ⟨out, ds', cost, hrun, hout, hds', hcost⟩

/-- Probabilistic entry version of `reverseByDict_runsToO`, via `OMeetsP.of_omeets` and
`runsToO_of_omeetsP_entryFull`. -/
theorem reverseByDict_runsToO_prob {w : ℕ} (hw : 1 < 2 ^ w) (ds₀ : DictState) {input : List ℕ}
    (hlen : input.length < 2 ^ w) (hwords : ∀ x ∈ input, x < 2 ^ w) :
    coins {ω | ¬ ∃ out ds' cost,
      RunsToO (revOracle w) w reverseByDictProgram ds₀ input ω out ds' cost ∧
      (out = input.reverse ∧ ds' = storeIdxPrefix ds₀ input input.length) ∧
      cost ≤ 44 * input.length + 26} ≤ 0 :=
  runsToO_of_omeetsP_entryFull (O := revOracle w) rfl (by simp [revOracle, dictOracle])
    (OMeetsP.of_omeets (reverseByDict_omeets hw)) hlen hwords ds₀

end WordRAM.OracleExamples
