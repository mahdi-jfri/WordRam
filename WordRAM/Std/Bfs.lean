module

public import WordRAM.Std.Adjacency

/-!
# Breadth-first search

The procedure `bfs` takes a graph in adjacency arrays (`WordRAM/Std/Adjacency.lean`) and a
source `s`, and writes for each vertex its distance from `s`, or the mark `n` when `s` does not
reach it. It takes `O(n + m)` steps.

The search keeps the list `Qs` of the vertices found so far, in the order they were found, and
the list `D` of the cells of the distances. The first `hd` vertices of `Qs` are done: all their
neighbours are found. To finish the next vertex `u`, the procedure `bfsScan` looks at each
neighbour `v` of `u`: if the cell of `v` holds the mark, it gets `D[u] + 1` and `v` goes at the
end of `Qs`. The proof keeps these facts (`BfsInv`): the values of `D` grow along `Qs`, and
they differ by at most one; each found vertex `v` has a walk of `D[v]` edges from `s`; and each
neighbour `y` of a done vertex `x` is found, with `D[y] ≤ D[x] + 1`. When all of `Qs` is done,
the last fact shows that a walk of `k` edges to `v` gives `D[v] ≤ k` (`BfsInv.le_of_path`).
-/

@[expose] public section

open WordRAM.Sep

namespace WordRAM.Std

/-! ### Walks and distances -/

/-- `Path G s v k`: there is a walk of `k` edges from `s` to `v`. -/
inductive Path (G : ℕ → List ℕ) (s : ℕ) : ℕ → ℕ → Prop
  | refl : Path G s s 0
  | step {u v k : ℕ} : Path G s u k → v ∈ G u → Path G s v (k + 1)

/-- `k` is the distance from `s` to `v`: the length of a shortest walk. -/
def IsDist (G : ℕ → List ℕ) (s v k : ℕ) : Prop := Path G s v k ∧ ∀ j < k, ¬ Path G s v j

/-- The answer of the search on `n` vertices: `D` has a cell for each vertex, which holds the
distance from `s`, or `n` when there is no walk from `s`. -/
def BfsDist (n : ℕ) (G : ℕ → List ℕ) (s : ℕ) (D : List ℕ) : Prop :=
  D.length = n ∧ ∀ v < n, (D.getD v 0 = n ∧ ∀ k, ¬ Path G s v k) ∨
    (D.getD v 0 < n ∧ IsDist G s v (D.getD v 0))

/-! ### One step of the scan -/

/-- Look at the neighbour `v`: if its cell holds the mark `n`, it gets `du` and goes at the end
of the list of found vertices. -/
def relax (n du : ℕ) (st : List ℕ × List ℕ) (v : ℕ) : List ℕ × List ℕ :=
  if st.1.getD v 0 = n then (st.1.set v du, st.2 ++ [v]) else st

/-- Look at the neighbours `vs` in order. -/
def scan (n du : ℕ) (st : List ℕ × List ℕ) (vs : List ℕ) : List ℕ × List ℕ :=
  vs.foldl (relax n du) st

/-- The facts on the cells and the found vertices that each step keeps: `D` has `n` cells; the
found vertices are distinct vertices; a vertex is found exactly when its cell does not hold the
mark; and the value of a found vertex is less than the number of found vertices. -/
structure Good (n : ℕ) (D Qs : List ℕ) : Prop where
  length : D.length = n
  nodup : Qs.Nodup
  lt : ∀ x ∈ Qs, x < n
  mem_iff : ∀ v < n, v ∈ Qs ↔ D.getD v 0 ≠ n
  val_lt : ∀ x ∈ Qs, D.getD x 0 < Qs.length

/-- Distinct vertices are at most `n`. -/
theorem length_le_of_nodup {n : ℕ} {l : List ℕ} (hl : l.Nodup) (h : ∀ x ∈ l, x < n) :
    l.length ≤ n := by
  rw [← List.toFinset_card_of_nodup hl]
  calc l.toFinset.card ≤ (Finset.range n).card :=
        Finset.card_le_card fun x hx => Finset.mem_range.2 (h x (List.mem_toFinset.1 hx))
    _ = n := Finset.card_range n

theorem Good.length_le {n : ℕ} {D Qs : List ℕ} (hg : Good n D Qs) : Qs.length ≤ n :=
  length_le_of_nodup hg.nodup hg.lt

/-- A vertex that is not found leaves room for one more. -/
theorem Good.length_lt {n : ℕ} {D Qs : List ℕ} (hg : Good n D Qs) {v : ℕ} (hv : v < n)
    (hD : D.getD v 0 = n) : Qs.length < n := by
  have hnot : v ∉ Qs := fun h => (hg.mem_iff v hv).1 h hD
  have := length_le_of_nodup (List.nodup_cons.2 ⟨hnot, hg.nodup⟩)
    (fun x hx => by rcases List.mem_cons.1 hx with rfl | hx; exacts [hv, hg.lt x hx])
  simpa using this

theorem getD_set_ne {D : List ℕ} {v x du : ℕ} (h : x ≠ v) : (D.set v du).getD x 0 = D.getD x 0 := by
  simp [List.getD_eq_getElem?_getD, Ne.symm h]

theorem getD_set_self {D : List ℕ} {v du : ℕ} (h : v < D.length) : (D.set v du).getD v 0 = du := by
  simp [List.getD_eq_getElem?_getD, h]

/-- One step keeps `Good`, when `du` is at most the number of found vertices. -/
theorem Good.relax {n du : ℕ} {D Qs : List ℕ} (hg : Good n D Qs) (hdu : du ≤ Qs.length) {v : ℕ}
    (hv : v < n) : Good n (relax n du (D, Qs) v).1 (relax n du (D, Qs) v).2 := by
  unfold WordRAM.Std.relax
  split_ifs with hD
  · have hlt := hg.length_lt hv hD
    have hnot : v ∉ Qs := fun h => (hg.mem_iff v hv).1 h hD
    have hvD : v < D.length := hg.length ▸ hv
    refine ⟨by simp [hg.length], List.nodup_append.2 ⟨hg.nodup, List.nodup_singleton v, ?_⟩,
      ?_, ?_, ?_⟩
    · intro a ha b hb; simp only [List.mem_singleton] at hb; subst hb; exact fun h => hnot (h ▸ ha)
    · intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact hg.lt x hx
      · simp only [List.mem_singleton] at hx; wr_omega
    · intro x hx
      by_cases hxv : x = v
      · subst hxv
        rw [getD_set_self hvD]
        simp only [List.mem_append, List.mem_singleton, or_true, true_iff]; wr_omega
      · rw [getD_set_ne hxv, List.mem_append, List.mem_singleton, hg.mem_iff x hx]; simp [hxv]
    · intro x hx
      simp only [List.length_append, List.length_singleton]
      by_cases hxv : x = v
      · subst hxv; rw [getD_set_self hvD]; wr_omega
      · rw [getD_set_ne hxv]
        rcases List.mem_append.1 hx with hx | hx
        · have := hg.val_lt x hx; wr_omega
        · simp at hx; contradiction
  · exact hg

/-- What a scan does: it adds the new vertices `new` at the end, all of them neighbours, with the
value `du`; it keeps the other cells; and every neighbour is found after it. -/
theorem scan_spec {n du : ℕ} {G : List ℕ} (hG : ∀ v ∈ G, v < n) :
    ∀ {D Qs : List ℕ}, Good n D Qs → du ≤ Qs.length →
      Good n (scan n du (D, Qs) G).1 (scan n du (D, Qs) G).2 ∧
      (∃ new, (scan n du (D, Qs) G).2 = Qs ++ new ∧ (∀ x ∈ new, x ∈ G ∧ x ∉ Qs) ∧
        (∀ x ∈ new, (scan n du (D, Qs) G).1.getD x 0 = du) ∧
        ∀ x, x ∉ new → (scan n du (D, Qs) G).1.getD x 0 = D.getD x 0) ∧
      ∀ y ∈ G, y ∈ (scan n du (D, Qs) G).2 := by
  induction G with
  | nil =>
    intro D Qs hg _
    exact ⟨hg, ⟨[], by simp [scan], by simp, by simp, fun x _ => rfl⟩, by simp⟩
  | cons v vs ih =>
    intro D Qs hg hdu
    have hv : v < n := hG v (by simp)
    have hvs : ∀ y ∈ vs, y < n := fun y hy => hG y (by simp [hy])
    have hg1 := hg.relax hdu hv
    have hdu1 : du ≤ (WordRAM.Std.relax n du (D, Qs) v).2.length := by
      unfold WordRAM.Std.relax; split_ifs <;> simp <;> wr_omega
    obtain ⟨hg2, ⟨new, hnew, hnewG, hnewD, hold⟩, hall⟩ := ih hvs hg1 hdu1
    have hsc : scan n du (D, Qs) (v :: vs) = scan n du (WordRAM.Std.relax n du (D, Qs) v) vs := rfl
    rw [hsc]
    refine ⟨hg2, ?_, ?_⟩
    · unfold WordRAM.Std.relax at hnew hnewG hnewD hold ⊢
      split_ifs at hnew hnewG hnewD hold ⊢ with hD
      · have hnot : v ∉ Qs := fun h => (hg.mem_iff v hv).1 h hD
        have hvD : v < D.length := hg.length ▸ hv
        refine ⟨v :: new, by simp [hnew], ?_, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · exact ⟨by simp, hnot⟩
          · obtain ⟨h1, h2⟩ := hnewG x hx
            exact ⟨by simp [h1], fun h => h2 (List.mem_append_left _ h)⟩
        · intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · have : x ∉ new := fun h => (hnewG x h).2 (by simp)
            rw [hold x this, getD_set_self hvD]
          · exact hnewD x hx
        · intro x hx
          simp only [List.mem_cons, not_or] at hx
          rw [hold x hx.2, getD_set_ne hx.1]
      · refine ⟨new, hnew, fun x hx => ?_, hnewD, hold⟩
        obtain ⟨h1, h2⟩ := hnewG x hx
        exact ⟨by simp [h1], h2⟩
    · intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · obtain ⟨new, hnew, -⟩ := (ih hvs hg1 hdu1).2.1
        rw [hnew]
        apply List.mem_append_left
        unfold WordRAM.Std.relax; split_ifs with hD
        · simp
        · exact (hg.mem_iff y hv).2 hD
      · exact hall y hy

/-! ### The invariant of the search -/

/-- The facts that hold after `hd` vertices are done. -/
structure BfsInv (n : ℕ) (G : ℕ → List ℕ) (s hd : ℕ) (Qs D : List ℕ) : Prop where
  good : Good n D Qs
  src : s ∈ Qs
  src_val : D.getD s 0 = 0
  hd_le : hd ≤ Qs.length
  path : ∀ v ∈ Qs, Path G s v (D.getD v 0)
  sorted : Qs.Pairwise fun a b => D.getD a 0 ≤ D.getD b 0
  spread : ∀ x ∈ Qs.drop hd, ∀ v ∈ Qs, D.getD v 0 ≤ D.getD x 0 + 1
  closed : ∀ x ∈ Qs.take hd, ∀ y ∈ G x, y ∈ Qs ∧ D.getD y 0 ≤ D.getD x 0 + 1

/-- The cells at the start: `0` for `s`, the mark for the others. -/
def bfsInitD (n s : ℕ) : List ℕ := (List.range n).map fun v => if v = s then 0 else n

theorem bfsInv_init {n s : ℕ} (G : ℕ → List ℕ) (hs : s < n) :
    BfsInv n G s 0 [s] (bfsInitD n s) := by
  have hsD : (bfsInitD n s).getD s 0 = 0 := by
    simp [bfsInitD, List.getD_eq_getElem?_getD, hs]
  refine ⟨⟨by simp [bfsInitD], List.nodup_singleton s, by simpa using hs, ?_, ?_⟩, by simp, hsD,
    by simp, ?_, List.pairwise_singleton _ _, ?_, by simp⟩
  · intro v hv
    simp only [List.mem_singleton, bfsInitD, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hv, Option.map_some, Option.getD_some]
    split_ifs with h <;> wr_omega
  · intro x hx; simp only [List.mem_singleton] at hx; subst hx; rw [hsD]; simp
  · intro v hv; simp only [List.mem_singleton] at hv; subst hv; rw [hsD]; exact Path.refl
  · intro x hx v hv
    simp only [List.drop_zero, List.mem_singleton] at hx hv; subst hx; subst hv; wr_omega

/-- **One vertex done.** Scanning the neighbours of the next vertex keeps the invariant. -/
theorem BfsInv.step {n : ℕ} {G : ℕ → List ℕ} {s hd : ℕ} {Qs D : List ℕ}
    (hG : ∀ u < n, ∀ v ∈ G u, v < n) (hi : BfsInv n G s hd Qs D) (hhd : hd < Qs.length) :
    BfsInv n G s (hd + 1)
      (scan n (D.getD (Qs.getD hd 0) 0 + 1) (D, Qs) (G (Qs.getD hd 0))).2
      (scan n (D.getD (Qs.getD hd 0) 0 + 1) (D, Qs) (G (Qs.getD hd 0))).1 := by
  generalize hu : Qs.getD hd 0 = u
  have huQ : u ∈ Qs := by rw [← hu, List.getD_eq_getElem _ _ hhd]; exact List.getElem_mem hhd
  have hun : u < n := hi.good.lt u huQ
  have hdrop : Qs.drop hd = u :: Qs.drop (hd + 1) := by
    rw [← hu, List.getD_eq_getElem _ _ hhd, List.drop_eq_getElem_cons hhd]
  have htake : Qs.take (hd + 1) = Qs.take hd ++ [u] := by
    rw [← hu, List.getD_eq_getElem _ _ hhd, List.take_add_one, List.getElem?_eq_getElem hhd]; rfl
  have hdu : D.getD u 0 + 1 ≤ Qs.length := hi.good.val_lt u huQ
  -- every found vertex has a value at most one more than `u`
  have hsp : ∀ v ∈ Qs, D.getD v 0 ≤ D.getD u 0 + 1 :=
    hi.spread u (by rw [hdrop]; exact List.mem_cons_self ..)
  obtain ⟨hg', ⟨new, hnew, hnewG, hnewD, hold⟩, hall⟩ := scan_spec (hG u hun) hi.good hdu
  generalize hS : scan n (D.getD u 0 + 1) (D, Qs) (G u) = S at hg' hnew hnewD hold hall
  obtain ⟨D', Q'⟩ := S
  simp only at hg' hnew hnewD hold hall ⊢
  subst hnew
  -- the old vertices keep their value
  have hkeep : ∀ v ∈ Qs, D'.getD v 0 = D.getD v 0 := fun v hv =>
    hold v fun h => (hnewG v h).2 hv
  have hval : ∀ v ∈ Qs ++ new, D'.getD v 0 ≤ D.getD u 0 + 1 := by
    intro v hv
    rcases List.mem_append.1 hv with hv | hv
    · rw [hkeep v hv]; exact hsp v hv
    · rw [hnewD v hv]
  refine ⟨hg', List.mem_append_left _ hi.src, by rw [hkeep s hi.src, hi.src_val],
    by simp; wr_omega, ?_, ?_, ?_, ?_⟩
  · intro v hv
    rcases List.mem_append.1 hv with hv | hv
    · rw [hkeep v hv]; exact hi.path v hv
    · rw [hnewD v hv]
      exact Path.step (hi.path u huQ) (hnewG v hv).1
  · refine List.pairwise_append.2 ⟨?_, ?_, ?_⟩
    · exact hi.sorted.imp_of_mem fun ha hb h => by rw [hkeep _ ha, hkeep _ hb]; exact h
    · exact List.Pairwise.imp_of_mem (R := fun _ _ => True)
        (fun ha hb _ => by rw [hnewD _ ha, hnewD _ hb]) (List.pairwise_of_forall fun _ _ => trivial)
    · intro a ha b hb; rw [hkeep a ha, hnewD b hb]; exact hsp a ha
  · intro x hx v hv
    rw [List.drop_append_of_le_length hhd] at hx
    rcases List.mem_append.1 hx with hx | hx
    · have hxQ : x ∈ Qs := List.mem_of_mem_drop hx
      have hux : D.getD u 0 ≤ D.getD x 0 := by
        have := hi.sorted.sublist (List.drop_sublist hd Qs)
        rw [hdrop] at this
        exact List.rel_of_pairwise_cons this hx
      rw [hkeep x hxQ]
      have := hval v hv; wr_omega
    · rw [hnewD x hx]
      have := hval v hv; wr_omega
  · intro x hx y hy
    rw [List.take_append_of_le_length (by wr_omega), htake] at hx
    rcases List.mem_append.1 hx with hx | hx
    · have hxQ : x ∈ Qs := List.mem_of_mem_take hx
      obtain ⟨h1, h2⟩ := hi.closed x hx y hy
      exact ⟨List.mem_append_left _ h1, by rw [hkeep y h1, hkeep x hxQ]; exact h2⟩
    · simp only [List.mem_singleton] at hx; subst hx
      refine ⟨hall y hy, ?_⟩
      rw [hkeep x huQ]; exact hval y (hall y hy)

/-- With all found vertices done, a walk of `k` edges to `v` means `v` is found with a value at
most `k`. -/
theorem BfsInv.le_of_path {n : ℕ} {G : ℕ → List ℕ} {s : ℕ} {Qs D : List ℕ}
    (hi : BfsInv n G s Qs.length Qs D) {v k : ℕ} (hp : Path G s v k) :
    v ∈ Qs ∧ D.getD v 0 ≤ k := by
  induction hp with
  | refl => exact ⟨hi.src, by rw [hi.src_val]⟩
  | step _ hy ih =>
    obtain ⟨h1, h2⟩ := hi.closed _ (by rw [List.take_length]; exact ih.1) _ hy
    exact ⟨h1, by wr_omega⟩

/-- **The search is right**: when all found vertices are done, the cells hold the answer. -/
theorem BfsInv.bfsDist {n : ℕ} {G : ℕ → List ℕ} {s : ℕ} {Qs D : List ℕ}
    (hi : BfsInv n G s Qs.length Qs D) : BfsDist n G s D := by
  refine ⟨hi.good.length, fun v hv => ?_⟩
  by_cases hvQ : v ∈ Qs
  · right
    have hlt := hi.good.val_lt v hvQ
    have hle := hi.good.length_le
    refine ⟨by wr_omega, hi.path v hvQ, fun j hj hpj => ?_⟩
    have := (hi.le_of_path hpj).2; wr_omega
  · left
    refine ⟨?_, fun k hpk => hvQ (hi.le_of_path hpk).1⟩
    by_contra h
    exact hvQ ((hi.good.mem_iff v hv).2 h)

/-! ### The cells of the queue -/

/-- The `n` cells of the queue: the found vertices, then zeros. -/
def qcells (n : ℕ) (Qs : List ℕ) : List ℕ := (List.range n).map fun i => Qs.getD i 0

theorem length_qcells (n : ℕ) (Qs : List ℕ) : (qcells n Qs).length = n := by simp [qcells]

theorem qcells_nil (n : ℕ) : qcells n [] = List.replicate n 0 := by
  refine List.ext_getElem (by simp [qcells]) fun i _ _ => ?_
  simp [qcells]

/-- Writing `v` after the found vertices adds `v` to the queue. -/
theorem qcells_append (n : ℕ) (Qs : List ℕ) (v : ℕ) :
    (qcells n Qs).set Qs.length v = qcells n (Qs ++ [v]) := by
  refine List.ext_getElem (by simp [qcells]) fun i hi _ => ?_
  simp only [List.length_set, length_qcells] at hi
  simp only [qcells, List.getElem_set, List.getElem_map, List.getElem_range]
  rcases lt_trichotomy i Qs.length with hlt | rfl | hgt
  · rw [ite_neg' (by wr_omega), List.getD_append _ _ _ _ hlt]
  · simp
  · rw [ite_neg' (by wr_omega), List.getD_eq_default _ _ (by wr_omega),
      List.getD_eq_default _ _ (by simp only [List.length_append, List.length_singleton]; wr_omega)]

theorem qcells_getElem {n : ℕ} {Qs : List ℕ} {i : ℕ} (h : i < (qcells n Qs).length) :
    (qcells n Qs)[i] = Qs.getD i 0 := by
  simp [qcells]

/-! ### Scanning the neighbours of one vertex -/

theorem scan_take_succ {n du : ℕ} {st : List ℕ × List ℕ} {vs : List ℕ} {r : ℕ}
    (hr : r < vs.length) :
    scan n du st (vs.take (r + 1)) = relax n du (scan n du st (vs.take r)) (vs.getD r 0) := by
  simp only [scan, List.take_add_one, List.getElem?_eq_getElem hr, Option.toList_some,
    List.foldl_append, List.foldl_cons, List.foldl_nil, List.getD_eq_getElem _ _ hr]

theorem relax_pos {n du v : ℕ} {D Qs : List ℕ} (h : D.getD v 0 = n) :
    relax n du (D, Qs) v = (D.set v du, Qs ++ [v]) := by
  simp only [relax]; rw [ite_pos' h]

theorem relax_neg {n du v : ℕ} {D Qs : List ℕ} (h : D.getD v 0 ≠ n) :
    relax n du (D, Qs) v = (D, Qs) := by
  simp only [relax]; rw [ite_neg' h]

wram_def bfsScan (o, b, n, h, q, u, tl) {
  du := mem[h + u] + 1
  lo := mem[o + u]
  hi := mem[o + u + 1]
  for j in lo .. hi {
    if mem[h + mem[b + j]] == n {
      mem[h + mem[b + j]] := du
      mem[q + tl] := mem[b + j]
      tl := tl + 1
    }
  }
  return tl
}

/-- Scan the neighbours of `u`, with the cells `D` at `h` and the queue at `q`. The value is
the new number of found vertices. -/
def bfsScanSpec : Spec (ℕ × (ℕ → List ℕ) × List ℕ × List ℕ × ℕ) where
  pre := fun (n, G, D, Qs, u) args => ⨆ (o : ℕ) (b : ℕ) (h : ℕ) (q : ℕ),
    ⌜args = [o, b, n, h, q, u, Qs.length] ∧ u < n ∧ (∀ x < n, ∀ v ∈ G x, v < n) ∧ Good n D Qs ∧
      D.getD u 0 + 1 ≤ Qs.length⌝ *
    Assn.adj o b n G * Assn.list h D * Assn.list q (qcells n Qs)
  post := fun (n, G, D, Qs, u) args v => ⨆ (o : ℕ) (b : ℕ) (h : ℕ) (q : ℕ),
    ⌜args = [o, b, n, h, q, u, Qs.length] ∧
      v = (scan n (D.getD u 0 + 1) (D, Qs) (G u)).2.length⌝ *
    Assn.adj o b n G * Assn.list h (scan n (D.getD u 0 + 1) (D, Qs) (G u)).1 *
      Assn.list q (qcells n (scan n (D.getD u 0 + 1) (D, Qs) (G u)).2)

theorem bfsScan_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some bfsScan) :
    Meets w p f (bfsScanSpec.withCost fun x _ => 45 * (x.2.1 x.2.2.2.2).length + 40) := by
  sep_enter ⟨n, G, D, Qs, u⟩
  sep_apply (adj_eq o b n G).symm
  have hlo := length_offsets n G
  have hD := h_3.length
  have hO0 : (offsets n G)[u]'(by wr_omega) = start G u := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD G (by wr_omega)]
  have hO1 : (offsets n G)[u + 1]'(by wr_omega) = start G u + (G u).length := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD G (by wr_omega), start_succ]
  have hDu : D[u]'(by wr_omega) = D.getD u 0 := (List.getD_eq_getElem _ _ _).symm
  sep_step
  sep_step
  sep_step
  rw [hO0] at hlo_1; rw [hO1] at hhi; rw [hDu] at hdu
  subst hlo_1 hhi hdu
  have hS0 : scan n (D.getD u 0 + 1) (D, Qs) ((G u).take (start G u - start G u)) = (D, Qs) := by
    rw [Nat.sub_self, List.take_zero]; rfl
  sep_apply (congrArg (fun S => Assn.list h S.1) hS0).symm
  sep_apply (congrArg (fun S => Assn.list q (qcells n S.2)) hS0).symm
  have hS0' : Qs.length = (scan n (D.getD u 0 + 1) (D, Qs)
      ((G u).take (start G u - start G u))).2.length := by rw [hS0]
  rw [hS0']
  sep_for fun j => ⟨[o, b, n, h, q, u,
      (scan n (D.getD u 0 + 1) (D, Qs) ((G u).take (j - start G u))).2.length, D.getD u 0 + 1,
      start G u, start G u + (G u).length, j], start G u ≤ j,
    35 * (start G u + (G u).length - j) + 5,
    [Assn.list o (offsets n G), Assn.list b (targets n G),
      Assn.list h (scan n (D.getD u 0 + 1) (D, Qs) ((G u).take (j - start G u))).1,
      Assn.list q (qcells n (scan n (D.getD u 0 + 1) (D, Qs) ((G u).take (j - start G u))).2)]⟩
  · obtain ⟨r, rfl⟩ : ∃ r, j = start G u + r := ⟨j - start G u, by wr_omega⟩
    have hr : r < (G u).length := by wr_omega
    rw [Nat.add_sub_cancel_left]
    rw [show start G u + r + 1 - start G u = r + 1 by wr_omega, scan_take_succ hr]
    have hsub : ∀ v ∈ (G u).take r, v < n := fun v hv => h_2 u h_1 v (List.mem_of_mem_take hv)
    have hgS := (scan_spec hsub h_3 (by wr_omega)).1
    generalize scan n (D.getD u 0 + 1) (D, Qs) ((G u).take r) = S at hgS ⊢
    obtain ⟨D', Q'⟩ := S
    simp only at hgS ⊢
    have hlt := length_targets n G
    have hsu := start_succ G u
    have hsn := start_mono G (show u + 1 ≤ n by wr_omega)
    have hT : (targets n G)[start G u + r]'(by wr_omega) = (G u).getD r 0 := by
      rw [← List.getD_eq_getElem _ 0, targets_getD h_1 hr]
    have hv : (G u).getD r 0 < n := by
      rw [List.getD_eq_getElem _ _ hr]; exact h_2 u h_1 _ (List.getElem_mem hr)
    have hD' := hgS.length
    have hql := length_qcells n Q'
    have hv' : (targets n G)[start G u + r]'(by wr_omega) < n := hT ▸ hv
    have hget : D'[(targets n G)[start G u + r]]'(by wr_omega) = D'.getD ((G u).getD r 0) 0 := by
      rw [← hT, List.getD_eq_getElem _ _ (by wr_omega)]
    sep_step
    · have hc : D'.getD ((G u).getD r 0) 0 = n := hget ▸ hcond
      have hQ := hgS.length_lt hv hc
      rw [relax_pos hc]
      sep_run
      rw [hT]; exact qcells_append n Q' _
    · have hc : D'.getD ((G u).getD r 0) 0 ≠ n := hget ▸ hcond
      rw [relax_neg hc]
      sep_run
  · rw [Nat.add_sub_cancel_left, List.take_length]
    sep_run
    rw [← adj_eq]
    sep_entail

/-! ### The search -/

/-- The cells of the distances while they are filled with the mark. -/
def fillD (n i : ℕ) : List ℕ := (List.range n).map fun v => if v < i then n else 0

theorem length_fillD (n i : ℕ) : (fillD n i).length = n := by simp [fillD]

theorem fillD_zero (n : ℕ) : fillD n 0 = List.replicate n 0 := by
  refine List.ext_getElem (by simp [fillD]) fun v _ _ => ?_
  simp [fillD]

theorem fillD_succ (n i : ℕ) : (fillD n i).set i n = fillD n (i + 1) := by
  refine List.ext_getElem (by simp [fillD]) fun v hv _ => ?_
  simp only [fillD, List.getElem_set, List.getElem_map, List.getElem_range]
  by_cases h : i = v
  · subst h; simp
  · rw [ite_neg' h]
    by_cases h' : v < i
    · rw [ite_pos' h', ite_pos' (by wr_omega)]
    · rw [ite_neg' h', ite_neg' (by wr_omega)]

theorem fillD_set (n s : ℕ) : (fillD n n).set s 0 = bfsInitD n s := by
  refine List.ext_getElem (by simp [fillD, bfsInitD]) fun v hv _ => ?_
  simp only [List.length_set, length_fillD] at hv
  simp only [fillD, bfsInitD, List.getElem_set, List.getElem_map, List.getElem_range]
  by_cases h : s = v
  · subst h; simp
  · rw [ite_neg' h, ite_pos' hv, ite_neg' (Ne.symm h)]

/-- The number of neighbours of the vertices of `l`. -/
def degsum (G : ℕ → List ℕ) (l : List ℕ) : ℕ := (l.map fun x => (G x).length).sum

/-- Distinct vertices have at most `start G n` neighbours in all. -/
theorem degsum_le {G : ℕ → List ℕ} {n : ℕ} {l : List ℕ} (hl : l.Nodup) (h : ∀ x ∈ l, x < n) :
    degsum G l ≤ start G n := by
  rw [degsum, start, ← List.sum_toFinset _ hl, ← List.sum_toFinset _ (List.nodup_range),
    List.toFinset_range]
  exact Finset.sum_le_sum_of_subset fun x hx =>
    Finset.mem_range.2 (h x (List.mem_toFinset.1 hx))

theorem degsum_take_succ (G : ℕ → List ℕ) {l : List ℕ} {k : ℕ} (hk : k < l.length) :
    degsum G (l.take (k + 1)) = degsum G (l.take k) + (G (l.getD k 0)).length := by
  rw [degsum, degsum, List.take_add_one, List.getElem?_eq_getElem hk, List.getD_eq_getElem _ _ hk,
    Option.toList_some, List.map_append, List.sum_append]
  simp

end WordRAM.Std

namespace WordRAM.Assn

open WordRAM.Std

/-- The `n` cells at `h` hold the distances from `s` in `G`, with the mark `n` for the vertices
that `s` does not reach. -/
def dists (h n : ℕ) (G : ℕ → List ℕ) (s : ℕ) : Assn := ⨆ (D : List ℕ), ⌜BfsDist n G s D⌝ * list h D

theorem dists_intro {h n : ℕ} {G : ℕ → List ℕ} {s : ℕ} {D : List ℕ} (hD : BfsDist n G s D) :
    list h D ≤ dists h n G s * gc := by
  refine le_trans ?_ (le_mul_gc _)
  refine le_trans ?_ (le_iSup_of D le_rfl)
  rw [pure_of_holds hD, one_mul]

theorem qcells_le_block (q n : ℕ) (Qs : List ℕ) :
    list q (qcells n Qs) ≤ block q n * gc :=
  le_trans (list_le_block (length_qcells n Qs)) (le_mul_gc _)

theorem noDebt_dists (h n : ℕ) (G : ℕ → List ℕ) (s : ℕ) : NoDebt (dists h n G s) :=
  noDebt_iSup fun _ => (noDebt_pure _).mul (noDebt_list _ _)

end WordRAM.Assn

namespace WordRAM.Std

instance Affine.dists {h n : ℕ} {G : ℕ → List ℕ} {s : ℕ} : Affine (Assn.dists h n G s) :=
  ⟨Assn.noDebt_dists h n G s⟩

wram_def bfs (scanP : ℕ) (o, b, n, s, h) {
  for i in 0 .. n {
    mem[h + i] := n
  }
  mem[h + s] := 0
  hd := 0
  mem[h + n + hd] := s
  tl := 1
  while hd < tl {
    u := mem[h + n + hd]
    hd := hd + 1
    tl := scanP(o, b, n, h, h + n, u, tl)
  }
  return h + n + n
}

/-- Breadth-first search from `s` in the graph `G` on `n` vertices, in adjacency arrays at `o`
and `b`. It takes `2 * n` cells from the tank at `h`: the distances at `h` and the queue at
`h + n`. The new heap pointer is returned. -/
def bfsSpec (w : ℕ) : Spec (ℕ × (ℕ → List ℕ) × ℕ × ℕ) where
  pre := fun (n, G, s, r) args => ⨆ (o : ℕ) (b : ℕ) (h : ℕ), ⌜args = [o, b, n, s, h] ∧ s < n ∧
    (∀ u < n, ∀ v ∈ G u, v < n) ∧ h + n + n < 2 ^ w⌝ *
      Assn.adj o b n G * Assn.tank h (n + n + r)
  post := fun (n, G, s, r) args v => ⨆ (o : ℕ) (b : ℕ) (h : ℕ), ⌜args = [o, b, n, s, h] ∧
    v = h + n + n⌝ * Assn.adj o b n G * Assn.dists h n G s * Assn.block (h + n) n *
      Assn.tank (h + (n + n)) r

/-- The cost of `bfs`: `O(n + m)` for `m = start G n` edges. -/
def bfsCost (n m : ℕ) : ℕ := 100 * n + 45 * m + 65

theorem bfs_meets {w : ℕ} {p : Program} {f scanP : ℕ} (hp : p.procs[f]? = some (bfs scanP))
    (hscan : Meets w p scanP (bfsScanSpec.withCost fun x _ => 45 * (x.2.1 x.2.2.2.2).length + 40)) :
    Meets w p f ((bfsSpec w).withCost fun x _ => bfsCost x.1 (start x.2.1 x.1)) := by
  sep_enter ⟨n, G, s, r⟩
  sep_apply Assn.tank_take h (n + n) r
  sep_apply list_replicate_split h n n
  sep_apply (congrArg (Assn.list h) (fillD_zero n)).symm
  sep_apply (congrArg (Assn.list (h + n)) (qcells_nil n)).symm
  have hq0 := length_qcells n []
  have hf0 := length_fillD n 0
  sep_for fun i => ⟨[o, b, n, s, h, i, 0, 0, 0], i ≤ n ∧ (fillD n i).length = n,
    20 * (n - i) + (70 * n + 45 * start G n + 45), [Assn.adj o b n G, Assn.list h (fillD n i),
      Assn.list (h + n) (qcells n []), Assn.tank (h + (n + n)) r]⟩
  · sep_run
    · exact fillD_succ n i
    · exact length_fillD n _
  · have hq1 : 0 < n := by wr_omega
    sep_step
    rw [fillD_set n s]
    sep_step
    sep_step
    sep_step
    have hQ1 := qcells_append n [] s
    simp only [List.length_nil, List.nil_append] at hQ1
    rw [hQ1]
    have hinit := bfsInv_init G h_1
    sep_while (fun (x : ℕ × List ℕ × List ℕ × ℕ) => (⟨[o, b, n, s, h, n, x.1, x.2.1.length, x.2.2.2],
        BfsInv n G s x.1 x.2.1 x.2.2.1,
        70 * (n - x.1) + 45 * (start G n - degsum G (x.2.1.take x.1)) + 20,
        [Assn.adj o b n G, Assn.list h x.2.2.1, Assn.list (h + n) (qcells n x.2.1),
          Assn.tank (h + (n + n)) r]⟩ : SInv))
      (fun x => n - x.1) from (0, [s], bfsInitD n s, 0) with ⟨hd, Qs, D, u⟩
    · have hle := hinv_2.good.length_le
      have hgood := hinv_2.good
      have huQ : Qs.getD hd 0 ∈ Qs := by
        rw [List.getD_eq_getElem _ _ hcond]; exact List.getElem_mem hcond
      have hun := hgood.lt _ huQ
      have hdu : D.getD (Qs.getD hd 0) 0 + 1 ≤ Qs.length := hgood.val_lt _ huQ
      have hql := length_qcells n Qs
      have hstep := hinv_2.step h_2 hcond
      have hdeg := degsum_take_succ G hcond
      have hdeg' := degsum_le (G := G) (hstep.good.nodup.sublist (List.take_sublist (hd + 1) _))
        (fun x hx => hstep.good.lt x (List.mem_of_mem_take hx))
      have hpre : (scan n (D.getD (Qs.getD hd 0) 0 + 1) (D, Qs) (G (Qs.getD hd 0))).2.take (hd + 1) =
          Qs.take (hd + 1) := by
        obtain ⟨new, hnew, -⟩ := (scan_spec (h_2 _ hun) hgood hdu).2.1
        rw [hnew, List.take_append_of_le_length (by wr_omega)]
      rw [hpre] at hdeg'
      sep_step
      rw [qcells_getElem] at hu_1
      subst hu_1
      sep_run
      rw [hpre]; push_cast; wr_omega
    · obtain rfl : hd = Qs.length := by have := hinv_2.hd_le; wr_omega
      have hdist := hinv_2.bfsDist
      sep_apply Assn.dists_intro (h := h) hdist
      sep_apply Assn.qcells_le_block (h + n) n Qs
      have hle := hinv_2.good.length_le
      have hdeg := degsum_le (G := G) (hinv_2.good.nodup.sublist (List.take_sublist Qs.length _))
        (fun x hx => hinv_2.good.lt x (List.mem_of_mem_take hx))
      sep_run
  · simp only [bfsCost]; push_cast; wr_omega

/-! ### Costs in `O` form -/

section CostO

variable {w : ℕ} {p : Program} {f : ℕ}

theorem bfsScan_meetsO (hp : p.procs[f]? = some bfsScan) :
    MeetsO w p f bfsScanSpec fun x _ => (x.2.1 x.2.2.2.2).length + 1 :=
  MeetsO.of_meets (bfsScan_meets hp) ⟨45, fun _ => by dsimp only; wr_omega⟩

/-- The search takes `O(n + m)` steps, for `m = start G n` edges. -/
theorem bfs_meetsO {scanP : ℕ} (hp : p.procs[f]? = some (bfs scanP))
    (hscan : p.procs[scanP]? = some bfsScan) :
    MeetsO w p f (bfsSpec w) fun x _ => x.1 + start x.2.1 x.1 + 1 :=
  MeetsO.of_meets (bfs_meets hp (bfsScan_meets hscan)) ⟨100, fun _ => by simp only [bfsCost]; wr_omega⟩

end CostO

/-! ### The module -/

/-- The search and its scan, by name. `bfs` calls `bfsScan`. -/
def bfsMod : Module String := ⟨[("bfsScan", fun _ => bfsScan),
  ("bfs", fun idx => bfs (idx "bfsScan"))]⟩

/-- In every program that places `bfsMod`, the search takes `O(n + m)` steps, and the scan of a
vertex takes `O(deg u + 1)` steps. -/
theorem bfsMod_meets {w : ℕ} {p : Program} {idx : String → ℕ} (hp : bfsMod.Placed p idx) :
    MeetsO w p (idx "bfsScan") bfsScanSpec (fun x _ => (x.2.1 x.2.2.2.2).length + 1) ∧
    MeetsO w p (idx "bfs") (bfsSpec w) (fun x _ => x.1 + start x.2.1 x.1 + 1) := by
  have hscan := hp.get (n := "bfsScan") (b := fun _ => bfsScan) (by simp [bfsMod])
  have hb := hp.get (n := "bfs") (b := fun idx => bfs (idx "bfsScan")) (by simp [bfsMod])
  exact ⟨bfsScan_meetsO hscan, bfs_meetsO hb hscan⟩

end WordRAM.Std
