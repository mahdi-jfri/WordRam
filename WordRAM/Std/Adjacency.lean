module

public import WordRAM.Sep.Tactic
public import WordRAM.Sep.CostSpec
public import WordRAM.Sep.Layouts
public import WordRAM.Syntax
public import WordRAM.Module
public import WordRAM.Cost.Dominated
public import WordRAM.Std.ListFacts
public import WordRAM.Std.Array

/-!
# Adjacency arrays

A graph on the vertices `0, …, n - 1` is a function `G : ℕ → List ℕ`, the neighbours of each
vertex in order. Its adjacency arrays are two lists:

* the offsets `start G 0, …, start G n`, where `start G u` is the number of neighbours of the
  vertices below `u`;
* the neighbours of `0`, then those of `1`, and so on (`targets n G`).

So the neighbours of `u` are at the places `start G u, …, start G (u + 1) - 1` of the second
list. `Assn.adj o b n G` owns the two lists, at `o` and at `b`.

`adjBuild` makes the arrays of a graph given by a list `E` of directed edges `(u, v)`, stored as
`u₀, v₀, u₁, v₁, …`. The graph is `adjOf E`: the neighbours of `u` are the ends of the edges out
of `u`, in the order of `E`. The procedure counts the edges out of each vertex, takes prefix
sums (with `prefixSums` of `WordRAM/Std/Array.lean`), and then puts each edge in place, from
the last edge to the first. It takes `O(n + m)` steps for `m` edges.
-/

@[expose] public section

open WordRAM.Sep

namespace WordRAM.Std

theorem ite_pos' {α : Sort*} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := by simp [h]

theorem ite_neg' {α : Sort*} {p : Prop} [Decidable p] {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by simp [h]

/-! ### Adjacency arrays of a graph -/

/-- The number of neighbours of the vertices below `u`. -/
def start (G : ℕ → List ℕ) (u : ℕ) : ℕ := ((List.range u).map fun z => (G z).length).sum

/-- The offsets of the vertices `0, …, n`. -/
def offsets (n : ℕ) (G : ℕ → List ℕ) : List ℕ := (List.range (n + 1)).map (start G)

/-- The neighbours of `0`, then those of `1`, and so on up to `n - 1`. -/
def targets (n : ℕ) (G : ℕ → List ℕ) : List ℕ := (List.range n).flatMap G

theorem start_zero (G : ℕ → List ℕ) : start G 0 = 0 := rfl

theorem start_succ (G : ℕ → List ℕ) (u : ℕ) : start G (u + 1) = start G u + (G u).length := by
  simp [start, List.range_succ]

theorem start_mono (G : ℕ → List ℕ) {u v : ℕ} (h : u ≤ v) : start G u ≤ start G v := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [start_succ]; wr_omega

theorem targets_succ (n : ℕ) (G : ℕ → List ℕ) : targets (n + 1) G = targets n G ++ G n := by
  simp [targets, List.range_succ, List.flatMap_append]

theorem length_targets (n : ℕ) (G : ℕ → List ℕ) : (targets n G).length = start G n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [targets_succ, List.length_append, ih, start_succ]

theorem length_offsets (n : ℕ) (G : ℕ → List ℕ) : (offsets n G).length = n + 1 := by
  simp [offsets]

/-- **The neighbours of `u` are at `start G u` on.** -/
theorem targets_getD {n : ℕ} {G : ℕ → List ℕ} {u r : ℕ} (hu : u < n) (hr : r < (G u).length) :
    (targets n G).getD (start G u + r) 0 = (G u).getD r 0 := by
  induction n with
  | zero => wr_omega
  | succ n ih =>
    rw [targets_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hu with hu | rfl
    · have : start G u + r < (targets n G).length := by
        rw [length_targets]
        have := start_mono G (show u + 1 ≤ n by wr_omega)
        rw [start_succ] at this; wr_omega
      rw [List.getD_append _ _ _ _ this, ih hu]
    · rw [List.getD_append_right _ _ _ _ (by rw [length_targets]; wr_omega), length_targets,
        Nat.add_sub_cancel_left]

theorem offsets_getD {n u : ℕ} (G : ℕ → List ℕ) (hu : u ≤ n) :
    (offsets n G).getD u 0 = start G u := by
  rw [offsets, List.getD_eq_getElem _ _ (by simp; wr_omega)]; simp

end WordRAM.Std

namespace WordRAM.Assn

open WordRAM.Std

/-- The adjacency arrays of `G` on `n` vertices, at `o` and `b`. -/
def adj (o b n : ℕ) (G : ℕ → List ℕ) : Assn :=
  Assn.list o (offsets n G) * Assn.list b (targets n G)

end WordRAM.Assn

namespace WordRAM.Std

/-! ### Edge lists -/

/-- The cells of a list of edges: `u₀, v₀, u₁, v₁, …`. -/
def edgeCells (E : List (ℕ × ℕ)) : List ℕ := E.flatMap fun e => [e.1, e.2]

/-- The graph of a list of directed edges: the ends of the edges out of `u`, in order. -/
def adjOf (E : List (ℕ × ℕ)) (u : ℕ) : List ℕ := (E.filter fun e => e.1 = u).map Prod.snd

/-- The number of edges among the first `i` whose tail is `u`. -/
def cnt (E : List (ℕ × ℕ)) (i u : ℕ) : ℕ := ((E.take i).filter fun e => e.1 = u).length

theorem length_edgeCells (E : List (ℕ × ℕ)) : (edgeCells E).length = E.length + E.length := by
  induction E with
  | nil => rfl
  | cons e E ih => simp only [edgeCells, List.flatMap_cons] at ih ⊢; simp [ih]; wr_omega

theorem edgeCells_getD {E : List (ℕ × ℕ)} {i : ℕ} (hi : i < E.length) :
    (edgeCells E).getD (i + i) 0 = (E.getD i (0, 0)).1 ∧
      (edgeCells E).getD (i + i + 1) 0 = (E.getD i (0, 0)).2 := by
  induction E generalizing i with
  | nil => simp at hi
  | cons e E ih =>
    simp only [edgeCells, List.flatMap_cons] at ih ⊢
    rcases i with _ | i
    · simp
    · have := ih (by simpa using hi)
      rw [show i + 1 + (i + 1) = (i + i) + 2 by wr_omega, show i + i + 2 + 1 = (i + i + 1) + 2 by wr_omega]
      simpa using this

theorem length_adjOf (E : List (ℕ × ℕ)) (u : ℕ) : (adjOf E u).length = cnt E E.length u := by
  simp [adjOf, cnt]

theorem cnt_zero (E : List (ℕ × ℕ)) (u : ℕ) : cnt E 0 u = 0 := by simp [cnt]

theorem cnt_succ {E : List (ℕ × ℕ)} {i : ℕ} (hi : i < E.length) (u : ℕ) :
    cnt E (i + 1) u = cnt E i u + if (E.getD i (0, 0)).1 = u then 1 else 0 := by
  simp only [cnt, List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
    List.filter_append, List.length_append, List.getD_eq_getElem _ _ hi]
  split_ifs with h <;> simp [h]

theorem cnt_le (E : List (ℕ × ℕ)) (i u : ℕ) : cnt E i u ≤ i := by
  unfold cnt
  exact (List.length_filter_le _ _).trans (List.length_take_le _ _)

theorem cnt_mono (E : List (ℕ × ℕ)) {i j : ℕ} (h : i ≤ j) (u : ℕ) : cnt E i u ≤ cnt E j u := by
  unfold cnt
  exact (List.take_sublist_take_left h).filter _ |>.length_le

/-- Edge `i`, with tail `u`, is the neighbour of `u` at the place `cnt E i u`. -/
theorem adjOf_getD_cnt {E : List (ℕ × ℕ)} {i : ℕ} (hi : i < E.length) :
    cnt E i (E.getD i (0, 0)).1 < (adjOf E (E.getD i (0, 0)).1).length ∧
      (adjOf E (E.getD i (0, 0)).1).getD (cnt E i (E.getD i (0, 0)).1) 0 = (E.getD i (0, 0)).2 := by
  have hE : E = E.take i ++ E.getD i (0, 0) :: E.drop (i + 1) := by
    rw [List.getD_eq_getElem _ _ hi, ← List.drop_eq_getElem_cons hi, List.take_append_drop]
  generalize E.getD i (0, 0) = x at hE ⊢
  have hsplit : adjOf E x.1 = ((E.take i).filter fun e => e.1 = x.1).map Prod.snd ++
      x.2 :: ((E.drop (i + 1)).filter fun e => e.1 = x.1).map Prod.snd := by
    conv_lhs => rw [adjOf, hE]
    simp
  rw [hsplit, cnt]
  refine ⟨by simp, ?_⟩
  rw [List.getD_append_right _ _ _ _ (by simp)]
  simp

theorem countP_lt_succ (E : List (ℕ × ℕ)) (N : ℕ) :
    E.countP (fun e => e.1 < N + 1) = E.countP (fun e => e.1 < N) + E.countP (fun e => e.1 = N) := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    simp only [List.countP_cons, ih, decide_eq_true_eq]
    split_ifs <;> wr_omega

theorem start_adjOf (E : List (ℕ × ℕ)) (N : ℕ) :
    start (adjOf E) N = E.countP fun e => e.1 < N := by
  induction N with
  | zero => simp [start]
  | succ N ih =>
    rw [start_succ, ih, countP_lt_succ, length_adjOf, cnt, List.take_length]
    simp only [List.countP_eq_length_filter]

/-- When every tail is a vertex, the offset of `n` is the number of edges. -/
theorem start_adjOf_eq {E : List (ℕ × ℕ)} {n : ℕ} (hE : ∀ x ∈ E, x.1 < n) :
    start (adjOf E) n = E.length := by
  rw [start_adjOf, List.countP_eq_length]; simpa using hE

theorem edgeCells_getElem_fst {E : List (ℕ × ℕ)} {i : ℕ} (hi : i < E.length)
    (h : i + i < (edgeCells E).length) : (edgeCells E)[i + i] = (E.getD i (0, 0)).1 := by
  rw [← List.getD_eq_getElem _ 0 h]; exact (edgeCells_getD hi).1

theorem edgeCells_getElem_snd {E : List (ℕ × ℕ)} {i : ℕ} (hi : i < E.length)
    (h : i + i + 1 < (edgeCells E).length) : (edgeCells E)[i + i + 1] = (E.getD i (0, 0)).2 := by
  rw [← List.getD_eq_getElem _ 0 h]; exact (edgeCells_getD hi).2

theorem tail_lt {E : List (ℕ × ℕ)} {n i : ℕ} (hE : ∀ x ∈ E, x.1 < n) (hi : i < E.length) :
    (E.getD i (0, 0)).1 < n := by
  rw [List.getD_eq_getElem _ _ hi]; exact hE _ (List.getElem_mem hi)

/-- No edge has the tail `n`. -/
theorem cnt_eq_zero {E : List (ℕ × ℕ)} {n : ℕ} (hE : ∀ x ∈ E, x.1 < n) (i : ℕ) :
    cnt E i n = 0 := by
  rw [cnt, List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro x hx
  have := hE x (List.mem_of_mem_take hx)
  simp; wr_omega

/-! ### The count -/

/-- The counts of the tails `0, …, n` among the first `i` edges. -/
def countList (E : List (ℕ × ℕ)) (n i : ℕ) : List ℕ := (List.range (n + 1)).map (cnt E i)

theorem length_countList (E : List (ℕ × ℕ)) (n i : ℕ) : (countList E n i).length = n + 1 := by
  simp [countList]

theorem countList_zero (E : List (ℕ × ℕ)) (n : ℕ) : countList E n 0 = List.replicate (n + 1) 0 := by
  refine List.ext_getElem (by simp [countList]) fun j _ _ => ?_
  simp [countList, cnt_zero]

theorem countList_getElem {E : List (ℕ × ℕ)} {n i j : ℕ} (h : j < (countList E n i).length) :
    (countList E n i)[j] = cnt E i j := by
  simp [countList]

theorem countList_succ {E : List (ℕ × ℕ)} {n i : ℕ} (hi : i < E.length) :
    (countList E n i).set (E.getD i (0, 0)).1 (cnt E i (E.getD i (0, 0)).1 + 1) =
      countList E n (i + 1) := by
  refine List.ext_getElem (by simp [countList]) fun j h₁ _ => ?_
  simp only [List.length_set, length_countList] at h₁
  simp only [countList, List.getElem_set, List.getElem_map, List.getElem_range, cnt_succ hi]
  by_cases hj : (E.getD i (0, 0)).1 = j
  · subst hj; simp only [↓reduceIte]
  · simp only [hj, ↓reduceIte, Nat.add_zero]

wram_def adjCount (e, m, h) {
  for i in 0 .. m {
    mem[h + mem[e + i + i]] := mem[h + mem[e + i + i]] + 1
  }
  return 0
}

/-- Count the tails of the `m` edges at `e` into the `n + 1` zero cells at `h`. -/
def adjCountSpec : Spec (ℕ × List (ℕ × ℕ)) where
  pre := fun (n, E) args => ⨆ (e : ℕ) (h : ℕ), ⌜args = [e, E.length, h] ∧ ∀ x ∈ E, x.1 < n⌝ *
    Assn.list e (edgeCells E) * Assn.list h (List.replicate (n + 1) 0)
  post := fun (n, E) args v => ⨆ (e : ℕ) (h : ℕ), ⌜args = [e, E.length, h] ∧ v = 0⌝ *
    Assn.list e (edgeCells E) * Assn.list h (countList E n E.length)

theorem adjCount_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some adjCount) :
    Meets w p f (adjCountSpec.withCost fun x _ => 34 * x.2.length + 13) := by
  sep_enter ⟨n, E⟩
  sep_apply (congrArg (Assn.list h) (countList_zero E n)).symm
  sep_for fun i => ⟨[e, E.length, h, i], i ≤ E.length, 25 * (E.length - i) + 5,
    [Assn.list e (edgeCells E), Assn.list h (countList E n i)]⟩
  · have hl := length_edgeCells E
    have hc := length_countList E n i
    have hu := tail_lt h_1 hhi
    have hu' : (edgeCells E)[i + i]'(by wr_omega) < n := by rw [edgeCells_getElem_fst hhi]; exact hu
    sep_run
    · rw [countList_getElem, edgeCells_getElem_fst hhi]
      have := cnt_le E i (E.getD i (0, 0)).1
      wr_omega
    · simp only [countList_getElem, edgeCells_getElem_fst hhi]
      exact countList_succ hhi
  · sep_run

/-! ### From the counts to the offsets -/

/-- The cell `u` of the offsets while the edges `i, …, m - 1` are put in place: the start of `u`
and the number of edges of `u` not yet placed. Cell `n` holds `m`. -/
def offList (E : List (ℕ × ℕ)) (n i : ℕ) : List ℕ :=
  (List.range (n + 1)).map fun j => if j < n then start (adjOf E) j + cnt E i j else E.length

theorem length_offList (E : List (ℕ × ℕ)) (n i : ℕ) : (offList E n i).length = n + 1 := by
  simp [offList]

theorem offList_getElem {E : List (ℕ × ℕ)} {n i j : ℕ} (hj : j < n)
    (h : j < (offList E n i).length) : (offList E n i)[j] = start (adjOf E) j + cnt E i j := by
  simp [offList, hj]

theorem sum_take_countList (E : List (ℕ × ℕ)) {n j : ℕ} (hj : j ≤ n) :
    ((countList E n E.length).take (j + 1)).sum = start (adjOf E) (j + 1) := by
  rw [countList, ← List.map_take, List.take_range, Nat.min_eq_left (by wr_omega), start]
  simp [length_adjOf]

/-- The prefix sums of the counts are the offsets with all edges still to place. -/
theorem prefixSumList_countList {E : List (ℕ × ℕ)} {n : ℕ} (hE : ∀ x ∈ E, x.1 < n) :
    prefixSumList (countList E n E.length) = offList E n E.length := by
  have htake : ∀ j ≤ n, ((countList E n E.length).take (j + 1)).sum = start (adjOf E) (j + 1) :=
    fun j hj => sum_take_countList E hj
  refine List.ext_getElem (by simp [prefixSumList, length_countList, offList]) fun j h _ => ?_
  simp only [prefixSumList, length_countList, List.length_map, List.length_range] at h
  simp only [prefixSumList, offList, List.getElem_map, List.getElem_range, length_countList]
  rw [htake j (by wr_omega), start_succ, length_adjOf]
  split_ifs with hj
  · rfl
  · rw [show j = n by wr_omega, cnt_eq_zero hE, start_adjOf_eq hE]; rfl

theorem sum_countList {E : List (ℕ × ℕ)} {n : ℕ} (hE : ∀ x ∈ E, x.1 < n) :
    (countList E n E.length).sum = E.length := by
  rw [← List.take_of_length_le (le_of_eq (length_countList E n E.length)),
    sum_take_countList E le_rfl, start_succ, length_adjOf, cnt_eq_zero hE, start_adjOf_eq hE,
    Nat.add_zero]

/-- With all edges placed, the offsets are those of the graph. -/
theorem offList_zero {E : List (ℕ × ℕ)} {n : ℕ} (hE : ∀ x ∈ E, x.1 < n) :
    offList E n 0 = offsets n (adjOf E) := by
  refine List.ext_getElem (by simp [offList, offsets]) fun j h _ => ?_
  simp only [length_offList] at h
  simp only [offList, offsets, List.getElem_map, List.getElem_range, cnt_zero, Nat.add_zero]
  split_ifs with hj
  · rfl
  · rw [show j = n by wr_omega, start_adjOf_eq hE]

/-- **Putting edge `i` in place.** Its tail `u` has one edge less to place. -/
theorem offList_set {E : List (ℕ × ℕ)} {n i : ℕ} (hE : ∀ x ∈ E, x.1 < n) (hi : i < E.length) :
    (offList E n (i + 1)).set (E.getD i (0, 0)).1
      (start (adjOf E) (E.getD i (0, 0)).1 + cnt E i (E.getD i (0, 0)).1) = offList E n i := by
  have hu := tail_lt hE hi
  refine List.ext_getElem (by simp [offList]) fun j h _ => ?_
  simp only [List.length_set, length_offList] at h
  simp only [offList, List.getElem_set, List.getElem_map, List.getElem_range]
  by_cases hj : (E.getD i (0, 0)).1 = j
  · subst hj; simp only [hu, ↓reduceIte]
  · simp only [hj, ↓reduceIte, cnt_succ hi, Nat.add_zero]

/-! ### Filling the neighbours -/

open Classical in
/-- The neighbour array while the edges `i, …, m - 1` are put in place: the places that hold an
edge already placed hold its end; the others hold `0`. -/
noncomputable def nbrList (E : List (ℕ × ℕ)) (n i : ℕ) : List ℕ :=
  (List.range E.length).map fun q =>
    if ∃ u < n, start (adjOf E) u + cnt E i u ≤ q ∧ q < start (adjOf E) (u + 1) then
      (targets n (adjOf E)).getD q 0 else 0

theorem length_nbrList (E : List (ℕ × ℕ)) (n i : ℕ) : (nbrList E n i).length = E.length := by
  simp [nbrList]

/-- Before any edge is placed, the neighbours are all `0`. -/
theorem nbrList_self (E : List (ℕ × ℕ)) (n : ℕ) :
    nbrList E n E.length = List.replicate E.length 0 := by
  refine List.ext_getElem (by simp [nbrList]) fun q h _ => ?_
  simp only [nbrList, List.getElem_map, List.getElem_range, List.getElem_replicate]
  refine ite_neg' ?_
  rintro ⟨u, -, h₁, h₂⟩
  rw [start_succ, length_adjOf] at h₂
  wr_omega

/-- Every place below `start n` is in the block of some vertex. -/
theorem exists_block {G : ℕ → List ℕ} {n q : ℕ} (hq : q < start G n) :
    ∃ u < n, start G u ≤ q ∧ q < start G (u + 1) := by
  induction n with
  | zero => simp [start] at hq
  | succ n ih =>
    by_cases h : q < start G n
    · obtain ⟨u, hu, h₁, h₂⟩ := ih h
      exact ⟨u, by wr_omega, h₁, h₂⟩
    · exact ⟨n, by wr_omega, by wr_omega, hq⟩

/-- With all edges placed, the neighbours are those of the graph. -/
theorem nbrList_zero {E : List (ℕ × ℕ)} {n : ℕ} (hE : ∀ x ∈ E, x.1 < n) :
    nbrList E n 0 = targets n (adjOf E) := by
  have hlen : (targets n (adjOf E)).length = E.length := by
    rw [length_targets, start_adjOf_eq hE]
  refine List.ext_getElem (by simp [nbrList, hlen]) fun q h h' => ?_
  simp only [length_nbrList] at h
  simp only [nbrList, List.getElem_map, List.getElem_range, cnt_zero, Nat.add_zero]
  rw [ite_pos' (exists_block (by rw [start_adjOf_eq hE]; exact h)),
    List.getD_eq_getElem _ _ h']

/-- **Putting edge `i` in place**: its end goes to the place `start u + cnt E i u`. -/
theorem nbrList_set {E : List (ℕ × ℕ)} {n i : ℕ} (hE : ∀ x ∈ E, x.1 < n) (hi : i < E.length) :
    (nbrList E n (i + 1)).set
      (start (adjOf E) (E.getD i (0, 0)).1 + cnt E i (E.getD i (0, 0)).1) (E.getD i (0, 0)).2 =
      nbrList E n i := by
  have hu := tail_lt hE hi
  obtain ⟨hr, hv⟩ := adjOf_getD_cnt hi
  generalize hx : E.getD i (0, 0) = x at hu hr hv
  have hcnt : ∀ z, cnt E (i + 1) z = cnt E i z + if x.1 = z then 1 else 0 := by
    intro z; rw [cnt_succ hi, hx]
  refine List.ext_getElem (by simp [nbrList]) fun q h _ => ?_
  simp only [List.length_set, length_nbrList] at h
  simp only [nbrList, List.getElem_set, List.getElem_map, List.getElem_range]
  by_cases hq : start (adjOf E) x.1 + cnt E i x.1 = q
  · subst hq
    rw [ite_pos' rfl, ite_pos' ⟨x.1, hu, le_rfl, by rw [start_succ]; wr_omega⟩, targets_getD hu hr, hv]
  · rw [ite_neg' hq]
    have hiff : (∃ u < n, start (adjOf E) u + cnt E (i + 1) u ≤ q ∧ q < start (adjOf E) (u + 1)) ↔
        (∃ u < n, start (adjOf E) u + cnt E i u ≤ q ∧ q < start (adjOf E) (u + 1)) := by
      constructor
      · rintro ⟨u, hun, h₁, h₂⟩
        refine ⟨u, hun, ?_, h₂⟩
        have := hcnt u; split_ifs at this <;> wr_omega
      · rintro ⟨u, hun, h₁, h₂⟩
        refine ⟨u, hun, ?_, h₂⟩
        have := hcnt u
        split_ifs at this with hxu
        · subst hxu; wr_omega
        · wr_omega
    simp only [hiff]

wram_def adjFill (e, m, h, b) {
  j := m
  while j {
    j := j - 1
    u := mem[e + j + j]
    q := mem[h + u] - 1
    mem[h + u] := q
    mem[b + q] := mem[e + j + j + 1]
  }
  return 0
}

/-- Put each of the `m` edges at `e` in place, from the last to the first, with the offsets at
`h` (after the prefix sums) and `m` zero cells at `b`. -/
def adjFillSpec : Spec (ℕ × List (ℕ × ℕ)) where
  pre := fun (n, E) args => ⨆ (e : ℕ) (h : ℕ) (b : ℕ), ⌜args = [e, E.length, h, b] ∧
    ∀ x ∈ E, x.1 < n⌝ * Assn.list e (edgeCells E) * Assn.list h (offList E n E.length) *
      Assn.list b (List.replicate E.length 0)
  post := fun (n, E) args v => ⨆ (e : ℕ) (h : ℕ) (b : ℕ), ⌜args = [e, E.length, h, b] ∧ v = 0⌝ *
    Assn.list e (edgeCells E) * Assn.list h (offsets n (adjOf E)) *
      Assn.list b (targets n (adjOf E))

theorem adjFill_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some adjFill) :
    Meets w p f (adjFillSpec.withCost fun x _ => 60 * x.2.length + 20) := by
  sep_enter ⟨n, E⟩
  sep_apply (congrArg (Assn.list b) (nbrList_self E n)).symm
  have hl := length_edgeCells E
  sep_run
  sep_while (fun (q : ℕ × ℕ × ℕ) => (⟨[e, E.length, h, b, q.1, q.2.1, q.2.2], q.1 ≤ E.length,
      50 * q.1 + 10, [Assn.list e (edgeCells E), Assn.list h (offList E n q.1),
        Assn.list b (nbrList E n q.1)]⟩ : SInv))
    (fun q => q.1) from (E.length, 0, 0) with ⟨j, u, q⟩
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by wr_omega⟩
    have hi : i < E.length := by wr_omega
    have hu := tail_lt h_1 hi
    have hU : (edgeCells E)[i + i]'(by wr_omega) = (E.getD i (0, 0)).1 := edgeCells_getElem_fst hi _
    have hV : (edgeCells E)[i + i + 1]'(by wr_omega) = (E.getD i (0, 0)).2 :=
      edgeCells_getElem_snd hi _
    have hlo := length_offList E n (i + 1)
    have hln := length_nbrList E n (i + 1)
    have hU' : (edgeCells E)[i + i]'(by wr_omega) < n := hU ▸ hu
    have hO : (offList E n (i + 1))[(edgeCells E)[i + i]'(by wr_omega)]'(by wr_omega) =
        start (adjOf E) (E.getD i (0, 0)).1 + cnt E i (E.getD i (0, 0)).1 + 1 := by
      rw [offList_getElem hU', hU, cnt_succ hi, ite_pos' rfl, Nat.add_assoc]
    have hQ : start (adjOf E) (E.getD i (0, 0)).1 + cnt E i (E.getD i (0, 0)).1 < E.length := by
      have h₁ := (adjOf_getD_cnt hi).1
      have h₂ := start_mono (adjOf E) (show (E.getD i (0, 0)).1 + 1 ≤ n by wr_omega)
      rw [start_succ, start_adjOf_eq h_1] at h₂
      wr_omega
    sep_step
    sep_step
    subst u_1
    sep_run
    · rw [hq_1, hO, hU, Nat.add_sub_cancel]; exact offList_set h_1 hi
    · rw [hq_1, hO, Nat.add_sub_cancel, hV]; exact nbrList_set h_1 hi
  · sep_run
    · exact offList_zero h_1
    · exact nbrList_zero h_1

/-! ### Building the arrays -/

/-- Fresh cells, split in two blocks. -/
theorem list_replicate_split (a k l : ℕ) :
    Assn.list a (List.replicate (k + l) 0) =
      Assn.list a (List.replicate k 0) * Assn.list (a + k) (List.replicate l 0) := by
  rw [List.replicate_add, Assn.list_append, List.length_replicate]

theorem adj_eq (o b n : ℕ) (G : ℕ → List ℕ) :
    Assn.list o (offsets n G) * Assn.list b (targets n G) = Assn.adj o b n G := rfl

wram_def adjBuild (cntP preP fillP : ℕ) (e, n, m, h) {
  x := cntP(e, m, h)
  x := preP(h, n + 1)
  x := fillP(e, m, h, h + n + 1)
  return h + n + 1 + m
}

/-- The adjacency arrays of the graph of the `m` edges at `e`, in `n + 1 + m` cells taken from the
tank at `h`: the offsets at `h` and the neighbours at `h + n + 1`. The new heap pointer is
returned. Every tail must be a vertex. -/
def adjBuildSpec (w : ℕ) : Spec (ℕ × List (ℕ × ℕ) × ℕ) where
  pre := fun (n, E, r) args => ⨆ (e : ℕ) (h : ℕ), ⌜args = [e, n, E.length, h] ∧
    (∀ x ∈ E, x.1 < n) ∧ h + n + 1 + E.length < 2 ^ w⌝ *
      Assn.list e (edgeCells E) * Assn.tank h (n + 1 + E.length + r)
  post := fun (n, E, r) args v => ⨆ (e : ℕ) (h : ℕ), ⌜args = [e, n, E.length, h] ∧
    v = h + n + 1 + E.length⌝ * Assn.list e (edgeCells E) * Assn.adj h (h + n + 1) n (adjOf E) *
      Assn.tank (h + (n + 1 + E.length)) r

/-- The cost of `adjBuild`. -/
def adjBuildCost (n m : ℕ) : ℕ := 94 * m + 30 * n + 120

theorem adjBuild_meets {w : ℕ} {p : Program} {f cntP preP fillP : ℕ}
    (hp : p.procs[f]? = some (adjBuild cntP preP fillP))
    (hc : Meets w p cntP (adjCountSpec.withCost fun x _ => 34 * x.2.length + 13))
    (hpre : Meets w p preP ((prefixSumsSpec w).withCost fun xs _ => 22 * xs.length + 15))
    (hfill : Meets w p fillP (adjFillSpec.withCost fun x _ => 60 * x.2.length + 20)) :
    Meets w p f ((adjBuildSpec w).withCost fun x _ => adjBuildCost x.1 x.2.1.length) := by
  sep_enter ⟨n, E, r⟩
  sep_apply Assn.tank_take h (n + 1 + E.length) r
  sep_apply list_replicate_split h (n + 1) E.length
  have hcl := length_countList E n E.length
  have hs := sum_countList h_1
  sep_step
  sep_step
  rw [prefixSumList_countList h_1]
  sep_step
  sep_run
  rw [← adj_eq]
  sep_entail
  rw [hcl, adjBuildCost]; push_cast; wr_omega

/-! ### Costs in `O` form -/

section CostO

variable {w : ℕ} {p : Program} {f : ℕ}

theorem adjCount_meetsO (hw : 1 < 2 ^ w) (hp : p.procs[f]? = some adjCount) :
    MeetsO w p f adjCountSpec fun x _ => x.2.length + 1 :=
  MeetsO.of_meets (adjCount_meets hw hp) ⟨34, fun _ => by dsimp only; wr_omega⟩

theorem adjFill_meetsO (hw : 1 < 2 ^ w) (hp : p.procs[f]? = some adjFill) :
    MeetsO w p f adjFillSpec fun x _ => x.2.length + 1 :=
  MeetsO.of_meets (adjFill_meets hw hp) ⟨60, fun _ => by dsimp only; wr_omega⟩

/-- The build takes `O(n + m)` steps. -/
theorem adjBuild_meetsO {cntP preP fillP : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some (adjBuild cntP preP fillP))
    (hc : p.procs[cntP]? = some adjCount) (hpre : p.procs[preP]? = some prefixSums)
    (hfill : p.procs[fillP]? = some adjFill) :
    MeetsO w p f (adjBuildSpec w) fun x _ => x.1 + x.2.1.length + 1 :=
  MeetsO.of_meets (adjBuild_meets hp (adjCount_meets hw hc) (prefixSums_meets hpre)
    (adjFill_meets hw hfill)) ⟨120, fun _ => by simp only [adjBuildCost]; wr_omega⟩

end CostO

/-! ### The module -/

/-- The procedures that build adjacency arrays, by name. `adjBuild` calls the other two, and
`prefixSums` of `arrayMod` (`WordRAM/Std/Array.lean`). -/
def adjMod : Module String := ⟨[("adjCount", fun _ => adjCount), ("adjFill", fun _ => adjFill),
  ("adjBuild", fun idx => adjBuild (idx "adjCount") (idx "prefixSums") (idx "adjFill"))]⟩

/-- In every program that places `adjMod` and `arrayMod`, the build takes `O(n + m)` steps,
and so do its two parts of this module. -/
theorem adjMod_meets {w : ℕ} {p : Program} {idx : String → ℕ} (hw : 1 < 2 ^ w)
    (hp : adjMod.Placed p idx) (ha : arrayMod.Placed p idx) :
    MeetsO w p (idx "adjCount") adjCountSpec (fun x _ => x.2.length + 1) ∧
    MeetsO w p (idx "adjFill") adjFillSpec (fun x _ => x.2.length + 1) ∧
    MeetsO w p (idx "adjBuild") (adjBuildSpec w) (fun x _ => x.1 + x.2.1.length + 1) := by
  have hc := hp.get (n := "adjCount") (b := fun _ => adjCount) (by simp [adjMod])
  have hpre := arrayMod_get ha (n := "prefixSums") (s := prefixSums) (by simp [arrayMod])
  have hfill := hp.get (n := "adjFill") (b := fun _ => adjFill) (by simp [adjMod])
  have hb := hp.get (n := "adjBuild")
    (b := fun idx => adjBuild (idx "adjCount") (idx "prefixSums") (idx "adjFill"))
    (by simp [adjMod])
  exact ⟨adjCount_meetsO hw hc, adjFill_meetsO hw hfill,
    adjBuild_meetsO hw hb hc hpre hfill⟩

end WordRAM.Std
