module

public import WordRAM.Memory
public import Mathlib.Data.String.Basic

/-!
# Modules and linking

A large algorithm has many procedures, and a body calls the others by index. Indices kept by
hand break as soon as a procedure is added. This file lets a body name the procedures it calls,
and lets a linker choose all indices at once.

* A `Body ι` is a statement that depends on an index function `ι → ℕ`, from names to indices.
  A `Module ι` is a list of named bodies.
* `link ms` puts the bodies of the modules `ms` one after another, and gives each name the
  index of its first place (`linkIndex ms`).
* `Module.Placed m p idx`: program `p` has each body of `m` at the index that `idx` gives to its
  name. A module is proved for every `p` and `idx` with this property, and `link_placed` gives
  it for the linked program, when the names are distinct. So no proof about one procedure
  unfolds the whole linked program. Distinct names are checked once, by `nodup_of_check`, a
  sorting check that the kernel runs in `O(n log n)` comparisons.
* `link_hasAt` gives the offset of a whole module in the linked program, from the lengths of
  the modules before it, and `linkIndex_eq` gives the index of each of its names.
* `Program.hasAt_append_left` and `Program.hasAt_append_right`: `Program.HasAt` over `++`.
* `Stmt.NoRand` is decidable (`Stmt.noRand`). `link_isDeterministic`: a linked program of
  bodies without `rand` is deterministic. The tactic `wram_no_rand` proves `Module.NoRand m`
  for bodies with parameters, since the check never looks at expressions or indices.

The names may be of any type with decidable equality. `String` is the easy choice. For a
program of thousands of procedures, numbers are faster in the kernel: the sorting check of
3000 names takes minutes for strings and seconds for numbers.
-/

@[expose] public section

namespace WordRAM

/-! ### `Program.HasAt` over `++` -/

/-- Bodies placed in the first part of a program stay at their indices when more bodies come
after them. -/
theorem Program.hasAt_append_left {l₁ l₂ : List Stmt} {b : ℕ} {bodies : List Stmt}
    (h : Program.HasAt ⟨l₁⟩ b bodies) : Program.HasAt ⟨l₁ ++ l₂⟩ b bodies := by
  intro i hi
  have h' : l₁[b + i]? = some bodies[i] := h i hi
  have hlt : b + i < l₁.length := by
    by_contra hge
    rw [List.getElem?_eq_none (by omega)] at h'
    cases h'
  show (l₁ ++ l₂)[b + i]? = some bodies[i]
  rw [List.getElem?_append_left hlt]
  exact h'

/-- Bodies placed in the second part of a program move by the length of the first part. -/
theorem Program.hasAt_append_right {l₁ l₂ : List Stmt} {b : ℕ} {bodies : List Stmt}
    (h : Program.HasAt ⟨l₂⟩ b bodies) : Program.HasAt ⟨l₁ ++ l₂⟩ (l₁.length + b) bodies := by
  intro i hi
  have h' := h i hi
  simp only at h' ⊢
  rw [Nat.add_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  exact h'

/-- A list of bodies is at index `0` of the program made of it. -/
theorem Program.hasAt_self (l : List Stmt) : Program.HasAt ⟨l⟩ 0 l := by
  intro i hi
  simp [hi]

/-- The middle part of a program made of three parts is at the length of the first part. -/
theorem Program.hasAt_append_mid (l₁ l₂ l₃ : List Stmt) :
    Program.HasAt ⟨l₁ ++ (l₂ ++ l₃)⟩ l₁.length l₂ := by
  simpa using
    Program.hasAt_append_right (l₁ := l₁) (Program.hasAt_append_left (l₂ := l₃)
      (Program.hasAt_self l₂))

/-! ### Modules -/

/-- A procedure body that may name other procedures: given the index of each name, the
statement. A body with number parameters, such as the index of a procedure it calls, is wrapped
as `fun idx => body (idx "name") …`. -/
abbrev Body (ι : Type) := (ι → ℕ) → Stmt

/-- A module: a list of named procedure bodies. -/
structure Module (ι : Type) where
  procs : List (ι × Body ι)

variable {ι : Type}

/-- The names of the procedures of a module, in order. -/
def Module.names (m : Module ι) : List ι := m.procs.map Prod.fst

/-- The bodies of a module, for the index function `idx`. -/
def Module.bodies (m : Module ι) (idx : ι → ℕ) : List Stmt := m.procs.map fun q => q.2 idx

/-- Program `p` has each body of `m`, for the index function `idx`, at the index that `idx`
gives to its name. The correctness theorem of a module assumes this, for any `p` and `idx`. -/
def Module.Placed (m : Module ι) (p : Program) (idx : ι → ℕ) : Prop :=
  ∀ n b, (n, b) ∈ m.procs → p.procs[idx n]? = some (b idx)

/-- The body named `n` is at index `idx n`. -/
theorem Module.Placed.get {m : Module ι} {p : Program} {idx : ι → ℕ}
    (h : m.Placed p idx) {n : ι} {b : Body ι} (hq : (n, b) ∈ m.procs) :
    p.procs[idx n]? = some (b idx) :=
  h n b hq

/-- The named bodies of a list of modules, one module after another. -/
def linkProcs (ms : List (Module ι)) : List (ι × Body ι) := ms.flatMap Module.procs

/-- The names of a list of modules, one module after another. -/
def linkNames (ms : List (Module ι)) : List ι := (linkProcs ms).map Prod.fst

/-- The index of name `n` in the linked program: its first place among all names. A name that
is not there gets the number of procedures, which is not an index. -/
def linkIndex [DecidableEq ι] (ms : List (Module ι)) (n : ι) : ℕ := (linkNames ms).idxOf n

/-- The program made of the modules `ms`, one after another, where each body uses the indices
`linkIndex ms`. The first procedure of the first module is procedure `0`, the entry point. -/
def link [DecidableEq ι] (ms : List (Module ι)) : Program :=
  ⟨(linkProcs ms).map fun q => q.2 (linkIndex ms)⟩

@[simp] theorem linkProcs_nil : linkProcs ([] : List (Module ι)) = [] := rfl

@[simp] theorem linkProcs_cons (m : Module ι) (ms : List (Module ι)) :
    linkProcs (m :: ms) = m.procs ++ linkProcs ms := by
  simp [linkProcs]

theorem linkProcs_append (ms₁ ms₂ : List (Module ι)) :
    linkProcs (ms₁ ++ ms₂) = linkProcs ms₁ ++ linkProcs ms₂ := by
  simp [linkProcs]

@[simp] theorem link_procs_length [DecidableEq ι] (ms : List (Module ι)) :
    (link ms).procs.length = (linkProcs ms).length := by
  simp [link]

/-- If the names are distinct, the linked program has every module's bodies at their
indices. This is the theorem that a module's correctness proof is applied with. -/
theorem link_placed [DecidableEq ι] {ms : List (Module ι)} (hnd : (linkNames ms).Nodup)
    {m : Module ι} (hm : m ∈ ms) : m.Placed (link ms) (linkIndex ms) := by
  intro n b hq
  have hmem : (n, b) ∈ linkProcs ms := List.mem_flatMap.mpr ⟨m, hm, hq⟩
  obtain ⟨j, hj, hjq⟩ := List.getElem_of_mem hmem
  have hjn : (linkNames ms)[j]'(by simpa [linkNames] using hj) = n := by
    simp [linkNames, hjq]
  have hidx : linkIndex ms n = j := by
    unfold linkIndex
    rw [← hjn]
    exact hnd.idxOf_getElem j _
  rw [hidx]
  simp [link, hj, hjq]

/-- The bodies of a module are placed together, at the number of bodies before it. No
condition on the names is needed. -/
theorem link_hasAt [DecidableEq ι] (pre post : List (Module ι)) (m : Module ι) :
    (link (pre ++ m :: post)).HasAt (linkProcs pre).length
      (m.bodies (linkIndex (pre ++ m :: post))) := by
  have h := Program.hasAt_append_mid
    ((linkProcs pre).map fun q => q.2 (linkIndex (pre ++ m :: post)))
    (m.bodies (linkIndex (pre ++ m :: post)))
    ((linkProcs post).map fun q => q.2 (linkIndex (pre ++ m :: post)))
  simpa [link, linkProcs_append, Module.bodies] using h

/-- If the names are distinct, the name at place `i` of a module has the index
`(linkProcs pre).length + i`, where `pre` are the modules before it. -/
theorem linkIndex_eq [DecidableEq ι] {pre post : List (Module ι)} {m : Module ι}
    (hnd : (linkNames (pre ++ m :: post)).Nodup) (i : ℕ) (hi : i < m.procs.length) :
    linkIndex (pre ++ m :: post) (m.procs[i].1) = (linkProcs pre).length + i := by
  have hlen : (linkProcs pre).length + i < (linkNames (pre ++ m :: post)).length := by
    simp [linkNames, linkProcs_append]
    omega
  have hget : (linkNames (pre ++ m :: post))[(linkProcs pre).length + i] = m.procs[i].1 := by
    simp only [linkNames, linkProcs_append, linkProcs_cons, List.getElem_map]
    rw [List.getElem_append_right (by omega)]
    simp only [Nat.add_sub_cancel_left]
    rw [List.getElem_append_left hi]
  unfold linkIndex
  rw [← hget]
  exact hnd.idxOf_getElem _ hlen

/-! ### Checking that names are distinct -/

section Check

variable [LinearOrder ι]

/-- Merge two lists, with `fuel` at least the sum of their lengths. -/
def mergeFuel : ℕ → List ι → List ι → List ι
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | f + 1, x :: xs, y :: ys =>
    if compare x y == .lt then x :: mergeFuel f xs (y :: ys) else y :: mergeFuel f (x :: xs) ys

/-- Merge the lists of a list two by two. -/
def mergePairs : List (List ι) → List (List ι)
  | a :: b :: l => mergeFuel (a.length + b.length) a b :: mergePairs l
  | l => l

/-- Merge the lists of a list two by two, `fuel` times, and join what is left. -/
def mergeAll : ℕ → List (List ι) → List ι
  | 0, l => l.flatten
  | _ + 1, [] => []
  | _ + 1, [a] => a
  | f + 1, l => mergeAll f (mergePairs l)

/-- A merge sort whose recursion is on numbers, so that the kernel can run it. -/
def sortFuel (l : List ι) : List ι := mergeAll 64 (l.map fun x => [x])

/-- Each element is less than the next one. -/
def strictlySorted : List ι → Bool
  | a :: b :: l => (compare a b == .lt) && strictlySorted (b :: l)
  | _ => true

theorem mergeFuel_perm (f : ℕ) (xs ys : List ι) : (mergeFuel f xs ys).Perm (xs ++ ys) := by
  induction f generalizing xs ys with
  | zero => exact List.Perm.refl _
  | succ f ih =>
    match xs, ys with
    | [], ys => exact List.Perm.refl _
    | x :: xs, [] => simp [mergeFuel]
    | x :: xs, y :: ys =>
      unfold mergeFuel
      split_ifs
      · exact (ih xs (y :: ys)).cons x
      · refine ((ih (x :: xs) ys).cons y).trans ?_
        exact List.perm_middle.symm

theorem mergePairs_perm : ∀ l : List (List ι), (mergePairs l).flatten.Perm l.flatten
  | a :: b :: l => by
    simp only [mergePairs, List.flatten_cons, ← List.append_assoc]
    exact (mergeFuel_perm _ a b).append (mergePairs_perm l)
  | [] => List.Perm.refl _
  | [_] => List.Perm.refl _

theorem mergeAll_perm (f : ℕ) (l : List (List ι)) : (mergeAll f l).Perm l.flatten := by
  induction f generalizing l with
  | zero => exact List.Perm.refl _
  | succ f ih =>
    match l with
    | [] => exact List.Perm.refl _
    | [a] => simp [mergeAll]
    | a :: b :: l =>
      simp only [mergeAll]
      exact (ih _).trans (mergePairs_perm _)

theorem sortFuel_perm (l : List ι) : (sortFuel l).Perm l := by
  have h : (l.map fun x => [x]).flatten = l := by
    induction l with
    | nil => rfl
    | cons a l ih => simp only [List.map_cons, List.flatten_cons, ih, List.singleton_append]
  have h' := mergeAll_perm 64 (l.map fun x => [x])
  rw [h] at h'
  exact h'

theorem pairwise_of_strictlySorted : ∀ {l : List ι}, strictlySorted l = true →
    l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: l, h => by
    simp only [strictlySorted, Bool.and_eq_true, beq_iff_eq, compare_lt_iff_lt] at h
    have ih := pairwise_of_strictlySorted h.2
    refine List.Pairwise.cons ?_ ih
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.1
    · exact h.1.trans (List.rel_of_pairwise_cons ih hc)

/-- A list is without repeats if its sorted copy is strictly increasing. The check is a
computation, so `nodup_of_check (by decide)` proves `Nodup` for a list literal. -/
theorem nodup_of_check {l : List ι} (h : strictlySorted (sortFuel l) = true) : l.Nodup := by
  have hs := (pairwise_of_strictlySorted h).imp (fun hab => ne_of_lt hab)
  exact (sortFuel_perm l).nodup_iff.mp hs

end Check

/-! ### Programs without random bits -/

/-- The Boolean check that a statement has no `rand`. -/
def Stmt.noRand : Stmt → Bool
  | .rand _ => false
  | .seq s t => s.noRand && t.noRand
  | .cond _ s t => s.noRand && t.noRand
  | .loop _ b => b.noRand
  | _ => true

theorem Stmt.noRand_iff (s : Stmt) : s.noRand = true ↔ s.NoRand := by
  induction s with
  | seq s t ihs iht => simp [Stmt.noRand, Stmt.NoRand, ihs, iht]
  | cond e s t ihs iht => simp [Stmt.noRand, Stmt.NoRand, ihs, iht]
  | loop e b ih => simp [Stmt.noRand, Stmt.NoRand, ih]
  | rand r => simp [Stmt.noRand, Stmt.NoRand]
  | _ => simp [Stmt.noRand, Stmt.NoRand]

instance : DecidablePred Stmt.NoRand := fun s => decidable_of_iff _ s.noRand_iff

/-- No body of the module has a `rand`, for any index function. -/
def Module.NoRand (m : Module ι) : Prop := ∀ q ∈ m.procs, ∀ idx, (q.2 idx).NoRand

/-- `Module.NoRand` from the Boolean check, for every index function. For bodies whose
parameters appear only in expressions and indices, the check holds by `rfl`. -/
theorem Module.noRand_of_check {m : Module ι}
    (h : ∀ idx, (m.procs.all fun q => (q.2 idx).noRand) = true) : m.NoRand := by
  intro q hq idx
  have h' := List.all_eq_true.mp (h idx) q hq
  exact (Stmt.noRand_iff _).mp (by simpa using h')

/-- A linked program whose modules have no `rand` is deterministic. -/
theorem link_isDeterministic [DecidableEq ι] {ms : List (Module ι)}
    (h : ∀ m ∈ ms, m.NoRand) : (link ms).IsDeterministic := by
  intro s hs
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hs
  obtain ⟨m, hm, hqm⟩ := List.mem_flatMap.mp hq
  exact h m hm q hqm _

/-- Prove `Module.NoRand m`, `Stmt.NoRand s`, or `Program.IsDeterministic (link ms)` (from
`Module.NoRand` facts in the context). Bodies may have parameters, as long as they appear only
in expressions and procedure indices. -/
syntax "wram_no_rand" : tactic
macro_rules
  | `(tactic| wram_no_rand) =>
    `(tactic| first
      | exact Module.noRand_of_check (fun _ => rfl)
      | exact (Stmt.noRand_iff _).mp rfl
      | (apply link_isDeterministic;
         simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
           imp_false, not_false_eq_true, implies_true, and_true];
         (repeat' constructor) <;> first | assumption | exact Module.noRand_of_check (fun _ => rfl))
      | (simp only [Stmt.NoRand, and_true, true_and, not_false_eq_true]; done))

/-- Prove `m ∈ [m₁, …, mₖ]` for module constants, comparing them without unfolding. -/
syntax "wram_module_mem" : tactic
macro_rules
  | `(tactic| wram_module_mem) =>
    `(tactic| repeat (first
      | with_reducible exact List.mem_cons_self
      | with_reducible apply List.mem_cons_of_mem))

end WordRAM
