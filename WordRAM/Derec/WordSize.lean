module

public import WordRAM.Space

/-!
# The linear word size

The facts about `linearWordSize` that proofs use: one more unit of the constant is one more bit
(`linearWordSize_succ`), the cells reached are at most `2 ^ (c + 1) * N`
(`two_pow_linearWordSize_le`), and the input fits in words (`length_lt_two_pow_linearWordSize`,
`lt_two_pow_linearWordSize_of_mem`).
-/

@[expose] public section

namespace WordRAM

/-- One more unit of the constant is one more bit. -/
theorem linearWordSize_succ (c : ℕ) (input : List ℕ) :
    linearWordSize (c + 1) input = linearWordSize c input + 1 := by
  unfold linearWordSize
  omega

/-- The word size is more than the constant. -/
theorem lt_linearWordSize (c : ℕ) (input : List ℕ) : c < linearWordSize c input := by
  unfold linearWordSize
  omega

/-- **Linear memory.** A run at word size `linearWordSize c input` reaches at most
`2 ^ (c + 1) * (len + max + 2)` cells. -/
theorem two_pow_linearWordSize_le (c : ℕ) (input : List ℕ) :
    2 ^ linearWordSize c input ≤ 2 ^ (c + 1) * (input.length + input.foldr max 0 + 2) := by
  unfold linearWordSize
  rw [show Nat.log 2 (input.length + input.foldr max 0 + 2) + 1 + c =
      Nat.log 2 (input.length + input.foldr max 0 + 2) + (c + 1) by omega, pow_add, mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (by omega))

/-- The size `len + max + 2` of the input fits in a word. -/
theorem lt_two_pow_linearWordSize (c : ℕ) (input : List ℕ) :
    input.length + input.foldr max 0 + 2 < 2 ^ linearWordSize c input := by
  unfold linearWordSize
  have hm : input.length + input.foldr max 0 + 2 <
      2 ^ (Nat.log 2 (input.length + input.foldr max 0 + 2) + 1) :=
    Nat.lt_pow_succ_log_self one_lt_two _
  exact lt_of_lt_of_le hm (Nat.pow_le_pow_right (by norm_num) (by omega))

/-- The length of the input fits in a word. -/
theorem length_lt_two_pow_linearWordSize (c : ℕ) (input : List ℕ) :
    input.length < 2 ^ linearWordSize c input := by
  have := lt_two_pow_linearWordSize c input
  omega

/-- Every number of the input fits in a word. -/
theorem lt_two_pow_linearWordSize_of_mem (c : ℕ) {input : List ℕ} {x : ℕ} (hx : x ∈ input) :
    x < 2 ^ linearWordSize c input := by
  have hmax : x ≤ input.foldr max 0 := by
    induction input with
    | nil => simp at hx
    | cons y ys ih =>
      simp only [List.mem_cons] at hx
      simp only [List.foldr_cons]
      rcases hx with rfl | hx
      · exact le_max_left _ _
      · exact le_trans (ih hx) (le_max_right _ _)
  have := lt_two_pow_linearWordSize c input
  omega

end WordRAM
