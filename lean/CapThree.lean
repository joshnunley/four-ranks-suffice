import Loss

/-! Three candidates whose pairwise regrets sum to at most one. If a lottery
gives one of them more than 0.73, another lottery does not and is nearly as
good: no regret goes above the old maximum or 0.27. -/
noncomputable section
namespace FourRanks.Solve
variable {b₁₂ b₁₃ b₂₁ b₂₃ b₃₁ b₃₂ U : ℝ}

/-- The cap when the first candidate is the likely one. -/
theorem cap_first (h₁ : b₁₂ ≤ 1) (h₂ : b₁₃ ≤ 1) (n₂₁ : 0 ≤ b₂₁) (n₂₃ : 0 ≤ b₂₃) (n₃₁ : 0 ≤ b₃₁)
    (n₃₂ : 0 ≤ b₃₂) (pair : b₂₃ + b₃₂ ≤ 1) (hU : 27/100 ≤ U) {p₁ p₂ p₃ : ℝ} (big : 73/100 ≤ p₁)
    (n₂ : 0 ≤ p₂) (n₃ : 0 ≤ p₃) (sum : p₁ + p₂ + p₃ = 1) (r₂ : b₂₁ * p₁ + b₂₃ * p₃ ≤ U)
    (r₃ : b₃₁ * p₁ + b₃₂ * p₂ ≤ U) : ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ x + y = 27/100 ∧
      b₁₂ * x + b₁₃ * y ≤ U ∧ b₂₁ * (73/100) + b₂₃ * y ≤ U ∧ b₃₁ * (73/100) + b₃₂ * x ≤ U := by
  have s₂ : b₂₁ * (73/100) ≤ U := by nlinarith [mul_nonneg n₂₃ n₃]
  have s₃ : b₃₁ * (73/100) ≤ U := by nlinarith [mul_nonneg n₃₂ n₂]
  have first {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x + y = 27/100) : b₁₂ * x + b₁₃ * y ≤ U := by
    nlinarith [mul_le_of_le_one_left hx h₁,mul_le_of_le_one_left hy h₂]
  by_cases a : b₃₂ * (27/100) ≤ U - b₃₁ * (73/100)
  · exact ⟨27/100,0,by norm_num,le_rfl,by norm_num,first (by norm_num) le_rfl (by norm_num),
      by linarith,by linarith⟩
  have c : 0 < b₃₂ := by
    rcases n₃₂.eq_or_lt with h|h
    · rw [← h] at a; exact absurd (by linarith) a
    · exact h
  -- the gap is linear in the weight of the first candidate, and nonnegative at 0 and p₁
  have e₀ : b₂₃ * b₃₂ ≤ (b₂₃ + b₃₂) * U := by
    nlinarith [sq_nonneg (b₂₃ - b₃₂),mul_nonneg (add_nonneg n₂₃ n₃₂) (sub_nonneg.mpr pair)]
  have e₁ : b₂₃ * b₃₂ * (1 - p₁) ≤ b₂₃ * (U - p₁ * b₃₁) + b₃₂ * (U - p₁ * b₂₁) := by
    have := mul_le_mul_of_nonneg_left r₂ n₃₂
    have := mul_le_mul_of_nonneg_left r₃ n₂₃
    rw [show 1 - p₁ = p₂ + p₃ by linarith]
    linarith
  have key : b₂₃ * b₃₂ * (27/100) ≤ b₂₃ * (U - 73/100 * b₃₁) + b₃₂ * (U - 73/100 * b₂₁) := by
    have p0 : 0 < p₁ := by linarith
    have h : p₁ * (b₂₃ * b₃₂ * (27/100)) ≤
        p₁ * (b₂₃ * (U - 73/100 * b₃₁) + b₃₂ * (U - 73/100 * b₂₁)) := by
      nlinarith [mul_le_mul_of_nonneg_left e₀ (sub_nonneg.mpr big)]
    exact le_of_mul_le_mul_left h p0
  let x := (U - b₃₁ * (73/100)) / b₃₂
  have hx : b₃₂ * x = U - b₃₁ * (73/100) := mul_div_cancel₀ _ c.ne'
  have x0 : 0 ≤ x := div_nonneg (by linarith) c.le
  have x1 : x ≤ 27/100 := by
    rw [div_le_iff₀ c]; linarith
  refine ⟨x,27/100 - x,x0,by linarith,by ring,first x0 (by linarith) (by ring),?_,by linarith⟩
  have h : b₃₂ * (b₂₁ * (73/100) + b₂₃ * (27/100 - x)) ≤ b₃₂ * U := by
    have : b₃₂ * (b₂₃ * (27/100 - x)) = b₂₃ * b₃₂ * (27/100) - b₂₃ * (b₃₂ * x) := by ring
    rw [mul_add,this,hx]
    linarith
  exact le_of_mul_le_mul_left h c

#print axioms cap_first
end FourRanks.Solve
