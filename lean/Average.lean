import Loss

/-! Payoffs of a profile as averages over its ballots, and a bound for the
change when the rival weights move. -/
open Finset
noncomputable section
namespace FourRanks
variable {A V : Type} [Fintype A] [Fintype V]

/-- Total difference of two weight vectors. -/
def dist (q q' : A → ℝ) : ℝ := ∑ x, |q x - q' x|

theorem dist_nonneg (q q' : A → ℝ) : 0 ≤ dist q q' := sum_nonneg fun _ _ => abs_nonneg _

variable [DecidableEq A] {rank : V → A → ℕ} {v : V → ℝ} {q q' p : A → ℝ}

theorem form_average : form (matrix rank v) q p = ∑ i, v i * form (entry (rank i)) q p := by
  rw [payoff_switch,by_rows]
  exact sum_congr rfl fun i _ => by rw [ballot_row]

/-- Payoffs change by at most the total difference of the rival weights. -/
theorem form_near (hv : lottery v) (hp : lottery p) :
    form (matrix rank v) q p ≤ form (matrix rank v) q' p + dist q q' := by
  have e0 (i a j) : 0 ≤ entry (rank i) a j := by unfold entry; split <;> positivity
  have e1 (i a j) : entry (rank i) a j ≤ 1 := by
    unfold entry; split
    · exact zero_le_one
    · exact div_le_one_of_le₀ (by exact_mod_cast card_pos (rank i) a) (Nat.cast_nonneg _)
  have m0 (a j) : 0 ≤ matrix rank v a j := sum_nonneg fun i _ => mul_nonneg (hv.1 i) (e0 i a j)
  have m1 (a j) : matrix rank v a j ≤ 1 :=
    (sum_le_sum fun i _ => mul_le_of_le_one_right (hv.1 i) (e1 i a j)).trans_eq hv.2
  have r0 (a) : 0 ≤ row (matrix rank v) a p := sum_nonneg fun j _ => mul_nonneg (hp.1 j) (m0 a j)
  have r1 (a) : row (matrix rank v) a p ≤ 1 :=
    (sum_le_sum fun j _ => mul_le_of_le_one_right (hp.1 j) (m1 a j)).trans_eq hp.2
  rw [by_rows,by_rows,dist,← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  have h₁ := mul_le_mul_of_nonneg_right (le_abs_self (q a - q' a)) (r0 a)
  have h₂ := mul_le_of_le_one_right (abs_nonneg (q a - q' a)) (r1 a)
  linarith

theorem col_average (q : A → ℝ) (j : A) :
    col (matrix rank v) q j = ∑ i, v i * col (entry (rank i)) q j := by
  simp only [col,matrix,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem entry_nonneg (r : A → ℕ) (a j : A) : 0 ≤ entry r a j := by
  unfold entry; split <;> positivity

theorem entry_le (r : A → ℕ) (a j : A) : entry r a j ≤ 1 := by
  unfold entry; split
  · exact zero_le_one
  · exact div_le_one_of_le₀ (by exact_mod_cast card_pos r a) (Nat.cast_nonneg _)

theorem row_average' (a : A) (p : A → ℝ) :
    row (matrix rank v) a p = ∑ i, v i * row (entry (rank i)) a p := row_average rank v p a

#print axioms form_near
end FourRanks
