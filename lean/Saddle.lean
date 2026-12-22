import Orders
/-! The six-row upper bound and a matching distribution on the first
three rows. The lower bound exhibits compatible utility profiles. -/
noncomputable section
namespace FourRanks.Core
open Finset

variable {a b c : ℝ}

set_option maxHeartbeats 800000 in
theorem six (t : Triangle a b c) (i : Fin 6) :
    row (K a b c) i (win a b c) ≤ D a b c / Z a b := by
  obtain ⟨_,_,h1,h2,h3,_⟩ := identities t
  obtain ⟨h4,h5,h6⟩ := ratios t
  have hz := z_pos t
  fin_cases i <;> simp [row,Fin.sum_univ_succ,K,win,vec,vec6] <;> field_simp <;>
    linarith only [h1,h2,h3,h4,h5,h6]

theorem all_orders (t : Triangle a b c) (r : Fin 3 → ℕ)
    (h : ∀ i, 1 ≤ r i ∧ r i ≤ 3) (hi : Function.Injective r) :
    form (entry r) (vec a b c) (win a b c) ≤ D a b c / Z a b := by
  obtain ⟨i,rfl⟩ := complete_orders r h hi
  rw [← ballot_row orders,ballot_matrix]
  exact six t i

set_option maxHeartbeats 600000 in
theorem equal_columns (t : Triangle a b c) (j : Fin 3) :
    ∑ i, freq a b c i * K a b c i j = D a b c / Z a b := by
  obtain ⟨_,_,_,_,_,h1,h2,h3⟩ := identities t
  have hz := z_pos t
  fin_cases j <;> simp [freq,K,Fin.sum_univ_succ,vec,vec6] <;> field_simp <;>
    linarith only [h1,h2,h3]

theorem cost (t : Triangle a b c) {p : Fin 3 → ℝ} (hp : lottery p) :
    form (matrix orders (freq a b c)) (vec a b c) p = D a b c / Z a b := by
  rw [payoff_switch, ballot_matrix]
  unfold form
  rw [sum_comm]
  calc
    _ = ∑ j, p j * (D a b c / Z a b) := by
      refine sum_congr rfl fun j _ => ?_
      rw [← equal_columns t j,mul_sum]
      refine sum_congr rfl fun i _ => ?_
      ring
    _ = _ := by rw [← sum_mul,hp.2,one_mul]

theorem lower (t : Triangle a b c) {p : Fin 3 → ℝ} (hp : lottery p) :
    ∃ i u, (∀ j, admissible (orders j) (u j)) ∧
      D a b c / Z a b ≤ regret (freq a b c) p u i := by
  obtain ⟨i,h⟩ := some_row (matrix orders (freq a b c)) (vec a b c) p (lotteries t).1
  rw [cost t hp] at h
  refine ⟨i,fun j => level (orders j) i,fun j => level_ok _ _,?_⟩
  rw [regret_eq orders _ hp]
  exact h

theorem sharp_witness :
    ∃ w, Sharp w ∧ ∃ v, lottery v ∧ ∀ p, lottery p →
      ∃ i u, (∀ j, admissible (orders j) (u j)) ∧
        w ≤ regret v p u i := by
  obtain ⟨w,hw,a,b,c,t,h,_⟩ := sharp_maximum
  refine ⟨w,hw,freq a b c,(lotteries t).2.2,fun p hp => ?_⟩
  rw [← h]
  exact lower t hp

#print axioms all_orders
#print axioms equal_columns
#print axioms cost
#print axioms sharp_witness
end FourRanks.Core
