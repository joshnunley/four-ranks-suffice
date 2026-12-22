import ActiveMass

/-! Full rankings after removing zero terms. R i is the mass left after
i positions, starting at R 0 = 1. The estimate for long lists also
eliminates length five, so only one to four need separate treatment. -/
noncomputable section
namespace FourRanks
open Finset

def numFull (R : ℕ → ℝ) (d : ℕ) :=
  ∑ i ∈ range d, (R i - R (i+1) + 3/25) * R (i+1) / ((i:ℝ)+1)

theorem num_next (R : ℕ → ℝ) (i : ℕ) :
    numFull R (i+1) = numFull R i +
      (R i - R (i+1) + 3/25) * R (i+1) / ((i:ℝ)+1) :=
  sum_range_succ _ _

theorem tail_step {a : ℝ} (ha : 3 ≤ a) (x y : ℝ) :
    (x-y+3/25)*y/a + y^2/(2*(a+1)) ≤ x^2/(2*a) + 6/625 := by
  have hp : 0 < a := by linarith
  have h : 0 ≤ (a+1)*(x-y)^2 + (y-3/25*(a+1))^2 + (3/625)*(a+1)*(a-3) :=
    add_nonneg (by positivity) (mul_nonneg (by positivity) (sub_nonneg.mpr ha))
  field_simp
  linarith only [h]

theorem tail_sum (R : ℕ → ℝ) (h0 : R 0 = 1) (n : ℕ) :
    numFull R (n+2) + (R (n+2))^2/(2*((n:ℝ)+3)) ≤
      683/1625 + (n:ℝ)*(6/625) := by
  induction n with
  | zero =>
    norm_num [numFull,sum_range_succ,h0]
    linarith only [sq_nonneg (R 1-233/325),sq_nonneg (R 2-204/325),
      sq_nonneg ((R 1-233/325)-(R 2-204/325))]
  | succ n ih =>
    have h := tail_step (a:=(n:ℝ)+3) (by simp) (R (n+2)) (R (n+3))
    rw [Nat.succ_add,num_next]
    push_cast
    rw [show (n:ℝ)+2+1 = n+3 by ring,show (n:ℝ)+1+3 = n+3+1 by ring]
    linarith only [ih,h]

theorem long_full (R : ℕ → ℝ) (h0 : R 0 = 1) (n : ℕ) (hz : R (n+5) = 0) :
    numFull R (n+5) < (18/65) * (1 + ((n:ℝ)+5) * (3/25)) := by
  have h := tail_sum R h0 (n+2)
  rw [Nat.cast_add,Nat.cast_ofNat] at h
  rw [num_next,hz,mul_zero,zero_div,add_zero]
  have hp : 0 ≤ R (n+4)^2 / (2*((n:ℝ)+2+3)) := by positivity
  linarith only [h,hp,Nat.cast_nonneg (α:=ℝ) n]

#print axioms tail_step
#print axioms tail_sum
#print axioms long_full
end FourRanks
