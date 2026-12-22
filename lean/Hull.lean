import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Four Ranks, Appendix D. Integer Bernstein tests on a fixed hull and
prefix. M and L are the mass and the rank-weighted loss of ONE ordered
term before the three terms are added. L includes the factor 12.
The certificate clears a single positive denominator for the hull. -/
open Finset
noncomputable section
namespace FourRanks
variable {A : Type} [Fintype A]

def avg3 (t : A → ℝ) (g : A → A → A → ℝ) : ℝ :=
  ∑ a, ∑ d, ∑ f, t a * t d * t f * g a d f

def three (g : A → A → A → ℝ) (a d f : A) : ℝ :=
  g a d f + g d a f + g f a d

theorem sum_three (t : A → ℝ) (g : A → A → A → ℝ) :
    avg3 t (three g) = 3 * avg3 t g := by
  have h₂ : avg3 t (fun a d f => g d a f) = avg3 t g := by
    unfold avg3
    rw [sum_comm]
    simp only [mul_comm]
  have h₃ : avg3 t (fun a d f => g f a d) = avg3 t g := by
    unfold avg3
    conv_lhs =>
      arg 2; ext a
      rw [sum_comm]
    rw [sum_comm]
    simp only [mul_left_comm, mul_comm]
  unfold avg3 at *
  simp only [three, mul_add, sum_add_distrib]
  linarith

/-- For each vertex take r = 1 off Q and r = 0 on Q, or take r identically
zero for the non-strict bound. The unit slack comes from integer arithmetic. -/
theorem hull_bound (t r : A → ℝ) (M L : A → A → A → ℝ)
    (ht : ∀ a, 0 ≤ t a) (hs : ∑ a, t a = 1)
    (cert : ∀ a d f, 7 * three L a d f + r a * r d ≤ 24 * three M a d f) :
    7 * avg3 t L + (∑ a, t a * r a) ^ 2 / 3 ≤ 24 * avg3 t M := by
  have h : avg3 t (fun a d f => 7 * three L a d f + r a * r d) ≤
      avg3 t (fun a d f => 24 * three M a d f) := by
    unfold avg3
    refine sum_le_sum fun a _ => sum_le_sum fun d _ => sum_le_sum fun f _ => ?_
    exact mul_le_mul_of_nonneg_left (cert a d f) (mul_nonneg (mul_nonneg (ht a) (ht d)) (ht f))
  have hm (g : A → A → A → ℝ) (c : ℝ) :
      avg3 t (fun a d f => c * g a d f) = c * avg3 t g := by
    unfold avg3
    simp only [mul_sum, mul_left_comm]
  have ha (g h : A → A → A → ℝ) :
      avg3 t (fun a d f => g a d f + h a d f) = avg3 t g + avg3 t h := by
    simp only [avg3, mul_add, sum_add_distrib]
  have hr : avg3 t (fun a d _ => r a * r d) = (∑ a, t a * r a) ^ 2 := by
    unfold avg3
    simp only [← sum_mul, ← mul_sum, hs, mul_one, sq]
    rw [sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun d _ => by ring
  rw [ha, hm, hr, hm, sum_three, sum_three] at h
  linarith

#print axioms sum_three
#print axioms hull_bound

/-- Convert the checker units to loss per unit mass.
The positivity of the denominator still needs the positive diagonal of w. -/
theorem normalized_bound (t r : A → ℝ) (M L : A → A → A → ℝ)
    (ht : ∀ a, 0 ≤ t a) (hs : ∑ a, t a = 1)
    (cert : ∀ a d f, 7 * three L a d f + r a * r d ≤ 24 * three M a d f)
    (hM : 0 < avg3 t M) :
    avg3 t L / (12 * avg3 t M) + (∑ a, t a * r a) ^ 2 / (252 * avg3 t M)
      ≤ 2 / 7 := by
  have h := hull_bound t r M L ht hs cert
  field_simp
  linarith

#print axioms normalized_bound
end FourRanks
