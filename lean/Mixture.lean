import Execute

/-! Relating the triple mean to the *actual* rival and winner mixtures. -/
open Finset
noncomputable section
namespace FourRanks
variable {A R C : Type} [Fintype A] [Fintype R] [Fintype C]

def form (K : R → C → ℝ) (x : R → ℝ) (y : C → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * y j * K i j

theorem form_left (K : R → C → ℝ) (x : A → R → ℝ) (y : C → ℝ) (t : A → ℝ) :
    form K (fun i => ∑ a, t a * x a i) y = ∑ a, t a * form K (x a) y := by
  unfold form
  simp only [sum_mul, mul_sum]
  rw [sum_comm (f := fun a i => ∑ j, t a * (x a i * y j * K i j))]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp only [mul_assoc]

theorem form_right (K : R → C → ℝ) (x : R → ℝ) (y : A → C → ℝ) (t : A → ℝ) :
    form K x (fun j => ∑ a, t a * y a j) = ∑ a, t a * form K x (y a) := by
  unfold form
  simp only [mul_sum, sum_mul]
  rw [sum_comm (f := fun a i => ∑ j, t a * (x i * y a j * K i j))]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp only [mul_assoc, mul_left_comm]

namespace Cells
variable (D : Cells A R C)

def rivals (t : A → ℝ) (i : R) : ℝ := ∑ a, t a * D.Q a i
def wins (t : A → ℝ) (j : C) : ℝ := ∑ b, t b * ∑ c, t c * D.w b c j

theorem contract (t : A → ℝ) (K : R → C → ℝ) :
    form K (D.rivals t) (D.wins t) =
      avg3 t (fun a b c => form K (fun i => D.Q a i) (fun j => D.w b c j)) := by
  unfold rivals wins
  rw [form_left K (fun a i => (D.Q a i : ℝ))]
  unfold avg3
  refine sum_congr rfl fun a _ => ?_
  rw [form_right K _ (fun b j => ∑ c, t c * (D.w b c j : ℝ)), mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [form_right K _ (fun c j => (D.w b c j : ℝ))]
  simp only [mul_sum, mul_assoc]

theorem total_mass (t : A → ℝ) :
    (∑ i, D.rivals t i) * (∑ j, D.wins t j) = avg3 t (realTerm D.mass) := by
  have hc := D.contract t (fun _ _ => 1)
  simp only [form, mul_one, ← mul_sum, ← sum_mul] at hc
  rw [hc]
  simp only [avg3, mass, realTerm, Nat.cast_mul, Nat.cast_sum]

theorem total_loss (t : A → ℝ) :
    form (fun i j => D.price i j) (D.rivals t) (D.wins t) =
      avg3 t (realTerm D.loss) := by
  rw [D.contract]
  simp only [avg3, form, realTerm, loss, Nat.cast_sum, Nat.cast_mul]

theorem form_normalize (K : R → C → ℝ) (x : R → ℝ) (y : C → ℝ) (p q d : ℝ) :
    form (fun i j => K i j / d) (fun i => x i / p) (fun j => y j / q) =
      form K x y / (d * (p * q)) := by
  unfold form
  simp only [sum_div, div_mul_div_comm]
  rw [mul_comm d]

variable {a m n : ℕ}

/-- The payoff is computed on the normalized interpolated weights. The
finite checker is independent of t. Its conclusion holds for *all* mixtures. -/
theorem payoff_from_check (E : Cells (Fin a) (Fin m) (Fin n)) (r : Fin a → ℕ)
    (h : E.check r = true) (t : Fin a → ℝ) (ht : ∀ i, 0 ≤ t i) (hs : ∑ i, t i = 1) :
    form (fun i j => (E.price i j : ℝ) / 12)
        (fun i => E.rivals t i / ∑ u, E.rivals t u)
        (fun j => E.wins t j / ∑ v, E.wins t v) +
      (∑ i, t i * (r i : ℝ)) ^ 2 / (252 * ((∑ u, E.rivals t u) * (∑ v, E.wins t v))) ≤
      2 / 7 := by
  rw [form_normalize (fun i j => (E.price i j : ℝ)) (E.rivals t) (E.wins t),
    E.total_mass, E.total_loss]
  exact E.from_check r h t ht hs

#print axioms total_mass
#print axioms total_loss
#print axioms form_normalize
#print axioms payoff_from_check
end Cells
end FourRanks
