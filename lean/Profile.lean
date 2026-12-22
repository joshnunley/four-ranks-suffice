import Game

/-! The profile program from actual utility constraints. The voter weights
can be arbitrary probabilities. Uniform weights recover the empirical mean. -/
open Finset
noncomputable section
namespace FourRanks
variable {A V : Type} [Fintype A] [Fintype V]

variable {B : Type} [Fintype B]

def row (K : A → B → ℝ) (a : A) (p : B → ℝ) := ∑ j, p j * K a j

theorem by_rows (K : A → B → ℝ) (q : A → ℝ) (p : B → ℝ) :
    form K q p = ∑ i, q i * row K i p := by
  simp only [form, row, mul_sum, mul_assoc]

theorem pure_row [DecidableEq A] (K : A → B → ℝ) (p : B → ℝ) (a : A) :
    form K (fun i => if i = a then 1 else 0) p = row K a p := by
  simp [by_rows]

theorem some_row [Nonempty A] (K : A → B → ℝ) (q : A → ℝ) (p : B → ℝ) (hq : lottery q) :
    ∃ i, form K q p ≤ row K i p := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun a => row K a p) univ_nonempty
  refine ⟨i, ?_⟩
  rw [by_rows]
  calc
    _ ≤ ∑ j, q j * row K i p :=
        sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hi _ hj) (hq.1 j)
    _ = _ := by rw [← sum_mul, hq.2, one_mul]

variable [DecidableEq A] (rank : V → A → ℕ) (v : V → ℝ)

def matrix (a j : A) : ℝ := ∑ i, v i * entry (rank i) a j

omit [DecidableEq A] in
def regret (p : A → ℝ) (u : V → A → ℝ) (a : A) := ∑ i, v i * gain p (u i) a

theorem row_average (p : A → ℝ) (a : A) :
    row (matrix rank v) a p = ∑ i, v i * ∑ j, p j * entry (rank i) a j := by
  unfold row matrix
  simp only [mul_sum]
  rw [sum_comm]
  simp only [mul_left_comm]

theorem regret_le {p : A → ℝ} (hp : lottery p) (hv : lottery v)
    (u : V → A → ℝ) (hu : ∀ i, admissible (rank i) (u i)) (a : A) :
    regret v p u a ≤ row (matrix rank v) a p := by
  rw [row_average]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (gain_upper hp (hu i) a) (hv.1 i)

theorem regret_eq {p : A → ℝ} (hp : lottery p) (a : A) :
    regret v p (fun i => level (rank i) a) a = row (matrix rank v) a p := by
  rw [row_average]
  exact sum_congr rfl fun i _ => congrArg (v i * ·) (gain_attain hp (rank i) a)

theorem profile_program [Nonempty A] (hv : lottery v) :
    ∃ p q, lottery p ∧ lottery q ∧
      (∀ q', lottery q' → form (matrix rank v) q' p ≤ form (matrix rank v) q p) ∧
      (∀ p', lottery p' → form (matrix rank v) q p ≤ form (matrix rank v) q p') ∧
      (∀ a u, (∀ i, admissible (rank i) (u i)) →
        regret v p u a ≤ form (matrix rank v) q p) ∧
      (∀ p', lottery p' → ∃ a u, (∀ i, admissible (rank i) (u i)) ∧
        form (matrix rank v) q p ≤ regret v p' u a) := by
  obtain ⟨p,q,hp,hq,h₁,h₂⟩ := finite_game (matrix rank v)
  refine ⟨p,q,hp,hq,h₁,h₂,?_,?_⟩
  · intro a u hu
    refine (regret_le rank v hp hv u hu a).trans ?_
    rw [← pure_row]
    exact h₁ _ (point_ok a)
  · intro p' hp'
    obtain ⟨a,ha⟩ := some_row (matrix rank v) q p' hq
    refine ⟨a, fun i => level (rank i) a, fun i => level_ok (rank i) a, ?_⟩
    rw [regret_eq rank v hp']
    exact (h₂ p' hp').trans ha

#print axioms profile_program
end FourRanks
