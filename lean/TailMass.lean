import OmittedCases

/-! The suffix R i contains the mass P of all retained omitted
names. Cauchy is proved here by centering at the suffix average. -/
noncomputable section
namespace FourRanks
open Finset
variable {A : Type} {G U : Finset A} {r : A → ℕ} {p : A → ℝ}

def suffix (r : A → ℕ) (G : Finset A) (p : A → ℝ) (P : ℝ) (j : ℕ) :=
  leftMass r G p j + P

theorem suffix_antitone (r : A → ℕ) (G : Finset A) (hp : ∀ i, 0 ≤ p i) (P : ℝ) :
    Antitone (suffix r G p P) := by
  intro i j hij
  unfold suffix leftMass
  refine add_le_add ?_ le_rfl
  refine sum_le_sum fun a _ => ?_
  split_ifs <;> first | exact le_rfl | exact hp _ | omega

theorem suffix_collapse (hr : Set.InjOn r ↑G) (p : A → ℝ) (P : ℝ) :
    (∑ i ∈ G, (p i + 3/25) * (suffix r G p P (height r G i+1) /
         ((height r G i:ℝ)+1))) = numFull (suffix r G p P) G.card := by
  unfold numFull
  rw [← height_image G hr,sum_image (height_inj G hr)]
  apply sum_congr rfl
  intro i hi
  unfold suffix
  rw [add_sub_add_right_eq_sub,left_step hr p hi,mul_div_assoc]

theorem omitted_sum (U : Finset A) (p : A → ℝ) (hu : 0 < U.card)
    {P : ℝ} (he : ∑ i ∈ U, p i = P) :
    (∑ i ∈ U, (p i+3/25)*((P-p i)/5)) ≤ omitted U.card P := by
  have hk : (0:ℝ) < U.card := by exact_mod_cast hu
  have hv : 0 ≤ ∑ i ∈ U, (p i ^ 2 - 2*(P/(U.card:ℝ))*p i + (P/(U.card:ℝ))^2) := by
    apply sum_nonneg
    intro i _
    linarith only [sq_nonneg (p i-P/(U.card:ℝ))]
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,he,sum_const,nsmul_eq_mul] at hv
  have hw : P^2/(U.card:ℝ) ≤ ∑ i ∈ U, p i^2 := by
    field_simp at hv ⊢
    linarith only [hv]
  have h (x : ℝ) : (x+3/25)*((P-x)/5) =
      ((P-3/25)*x - x^2 + 3/25*P)/5 := by ring
  simp_rw [h]
  rw [← sum_div,sum_add_distrib,sum_sub_distrib,← mul_sum,he,sum_const,nsmul_eq_mul]
  unfold omitted
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [one_div]
  simp only [div_eq_mul_inv] at hw
  linarith only [hw]

#print axioms suffix_antitone
#print axioms suffix_collapse
#print axioms omitted_sum
end FourRanks
