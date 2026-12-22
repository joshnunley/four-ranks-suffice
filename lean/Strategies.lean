import Value

/-! Positivity and optimality identities for the three winning weights x
and the three worst ballot frequencies y. -/
noncomputable section
namespace FourRanks.Core

def x₁ (a b c : ℝ) := a*(1-a)-b*c/2
def x₂ (a b : ℝ) := (a^2-a-b^2+2*b)/2
def x₃ (a c : ℝ) := (2*a^2+a*c-2*a+3*c)/4
def y₁ (a : ℝ) := (1-a)^2/2
def y₂ (a c : ℝ) := c*(3*a+c+1)/4
def y₃ (a b c : ℝ) := a*b-c^2/4

variable {a b c : ℝ}

theorem abc_pos (t : Triangle a b c) : 0 < a ∧ 0 < b ∧ 0 < c := by
  refine ⟨?_,?_,?_⟩ <;> linarith [t.low,t.ab,t.bc]

theorem x_positive (t : Triangle a b c) :
    0 < x₁ a b c ∧ 0 < x₂ a b ∧ 0 < x₃ a c := by
  obtain ⟨ha,hb,hc⟩ := abc_pos t
  have h₁ : 0 < x₁ a b c := by
    unfold x₁
    rw [show 1-a = b+c by linarith [t.total]]
    nlinarith [mul_le_mul_of_nonneg_right t.ab hc.le, mul_pos ha hb, mul_pos hb hc]
  have h₃ : 0 < x₃ a c := by
    unfold x₃
    nlinarith [t.low, sq_nonneg (2*a-1), mul_pos ha hc]
  have h₂ : x₂ a b * c - x₃ a c * b = (b-c)*x₁ a b c/2 := by
    rw [show c = 1-a-b by linarith [t.total]]
    unfold x₁ x₂ x₃; ring
  have h : 0 < x₂ a b * c := by
    linarith [mul_nonneg (sub_nonneg.mpr t.bc) h₁.le,mul_pos h₃ hb]
  exact ⟨h₁,pos_of_mul_pos_left h hc.le,h₃⟩

theorem y_positive (t : Triangle a b c) :
    0 < y₁ a ∧ 0 < y₂ a c ∧ 0 < y₃ a b c := by
  obtain ⟨ha,hb,hc⟩ := abc_pos t
  have h : 0 < 1-a := by linarith [t.total]
  refine ⟨?_,?_,?_⟩
  · unfold y₁; positivity
  · unfold y₂; positivity
  · unfold y₃
    nlinarith [mul_le_mul (le_trans t.bc t.ab) t.bc hc.le ha.le, mul_pos hc hc]

theorem ratios (t : Triangle a b c) :
    a*x₂ a b ≤ b*x₁ a b c ∧ a*x₃ a c ≤ c*x₁ a b c ∧ b*x₃ a c ≤ c*x₂ a b := by
  obtain ⟨ha,hb,hc⟩ := abc_pos t
  obtain ⟨h₁,_,_⟩ := x_positive t
  have m : 0 ≤ (a+b)*c-a*b := by
    nlinarith [sq_nonneg (a-b), mul_nonneg (add_pos ha hb).le
      (show 0 ≤ 4*c-(a+b) by linarith [t.total,t.low])]
  have l : b*x₁ a b c - a*x₂ a b = (a-b)*((a+b)*c-a*b)/2 := by
    rw [show c = 1-a-b by linarith [t.total]]
    unfold x₁ x₂; ring
  have r : c*x₂ a b - b*x₃ a c = (b-c)*x₁ a b c/2 := by
    rw [show c = 1-a-b by linarith [t.total]]
    unfold x₁ x₂ x₃; ring
  have hL : a*x₂ a b ≤ b*x₁ a b c := by
    linarith [mul_nonneg (sub_nonneg.mpr t.ab) m]
  have hR : b*x₃ a c ≤ c*x₂ a b := by
    linarith [mul_nonneg (sub_nonneg.mpr t.bc) h₁.le]
  refine ⟨hL, ?_, hR⟩
  apply le_of_mul_le_mul_left _ hb
  linarith only [mul_le_mul_of_nonneg_left hL hc.le,mul_le_mul_of_nonneg_left hR ha.le]

theorem identities (t : Triangle a b c) :
    x₁ a b c + x₂ a b + x₃ a c = Z a b ∧
    y₁ a + y₂ a c + y₃ a b c = Z a b ∧
    (a+c/2)*x₂ a b + a*x₃ a c = D a b c ∧
    (b+c/2)*x₁ a b c + b*x₃ a c = D a b c ∧
    (c+b/2)*x₁ a b c + c*x₂ a b = D a b c ∧
    (b+c/2)*y₂ a c + (c+b/2)*y₃ a b c = D a b c ∧
    (a+c/2)*y₁ a + c*y₃ a b c = D a b c ∧
    a*y₁ a + b*y₂ a c = D a b c := by
  rw [show c = 1-a-b by linarith [t.total]]
  unfold x₁ x₂ x₃ y₁ y₂ y₃ Z D
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> ring

#print axioms x_positive
#print axioms y_positive
#print axioms ratios
#print axioms identities
end FourRanks.Core
