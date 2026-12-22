import Root

/-! Completing two squares gives a strict bound off the maximizing
point. First complete the square in v and then use the double root in u. -/
noncomputable section
namespace FourRanks.Core
variable {w : ℝ}

theorem sharp_range (hw : Sharp w) : 2783/10000 ≤ w ∧ w ≤ 28/100 := by
  constructor <;> linarith [hw.low,hw.high]

def remTerm (w x u : ℝ) :=
  8*(u^2+2*u*x+3*x^2)+4*(w+2)*(u+2*x)+(w^2+28*w-24)

theorem quartic_gap (hw : Sharp w) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 34/100) :
    H w u ≤ -10*(u - U w)^2 := by
  obtain ⟨hx,hx'⟩ := u_region hw
  obtain ⟨hw₁,hw₂⟩ := sharp_range hw
  have h0 : 0 ≤ U w := by linarith
  have h1 : 0 ≤ w := by linarith
  have hr : remTerm w (U w) u ≤ -10 := by
    unfold remTerm
    linarith only [hu',hx',hw₂,pow_le_pow_left₀ hu hu' 2,pow_le_pow_left₀ h0 hx' 2,
      pow_le_pow_left₀ h1 hw₂ 2,mul_le_mul hu' hx' h0 (by norm_num),
      mul_le_mul hw₂ hu' hu (by norm_num),mul_le_mul hw₂ hx' h0 (by norm_num)]
  have he : H w u = H w (U w) + slope w (U w)*(u-U w) +
      remTerm w (U w) u * (u-U w)^2 := by unfold H slope remTerm; ring
  rw [he,(tangent hw).1,(tangent hw).2,zero_mul,zero_add,zero_add]
  exact mul_le_mul_of_nonneg_right hr (sq_nonneg _)

def linear (w u : ℝ) := 10*u^2+3*u*w-8*u+9*w-2
def V (w : ℝ) := linear w (U w) / (2*(7-U w))
def score (w u v : ℝ) :=
  7*u^3+(6*w-9)*u^2+(12*w-3)*u+5-18*w+linear w u*v-(7-u)*v^2

def region (u v : ℝ) := 0 ≤ u ∧ 0 ≤ v ∧ u+2*v ≤ 34/100

theorem complete (w u v : ℝ) :
    4*(7-u)*score w u v = 9*H w u - (2*(7-u)*v - linear w u)^2 := by
  unfold score linear H
  ring

theorem v_region (hw : Sharp w) : region (U w) (V w) := by
  obtain ⟨hx,hx'⟩ := u_region hw
  obtain ⟨hw₁,hw₂⟩ := sharp_range hw
  have h0 : 0 ≤ U w := by linarith
  have h1 : 0 ≤ w := by linarith
  have hd : 0 < 2*(7-U w) := by linarith
  have hlo : 0 ≤ linear w (U w) := by
    unfold linear
    linarith [sq_nonneg (U w),mul_nonneg h0 h1]
  have hu : V w ≤ 1/20 := by
    apply (div_le_iff₀ hd).mpr
    unfold linear
    linarith [pow_le_pow_left₀ h0 hx' 2, mul_le_mul hx' hw₂ h1 (by norm_num)]
  exact ⟨h0,div_nonneg hlo hd.le,by linarith⟩

theorem maximum (hw : Sharp w) {u v : ℝ} (h : region u v) :
    score w u v ≤ 0 ∧ (score w u v = 0 ↔ u = U w ∧ v = V w) := by
  obtain ⟨hu,hv,hs⟩ := h
  have hd : 0 < 4*(7-u) := by linarith
  have he := complete w u v
  have hh := quartic_gap hw hu (by linarith)
  have hn := sq_nonneg (2*(7-u)*v-linear w u)
  have hn' := sq_nonneg (u-U w)
  constructor
  · apply nonpos_of_mul_nonpos_right _ hd
    linarith
  constructor
  · intro h
    rw [h,mul_zero] at he
    have hx : u = U w := sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
    have hy : 2*(7-u)*v-linear w u = 0 := sq_eq_zero_iff.mp (by linarith)
    refine ⟨hx,?_⟩
    unfold V
    rw [← hx]
    exact (eq_div_iff (by linarith : 2*(7-u) ≠ 0)).mpr (by linarith)
  · rintro ⟨rfl,rfl⟩
    have hy : 2*(7-U w)*V w = linear w (U w) := by
      unfold V
      exact mul_div_cancel₀ _ (by linarith : 2*(7-U w) ≠ 0)
    rw [hy,sub_self,(tangent hw).1] at he
    apply (mul_eq_zero.mp (show 4*(7-U w)*score w (U w) (V w) = 0 by linarith)).resolve_left hd.ne'

#print axioms quartic_gap
#print axioms v_region
#print axioms maximum
end FourRanks.Core
