import Rounding

/-! The three-rival game close to its maximum. A value within 251 ρ² of the
sharp constant puts the rival weights within 50 ρ of the maximizing ones. Near
them the orders ABC, BAC and CAB pay strictly less than the other three. -/
open Finset
noncomputable section
namespace FourRanks
open Core
variable {a b c g ρ : ℝ}

/-- The maximizing rival weights. -/
def topA (g : ℝ) : ℝ := X (U g) (V g)
def topB (g : ℝ) : ℝ := Y (U g) (V g)
def topC (g : ℝ) : ℝ := W (U g) (V g)

theorem top_triangle (hg : Sharp g) : Triangle (topA g) (topB g) (topC g) := feasible (v_region hg)

theorem top_value (hg : Sharp g) : D (topA g) (topB g) (topC g) / Z (topA g) (topB g) = g :=
  (value hg (top_triangle hg)).2.mpr ⟨rfl,rfl,rfl⟩

/-- Weights within 50 ρ of the maximizing ones. -/
structure NearTop (g a b c ρ : ℝ) : Prop where
  a_near : |a - topA g| ≤ 50 * ρ
  b_near : |b - topB g| ≤ 50 * ρ
  c_near : |c - topC g| ≤ 50 * ρ

/-- Completing the two squares bounds the distance from the maximum. -/
theorem near_of_value (hg : Sharp g) (t : Triangle a b c) (ρ0 : 0 ≤ ρ)
    (h : g - 251 * ρ^2 ≤ D a b c / Z a b) : NearTop g a b c ρ := by
  have zp := z_pos t
  have z1 : Z a b ≤ 56/100 := by
    unfold Z
    have := t.low; have := t.ab; have := t.bc; have := t.total
    nlinarith
  obtain ⟨region,ha,hb,hc⟩ := coords t
  set u := a - b with hu
  set v := b - c with hv
  obtain ⟨u0,v0,uv⟩ := region
  obtain ⟨u₁,u₂⟩ := u_region hg
  obtain ⟨v₁,v₂⟩ := v_bounds hg
  have low := hg.low
  have high := hg.high
  have sq := sq_nonneg ρ
  have sc : -5061 * ρ^2 ≤ score g u v := by
    rw [hu,hv,expansion g t]
    rw [le_div_iff₀ zp] at h
    have := mul_le_mul_of_nonneg_left z1 sq
    linarith
  -- the sum of the two squares is small
  have squares : (2*(7-u)*v - linear g u)^2 + 90 * (u - U g)^2 ≤ 141710 * ρ^2 := by
    have full := complete g u v
    have gap := quartic_gap hg u0 (by linarith)
    have := mul_le_mul_of_nonneg_left sc (show 0 ≤ 4 * (7 - u) by linarith)
    have := mul_nonneg sq u0
    linarith
  have first : |u - U g| ≤ 40 * ρ := by
    refine abs_le_of_sq_le_sq ?_ (by linarith)
    have e : (40 * ρ)^2 = 1600 * ρ^2 := by ring
    linarith [sq_nonneg (2*(7-u)*v - linear g u)]
  have second : |2*(7-u)*v - linear g u| ≤ 377 * ρ := by
    refine abs_le_of_sq_le_sq ?_ (by linarith)
    have e : (377 * ρ)^2 = 142129 * ρ^2 := by ring
    linarith [sq_nonneg (u - U g)]
  have vertex : 2*(7 - U g) * V g = linear g (U g) := by
    unfold V; exact mul_div_cancel₀ _ (by linarith : 2*(7 - U g) ≠ 0)
  obtain ⟨f₁,f₂⟩ := abs_le.mp first
  obtain ⟨s₁,s₂⟩ := abs_le.mp second
  have third : |v - V g| ≤ 51 * ρ := by
    have e : 2*(7 - U g) * (v - V g) = (2*(7-u)*v - linear g u) +
        (u - U g) * (2 * v + 10 * (u + U g) + 3 * g - 8) := by
      rw [mul_sub,vertex]; unfold linear; ring
    have m : |2 * v + 10 * (u + U g) + 3 * g - 8| ≤ 8 := abs_le.mpr ⟨by linarith,by linarith⟩
    have p : |(u - U g) * (2 * v + 10 * (u + U g) + 3 * g - 8)| ≤ 40 * ρ * 8 := by
      rw [abs_mul]; exact mul_le_mul first m (abs_nonneg _) (by linarith)
    have total : |2*(7 - U g) * (v - V g)| ≤ 697 * ρ := by
      rw [e]; exact (abs_add_le _ _).trans (by linarith)
    rw [abs_mul,abs_of_pos (by linarith : 0 < 2*(7 - U g))] at total
    have := mul_le_mul_of_nonneg_right (show 1398/100 ≤ 2*(7 - U g) by linarith) (abs_nonneg (v - V g))
    linarith
  obtain ⟨t₁,t₂⟩ := abs_le.mp third
  have ea : a = (1 + 2*u + v)/3 := ha.symm
  have eb : b = (1 - u + v)/3 := hb.symm
  have ec : c = (1 - u - 2*v)/3 := hc.symm
  have fa : topA g = (1 + 2 * U g + V g)/3 := rfl
  have fb : topB g = (1 - U g + V g)/3 := rfl
  have fc : topC g = (1 - U g - 2 * V g)/3 := rfl
  constructor
  · rw [ea,fa,abs_le]; constructor <;> linarith
  · rw [eb,fb,abs_le]; constructor <;> linarith
  · rw [ec,fc,abs_le]; constructor <;> linarith

/-- Numerical ranges for weights near the maximum. -/
structure Ranges (a b c : ℝ) : Prop where
  a_low : 348/1000 ≤ a
  a_high : a ≤ 351/1000
  c_low : 308/1000 ≤ c
  c_high : c ≤ 311/1000
  ab : 7/1000 ≤ a - b
  bc : 30/1000 ≤ b - c

theorem NearTop.ranges (hg : Sharp g) (h : NearTop g a b c ρ) (ρ1 : ρ ≤ 1/10^5) : Ranges a b c := by
  obtain ⟨u₁,u₂⟩ := u_region hg
  obtain ⟨v₁,v₂⟩ := v_bounds hg
  obtain ⟨a₁,a₂⟩ := abs_le.mp h.a_near
  obtain ⟨b₁,b₂⟩ := abs_le.mp h.b_near
  obtain ⟨c₁,c₂⟩ := abs_le.mp h.c_near
  have fa : topA g = (1 + 2 * U g + V g)/3 := rfl
  have fb : topB g = (1 - U g + V g)/3 := rfl
  have fc : topC g = (1 - U g - 2 * V g)/3 := rfl
  norm_num at ρ1
  constructor <;> linarith

/-- The other three orders pay less by a fixed amount. -/
theorem Ranges.others (r : Ranges a b c) (t : Triangle a b c) (j : Fin 6) (hj : 3 ≤ j.val) :
    row (K a b c) j (win a b c) ≤ D a b c / Z a b - 3/10^4 := by
  obtain ⟨a₁,a₂,c₁,c₂,ab,bc⟩ := r
  have zp := z_pos t
  have total := t.total
  have z1 : Z a b ≤ 1/2 := by unfold Z; nlinarith
  obtain ⟨_,_,h₁,h₂,h₃,_⟩ := identities t
  have x0 : 170/1000 ≤ x₁ a b c := by unfold x₁; nlinarith
  have e₁ : b * x₁ a b c - a * x₂ a b = (a-b)*((a+b)*c - a*b)/2 := by
    rw [show c = 1-a-b by linarith]; unfold x₁ x₂; ring
  have e₂ : c * x₂ a b - b * x₃ a c = (b-c)*x₁ a b c/2 := by
    rw [show c = 1-a-b by linarith]; unfold x₁ x₂ x₃; ring
  have m : 9/100 ≤ (a+b)*c - a*b := by nlinarith
  have g₁ : 3/10^4 ≤ b * x₁ a b c - a * x₂ a b := by
    rw [e₁]; nlinarith [mul_le_mul ab m (by norm_num) (by linarith : 0 ≤ a - b)]
  have g₂ : 3/10^4 ≤ c * x₂ a b - b * x₃ a c := by
    rw [e₂]; nlinarith [mul_le_mul bc x0 (by norm_num) (by linarith : 0 ≤ b - c)]
  have g₃ : 3/10^4 ≤ c * x₁ a b c - a * x₃ a c := by
    have b0 : 0 < b := by linarith
    have e : b * (c * x₁ a b c - a * x₃ a c) =
        c * (b * x₁ a b c - a * x₂ a b) + a * (c * x₂ a b - b * x₃ a c) := by ring
    have : b * (3/10^4) ≤ b * (c * x₁ a b c - a * x₃ a c) := by rw [e]; nlinarith
    exact le_of_mul_le_mul_left this b0
  have bound {x : ℝ} (h : x ≤ D a b c - 3/10^4 * Z a b) : x / Z a b ≤ D a b c / Z a b - 3/10^4 := by
    rw [div_le_iff₀ zp,sub_mul,div_mul_cancel₀ _ zp.ne']; exact h
  obtain rfl|rfl|rfl : j = 3 ∨ j = 4 ∨ j = 5 := by omega
  · have : row (K a b c) 3 (win a b c) = (a * x₂ a b + (a+b/2) * x₃ a c) / Z a b := by
      simp [row,Fin.sum_univ_succ,K,win,vec,vec6]; ring
    rw [this]; exact bound (by linarith)
  · have : row (K a b c) 4 (win a b c) = (b * x₁ a b c + (b+a/2) * x₃ a c) / Z a b := by
      simp [row,Fin.sum_univ_succ,K,win,vec,vec6]; ring
    rw [this]; exact bound (by linarith)
  · have : row (K a b c) 5 (win a b c) = (c * x₁ a b c + (c+a/2) * x₂ a b) / Z a b := by
      simp [row,Fin.sum_univ_succ,K,win,vec,vec6]; ring
    rw [this]; exact bound (by linarith)

/-- Every winner has probability at least 1/4. -/
theorem Ranges.win_low (r : Ranges a b c) (t : Triangle a b c) (i : Fin 3) : 1/4 ≤ win a b c i := by
  obtain ⟨a₁,a₂,c₁,c₂,ab,bc⟩ := r
  have zp := z_pos t
  have total := t.total
  have z1 : Z a b ≤ 1/2 := by unfold Z; nlinarith
  have key {x : ℝ} (h : 125/1000 ≤ x) : 1/4 ≤ x / Z a b := by rw [le_div_iff₀ zp]; linarith
  fin_cases i <;> simp only [win,vec] <;> apply key
  · unfold x₁; nlinarith
  · unfold x₂; nlinarith
  · unfold x₃; nlinarith

/-- The limiting frequencies of ACB, BCA and CBA. -/
def limitShare (g : ℝ) : Fin 3 → ℝ := vec (limitA g) (limitB g) (1 - limitA g - limitB g)

theorem limit_share (hg : Sharp g) : limitShare g = vec (y₁ (topA g) / Z (topA g) (topB g))
    (y₂ (topA g) (topC g) / Z (topA g) (topB g)) (y₃ (topA g) (topB g) (topC g) / Z (topA g) (topB g)) := by
  have sum := (identities (top_triangle hg)).2.1
  have zp := (z_pos (top_triangle hg)).ne'
  have e : 1 - limitA g - limitB g = y₃ (topA g) (topB g) (topC g) / Z (topA g) (topB g) := by
    rw [eq_div_iff zp,limitA,limitB]
    change (1 - y₁ (topA g) / Z (topA g) (topB g) - y₂ (topA g) (topC g) / Z (topA g) (topB g)) *
      Z (topA g) (topB g) = _
    rw [sub_mul,sub_mul,div_mul_cancel₀ _ zp,div_mul_cancel₀ _ zp]; linarith
  rw [limitShare,e]; rfl

/-- At the maximizing weights the frequencies equalize the three columns. -/
theorem limit_columns (hg : Sharp g) (j : Fin 3) :
    ∑ i : Fin 3, limitShare g i * K (topA g) (topB g) (topC g) (i.castLE (by norm_num)) j = g := by
  have h := equal_columns (top_triangle hg) j
  rw [top_value hg] at h
  refine Eq.trans ?_ h
  rw [limit_share hg]
  fin_cases j <;> simp [Fin.sum_univ_succ,freq,vec,vec6,K,Fin.castLE]

/-- Frequencies are recovered from the three column averages. -/
theorem recover (hg : Sharp g) {d : Fin 3 → ℝ} {σ : ℝ}
    (h : ∀ j, |∑ i : Fin 3, d i * K (topA g) (topB g) (topC g) (i.castLE (by norm_num)) j| ≤ σ) (i : Fin 3) :
    |d i| ≤ 5 * σ := by
  have near : NearTop g (topA g) (topB g) (topC g) 0 := by constructor <;> simp
  obtain ⟨a₁,a₂,c₁,c₂,ab,bc⟩ := near.ranges hg (by norm_num)
  have total := (top_triangle hg).total
  set a := topA g
  set b := topB g
  set c := topC g
  set s₀ := d 1 * (b + c/2) + d 2 * (c + b/2) with hs₀
  set s₁ := d 0 * (a + c/2) + d 2 * c with hs₁
  set s₂ := d 0 * a + d 1 * b with hs₂
  have h₀ : |s₀| ≤ σ := by
    refine le_of_eq_of_le (congrArg abs ?_) (h 0); simp [Fin.sum_univ_succ,K,vec,vec6,Fin.castLE,hs₀]
  have h₁ : |s₁| ≤ σ := by
    refine le_of_eq_of_le (congrArg abs ?_) (h 1); simp [Fin.sum_univ_succ,K,vec,vec6,Fin.castLE,hs₁]
  have h₂ : |s₂| ≤ σ := by
    refine le_of_eq_of_le (congrArg abs ?_) (h 2); simp [Fin.sum_univ_succ,K,vec,vec6,Fin.castLE,hs₂]
  have b₁ : 338/1000 ≤ b := by linarith
  have b₂ : b ≤ 344/1000 := by linarith
  have ab' := mul_le_mul a₁ b₁ (by norm_num) (by linarith)
  have ac' := mul_le_mul a₁ c₁ (by norm_num) (by linarith)
  have bc' := mul_le_mul b₁ c₁ (by norm_num) (by linarith)
  have det : 130/1000 ≤ D a b c := by
    have p := mul_le_mul (mul_le_mul (show 502/1000 ≤ a + c/2 by linarith) b₁ (by norm_num) (by linarith))
      (show 477/1000 ≤ c + b/2 by linarith) (by norm_num) (by nlinarith)
    have q := mul_le_mul (mul_le_mul a₁ (show 492/1000 ≤ b + c/2 by linarith) (by norm_num) (by linarith))
      c₁ (by norm_num) (by nlinarith)
    unfold D; linarith
  have s0 : 0 ≤ σ := (abs_nonneg _).trans h₀
  -- Cramer's rule, with cofactors that sum to less than 5 det
  have solve {x k₀ k₁ k₂ : ℝ} (m₀ m₁ m₂ : ℝ) (e : D a b c * x = k₀ * s₀ + k₁ * s₁ + k₂ * s₂)
      (l₀ : |k₀| ≤ m₀) (l₁ : |k₁| ≤ m₁) (l₂ : |k₂| ≤ m₂) (m : m₀ + m₁ + m₂ ≤ 65/100) : |x| ≤ 5 * σ := by
    have up : |D a b c * x| ≤ m₀ * σ + m₁ * σ + m₂ * σ := by
      rw [e]
      refine (abs_add_three _ _ _).trans ?_
      rw [abs_mul,abs_mul,abs_mul]
      exact add_le_add_three (mul_le_mul l₀ h₀ (abs_nonneg _) ((abs_nonneg _).trans l₀))
        (mul_le_mul l₁ h₁ (abs_nonneg _) ((abs_nonneg _).trans l₁))
        (mul_le_mul l₂ h₂ (abs_nonneg _) ((abs_nonneg _).trans l₂))
    rw [abs_mul,abs_of_pos (by linarith : 0 < D a b c)] at up
    have := mul_le_mul_of_nonneg_right det (abs_nonneg x)
    have := mul_le_mul_of_nonneg_right m s0
    linarith
  have size {x y X Y M : ℝ} (x0 : 0 ≤ x) (y0 : 0 ≤ y) (hx : x ≤ X) (hy : y ≤ Y) (hM : X * Y ≤ M) :
      |x * y| ≤ M := by
    rw [abs_of_nonneg (mul_nonneg x0 y0)]
    exact (mul_le_mul hx hy y0 (x0.trans hx)).trans hM
  have p₁ : a + c/2 ≤ 507/1000 := by linarith
  have p₂ : b + c/2 ≤ 500/1000 := by linarith
  have p₃ : c + b/2 ≤ 483/1000 := by linarith
  have a0 : 0 ≤ a := by linarith
  have b0 : 0 ≤ b := by linarith
  have c0 : 0 ≤ c := by linarith
  have q₁ : 0 ≤ a + c/2 := by linarith
  have q₂ : 0 ≤ b + c/2 := by linarith
  have q₃ : 0 ≤ c + b/2 := by linarith
  obtain rfl|rfl|rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  · refine solve (k₀ := -(b*c)) (k₁ := b*(c+b/2)) (k₂ := (b+c/2)*c) (11/100) (17/100) (17/100)
      (by rw [hs₀,hs₁,hs₂]; unfold D; ring) ?_ (size b0 q₃ b₂ p₃ (by norm_num))
      (size q₂ c0 p₂ c₂ (by norm_num)) (by norm_num)
    rw [abs_neg]; exact size b0 c0 b₂ c₂ (by norm_num)
  · refine solve (k₀ := a*c) (k₁ := -(a*(c+b/2))) (k₂ := (a+c/2)*(c+b/2)) (11/100) (17/100) (25/100)
      (by rw [hs₀,hs₁,hs₂]; unfold D; ring) (size a0 c0 a₂ c₂ (by norm_num)) ?_
      (size q₁ q₃ p₁ p₃ (by norm_num)) (by norm_num)
    rw [abs_neg]; exact size a0 q₃ a₂ p₃ (by norm_num)
  · refine solve (k₀ := (a+c/2)*b) (k₁ := a*(b+c/2)) (k₂ := -((a+c/2)*(b+c/2))) (18/100) (18/100) (26/100)
      (by rw [hs₀,hs₁,hs₂]; unfold D; ring) (size q₁ b0 p₁ b₂ (by norm_num))
      (size a0 q₂ a₂ p₂ (by norm_num)) ?_ (by norm_num)
    rw [abs_neg]; exact size q₁ q₂ p₁ p₂ (by norm_num)

#print axioms near_of_value
#print axioms Ranges.others
#print axioms recover
end FourRanks
