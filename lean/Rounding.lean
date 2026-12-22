import ThreeFormula

/-! The worst loss with n voters is within 1/n² of the sharp constant.
For large n round the limiting frequencies of ACB, BCA and CBA. The error
polynomial below is nonnegative and vanishes at the limiting frequencies, so
nearby it is of second order. -/
open Finset
noncomputable section
namespace FourRanks
open Core (orders Sharp Triangle U V X Y W)

theorem order_matrix (w : Fin 6 → ℝ) : matrix orders w = fun a b => Core.vec
    (Core.vec 0 (w 0 + w 3 + w 5 / 2) (w 0 + w 3 + w 4 / 2) b)
    (Core.vec (w 1 + w 4 + w 2 / 2) 0 (w 1 + w 4 + w 3 / 2) b)
    (Core.vec (w 2 + w 5 + w 1 / 2) (w 2 + w 5 + w 0 / 2) 0 b) a := by
  have e (i : Fin 6) (a b : Fin 3) : entry (orders i) a b =
      if orders i b ≤ orders i a then 0 else 1 / (orders i a : ℝ) := by
    simp only [entry,Core.at_or_above,Core.top_counts]
  funext a b
  simp only [matrix,e]
  fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_succ,orders,Core.vec,Core.vec6] <;> ring

/-- Frequencies a, b and 1 - a - b of the orders ACB, BCA and CBA. -/
def mix (a b : ℝ) : Fin 6 → ℝ := Core.vec6 a b (1 - a - b) 0 0 0

/-- Four times the determinant of the regret matrix. -/
def top4 (a b : ℝ) : ℝ := a * (a^2 - 3*a*b - 3*a - 4*b^2 + 4*b + 2)

/-- Four times the sum of the entries of its adjugate. -/
def bottom4 (a b : ℝ) : ℝ := 2 + a * (1 - a - b)

/-- Nonnegative exactly when the formula gives at most g. -/
def excess (g a b : ℝ) : ℝ := g * bottom4 a b - top4 a b

/-- Frequencies close to the limiting ones. -/
structure Window (a b : ℝ) : Prop where
  a_low : 42/100 ≤ a
  a_high : a ≤ 45/100
  b_low : 36/100 ≤ b
  b_high : b ≤ 39/100

variable {a b g : ℝ}

theorem Window.bottom (w : Window a b) : 2 < bottom4 a b := by
  unfold bottom4
  have := mul_pos (show 0 < a by linarith [w.a_low]) (show 0 < 1 - a - b by linarith [w.a_high,w.b_high])
  linarith

theorem Window.lottery (w : Window a b) : lottery (mix a b) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := w
  refine ⟨fun i => ?_,by simp [mix,Fin.sum_univ_succ,Core.vec6]⟩
  fin_cases i <;> simp [mix,Core.vec6] <;> linarith

/-- The adjugate gives a rival lottery that guarantees the ratio. -/
theorem Window.lower (w : Window a b) : top4 a b / bottom4 a b ≤ loss orders (mix a b) := by
  have z := w.bottom
  rw [loss_value w.lottery]
  obtain ⟨h₁,h₂,h₃,h₄⟩ := w
  have a0 : 0 < a := by linarith
  have b0 : 0 < b := by linarith
  let y : Fin 3 → ℝ := Core.vec (a^2 - a*b - 3*a + 2) (2*a*(2 - a - 2*b)) (4*a*b)
  have yp (i) : 0 ≤ y i := by
    fin_cases i <;> simp only [y,Core.vec]
    · nlinarith
    · exact mul_nonneg (by linarith) (by linarith)
    · positivity
  have total : ∑ i, y i = bottom4 a b := by
    simp only [y,Core.vec,Fin.sum_univ_three,bottom4]
    simp only [Fin.val_zero,Fin.val_one]; ring
  refine le_value (q := fun i => y i / bottom4 a b) ⟨fun i => div_nonneg (yp i) (by linarith),by
    rw [← sum_div,total,div_self (by linarith)]⟩ fun j => le_of_eq ?_
  have : col (matrix orders (mix a b)) (fun i => y i / bottom4 a b) j =
      (∑ i, y i * matrix orders (mix a b) i j) / bottom4 a b := by
    rw [col,sum_div]; exact sum_congr rfl fun i _ => by ring
  rw [this,order_matrix]
  congr 1
  fin_cases j <;> simp [y,Fin.sum_univ_succ,Core.vec,Core.vec6,mix,top4] <;> ring

theorem Window.excess (hg : Sharp g) (w : Window a b) : 0 ≤ excess g a b := by
  have up : loss orders (mix a b) ≤ g := loss_le_of_response w.lottery
    (Core.Insert.common orders hg fun i => Or.inl fun a b k => (Core.strict_orders i).2 a b k)
  have := w.lower.trans up
  rw [div_le_iff₀ (by linarith [w.bottom])] at this
  unfold FourRanks.excess; linarith

/-- The limiting frequencies. -/
structure Limit (g a b : ℝ) : Prop where
  zero : excess g a b = 0
  a_low : 43/100 < a
  a_high : a < 44/100
  b_low : 37/100 < b
  b_high : b < 38/100

/-- The frequency of ACB at the sharp constant. -/
def limitA (g : ℝ) : ℝ := Core.y₁ (X (U g) (V g)) / Core.Z (X (U g) (V g)) (Y (U g) (V g))

/-- The frequency of BCA at the sharp constant. -/
def limitB (g : ℝ) : ℝ :=
  Core.y₂ (X (U g) (V g)) (W (U g) (V g)) / Core.Z (X (U g) (V g)) (Y (U g) (V g))

/-- Numerical bounds for the second coordinate of the maximum. -/
theorem v_bounds (hg : Sharp g) : 319/10000 ≤ V g ∧ V g ≤ 321/10000 := by
  obtain ⟨u₁,u₂⟩ := Core.u_region hg
  have g₁ := hg.low
  have g₂ := hg.high
  unfold V Core.linear
  constructor
  · rw [le_div_iff₀ (by linarith)]; nlinarith
  · rw [div_le_iff₀ (by linarith)]; nlinarith

theorem limit_holds (hg : Sharp g) : Limit g (limitA g) (limitB g) := by
  unfold limitA limitB
  obtain ⟨u₁,u₂⟩ := Core.u_region hg
  have t := Core.feasible (Core.v_region hg)
  have val := (Core.value hg t).2.mpr ⟨rfl,rfl,rfl⟩
  obtain ⟨v₁,v₂⟩ := v_bounds hg
  set x := X (U g) (V g) with hx
  set y := Y (U g) (V g) with hy
  set z := W (U g) (V g) with hz
  have zp := Core.z_pos t
  obtain ⟨_,sum,_,_,_,e₁,e₂,e₃⟩ := Core.identities t
  have total := t.total
  have ex : x = (1 + 2 * U g + V g) / 3 := rfl
  have ey : y = (1 - U g + V g) / 3 := rfl
  have ez : z = (1 - U g - 2 * V g) / 3 := rfl
  set Q := Core.Z x y with hQ
  have r : Core.D x y z = g * Q := (div_eq_iff zp.ne').mp val
  refine ⟨?_,?_,?_,?_,?_⟩
  · -- the rival lottery equalizes the columns, so the ratio of determinants is g
    let a := Core.y₁ x / Q
    let b := Core.y₂ x z / Q
    let c := Core.y₃ x y z / Q
    have s : a + b + c = 1 := by simp only [a,b,c]; rw [← add_div,← add_div,sum,div_self zp.ne']
    have h₁ : (y + z/2) * b + (z + y/2) * c = g := by
      simp only [b,c]; field_simp; linarith
    have h₂ : (x + z/2) * a + z * c = g := by
      simp only [a,c]; field_simp; linarith
    have h₃ : x * a + y * b = g := by
      simp only [a,b]; field_simp; linarith
    change FourRanks.excess g a b = 0
    have hc : c = 1 - a - b := by linarith
    rw [hc] at h₁ h₂
    unfold FourRanks.excess bottom4 top4
    have hz : z = 1 - x - y := by linarith
    rw [hz] at h₁ h₂
    linear_combination
      (-4 * (-(b * (1 - a - b + a/2)) + a * (1 - a - b + a/2) + a * b)) * h₁ +
      (-4 * (b * (1 - a - b + b/2) - a * (1 - a - b + b/2) + a * (b + (1 - a - b)/2))) * h₂ +
      (-4 * ((b + (1 - a - b)/2) * (1 - a - b + a/2) + a * (1 - a - b + b/2) - a * (b + (1 - a - b)/2))) * h₃
  · rw [lt_div_iff₀ zp,hQ,Core.Z,Core.y₁,ex,ey]; nlinarith
  · rw [div_lt_iff₀ zp,hQ,Core.Z,Core.y₁,ex,ey]; nlinarith
  · rw [lt_div_iff₀ zp,hQ,Core.Z,Core.y₂,ex,ey,ez]; nlinarith
  · rw [div_lt_iff₀ zp,hQ,Core.Z,Core.y₂,ex,ey,ez]; nlinarith

/-- The error near the limit is of second order. The linear terms cancel
because the error is also nonnegative on the opposite side. -/
theorem Limit.second_order (hg : Sharp g) (h : Limit g a b) {s t d : ℝ} (d1 : d ≤ 1/512)
    (hs : |s| ≤ d) (ht : |t| ≤ d) : excess g (a + s) (b + t) ≤ 8 * d^2 := by
  obtain ⟨s₁,s₂⟩ := abs_le.mp hs
  obtain ⟨t₁,t₂⟩ := abs_le.mp ht
  have low := hg.low
  have high := hg.high
  obtain ⟨zero,a₁,a₂,b₁,b₂⟩ := h
  have opposite := Window.excess hg (a := a - s/10) (b := b - t/10)
    ⟨by linarith,by linarith,by linarith,by linarith⟩
  have e : excess g (a + s) (b + t) + 10 * excess g (a - s/10) (b - t/10) = 11 * excess g a b +
      11/10 * ((3 - 3*a + 3*b - g) * s^2 + (6*a + 8*b - g - 4) * (s*t) + 4*a*t^2) +
      99/100 * (-s^3 + 3*s^2*t + 4*s*t^2) := by
    unfold excess bottom4 top4; ring
  have ss : s^2 ≤ d^2 := sq_le_sq' s₁ s₂
  have tt : t^2 ≤ d^2 := sq_le_sq' t₁ t₂
  have st : s * t ≤ d^2 := by nlinarith [sq_nonneg (s - t)]
  have p₁ : (3 - 3*a + 3*b - g) * s^2 ≤ 26/10 * d^2 := by
    refine (mul_le_mul_of_nonneg_left ss (by linarith)).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg d)
  have p₂ : (6*a + 8*b - g - 4) * (s*t) ≤ 142/100 * d^2 := by
    refine (mul_le_mul_of_nonneg_left st (by linarith)).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg d)
  have p₃ : 4*a*t^2 ≤ 176/100 * d^2 := by
    refine (mul_le_mul_of_nonneg_left tt (by linarith)).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg d)
  have p₄ : -s^3 + 3*s^2*t + 4*s*t^2 ≤ 8 * d^2 * (1/512) := by
    have c₁ : -s^3 ≤ d^2 * (1/512) := by
      nlinarith [mul_nonneg (sq_nonneg s) (show 0 ≤ 1/512 + s by linarith)]
    have c₂ : s^2*t ≤ d^2 * (1/512) := by
      nlinarith [mul_nonneg (sq_nonneg s) (show 0 ≤ 1/512 - t by linarith)]
    have c₃ : s*t^2 ≤ d^2 * (1/512) := by
      nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ 1/512 - s by linarith)]
    linarith
  rw [zero] at e
  nlinarith [sq_nonneg d]

/-- Rounding the limiting frequencies loses at most 1/n². -/
theorem large_rounding (hg : Sharp g) {n : ℕ} (hn : 256 ≤ n) :
    g - 1 / (n : ℝ)^2 ≤ worst (m := 3) Function.Injective n := by
  have h := limit_holds hg
  set a := limitA g
  set b := limitB g
  have n0 : (256 : ℝ) ≤ n := by exact_mod_cast hn
  have np : (0 : ℝ) < n := by linarith
  -- nearest integers
  have near {x : ℝ} (x0 : 0 < x) : ∃ k : ℕ, |k / (n : ℝ) - x| ≤ 1 / (2 * n) := by
    refine ⟨⌊x * n + 1/2⌋₊,?_⟩
    have l := Nat.floor_le (show 0 ≤ x * n + 1/2 by positivity)
    have u := Nat.lt_floor_add_one (x * n + 1/2)
    rw [abs_le]
    have e : (1 : ℝ) / (2 * n) = 1/2 / n := by field_simp
    rw [e,← neg_div,le_sub_iff_add_le,sub_le_iff_le_add,← sub_nonneg,← sub_nonneg (b := _ / (n : ℝ))]
    have e₁ : (⌊x * n + 1/2⌋₊ : ℝ) / n - (-(1/2) / n + x) = (⌊x * n + 1/2⌋₊ + 1/2 - x * n) / n := by
      field_simp; ring
    have e₂ : 1/2 / (n : ℝ) + x - ⌊x * n + 1/2⌋₊ / n = (1/2 + x * n - ⌊x * n + 1/2⌋₊) / n := by
      field_simp
    rw [e₁,e₂]
    exact ⟨div_nonneg (by linarith) np.le,div_nonneg (by linarith) np.le⟩
  obtain ⟨i,hi⟩ := near (show 0 < a by linarith [h.a_low])
  obtain ⟨j,hj⟩ := near (show 0 < b by linarith [h.b_low])
  set d : ℝ := 1 / (2 * n) with hd
  have d1 : d ≤ 1/512 := by
    rw [hd]; apply one_div_le_one_div_of_le (by norm_num); linarith
  have hi' := abs_le.mp hi
  have hj' := abs_le.mp hj
  have w : Window (i / n) (j / n) := by
    obtain ⟨_,_,_,_,_⟩ := h
    constructor <;> linarith
  have le : i + j ≤ n := by
    have : ((i + j : ℕ) : ℝ) ≤ n := by
      push_cast
      have := w.a_high; have := w.b_high
      rw [div_le_iff₀ np] at *
      linarith
    exact_mod_cast this
  let c : Fin 6 → ℕ := Core.vec6 i j (n - i - j) 0 0 0
  have total : voters3 c = n := by simp [c,voters3,Fin.sum_univ_succ,Core.vec6]; omega
  have shape : shares c = mix (i / n) (j / n) := by
    funext k
    rw [shares,volume_eq,total]
    fin_cases k <;> simp [c,mix,Core.vec6]
    rw [Nat.sub_sub,Nat.cast_sub le]; push_cast; field_simp; ring
  have small := h.second_order hg d1 hi hj
  rw [add_sub_cancel,add_sub_cancel] at small
  refine le_trans ?_ (w.lower.trans (shape ▸ (worst_counts (by omega)).2 ⟨c,total,rfl⟩))
  have z := w.bottom
  rw [le_div_iff₀ (by linarith)]
  unfold excess at small
  have e : 8 * d^2 = 2 * (1 / (n : ℝ)^2) := by rw [hd]; field_simp; norm_num
  have : 2 * (1 / (n : ℝ)^2) ≤ bottom4 (i / n) (j / n) * (1 / (n : ℝ)^2) :=
    mul_le_mul_of_nonneg_right z.le (by positivity)
  linarith

#print axioms limit_holds
#print axioms Limit.second_order
#print axioms large_rounding
end FourRanks
