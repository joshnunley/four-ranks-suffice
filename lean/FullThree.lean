import FullTail

/-! Three retained positions must all carry significant mass. Only
the two free tail masses are needed for the quadratic estimates. -/
noncomputable section
namespace FourRanks

def interiorWeight (p : ℝ) : Prop := 11/50 < (25*p+3)/34 ∧ (25*p+3)/34 < 11/25

theorem inside_of_square {p c a : ℝ}
    (h : (p-c)^2 ≤ a) (lo : 112/625 < c) (hi : c < 299/625)
    (hl : a < (112/625-c)^2) (hr : a < (299/625-c)^2) :
    interiorWeight p := by
  unfold interiorWeight
  constructor
  · by_contra! he
    have hu : p ≤ 112/625 := by linarith
    nlinarith only [h,hl,mul_nonneg (sub_nonneg.mpr hu)
      (show 0 ≤ 2*c-p-112/625 by linarith)]
  · by_contra! he
    have hu : 299/625 ≤ p := by linarith
    nlinarith only [h,hr,mul_nonneg (sub_nonneg.mpr hu)
      (show 0 ≤ p+299/625-2*c by linarith)]

theorem three_interior (x y : ℝ)
    (h : (18/65)*(1+3*(3/25)) ≤ (1-x+3/25)*x + (x-y+3/25)*y/2) :
    interiorWeight (1-x) ∧ interiorWeight (x-y) ∧ interiorWeight y := by
  let δ : ℝ := ((1661/5950)-(18/65))*(1+3*(3/25))
  have h1 : (1-x-12/35)^2 ≤ 8*δ/7 := by
    unfold δ
    linarith only [h,sq_nonneg ((y-68/175)-(x-23/35)/2)]
  have h2 : (x-y-47/175)^2 ≤ 16*δ/7 := by
    unfold δ
    linarith only [h,sq_nonneg ((y-68/175)+3*(x-y-47/175)/4)]
  have h3 : (y-68/175)^2 ≤ 16*δ/7 := by
    unfold δ
    linarith only [h,sq_nonneg ((x-23/35)-(y-68/175)/4)]
  exact ⟨inside_of_square h1 (by norm_num) (by norm_num) (by norm_num [δ]) (by norm_num [δ]),
    inside_of_square h2 (by norm_num) (by norm_num) (by norm_num [δ]) (by norm_num [δ]),
    inside_of_square h3 (by norm_num) (by norm_num) (by norm_num [δ]) (by norm_num [δ])⟩

theorem four_bound (x y z : ℝ) :
    (1-x+3/25)*x + (x-y+3/25)*y/2 + (y-z+3/25)*z/3 ≤
      (17267/62900)*(1+4*(3/25)) := by
  linarith only [sq_nonneg (x-292/425),sq_nonneg (y-216/425),sq_nonneg (z-267/850),
    sq_nonneg ((x-292/425)-(y-216/425)),sq_nonneg ((y-216/425)-(z-267/850))]

theorem full_positions (R : ℕ → ℝ) (d : ℕ) (h0 : R 0 = 1) (hz : R d = 0)
    (h : (18/65)*(1+(d:ℝ)*(3/25)) ≤ numFull R d) :
    d = 3 ∧ ∀ i < d, interiorWeight (R i - R (i+1)) := by
  match d with
  | 0 => exact absurd (h0.symm.trans hz) one_ne_zero
  | 1 => norm_num [numFull,Finset.sum_range_succ,hz] at h
  | 2 =>
    norm_num [numFull,Finset.sum_range_succ,hz,h0] at h
    linarith only [h,sq_nonneg (R 1-14/25)]
  | 3 =>
    have he : numFull R 3 = (1-R 1+3/25)*R 1 + (R 1-R 2+3/25)*R 2/2 := by
      norm_num [numFull,Finset.sum_range_succ,hz,h0]
    rw [he] at h
    push_cast at h
    obtain ⟨hx,hy,hz'⟩ := three_interior (R 1) (R 2) h
    refine ⟨rfl,fun i hi => ?_⟩
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
    · rwa [h0]
    · exact hy
    · simpa [hz] using hz'
  | 4 =>
    norm_num [numFull,Finset.sum_range_succ,hz,h0] at h
    linarith only [h,four_bound (R 1) (R 2) (R 3)]
  | n+5 =>
    push_cast at h
    exact absurd h (not_le.mpr (long_full R h0 n hz))

#print axioms three_interior
#print axioms four_bound
#print axioms full_positions
end FourRanks
