import Saddle

/-! A direct three-candidate proof outside the central triangle.
For a tiny last rival split its probability between the other two names.
Otherwise the affine response is nonnegative, and three square
completions suffice. This proof does not use a numerical screen. -/
noncomputable section
namespace FourRanks.Core

def affine (u : ℝ) := (34*u-3)/25

theorem affine_bound {x y z : ℝ} (hs : x+y+z = 1)
    (h : x ≤ 22/100 ∨ y ≤ 22/100 ∨ z ≤ 22/100) :
    x*(affine y + affine z) + y*affine z/2 ≤ 18/65 := by
  unfold affine
  rcases h with h|h|h
  · rw [show z = 1-x-y by linarith]
    linarith only [h,sq_nonneg (x-22/100),sq_nonneg (y-31/68+x/2)]
  · rw [show z = 1-y-x by linarith]
    linarith only [h,sq_nonneg (y-22/100),sq_nonneg (x-7/17+y/4)]
  · rw [show y = 1-z-x by linarith]
    linarith only [h,sq_nonneg (z-22/100),sq_nonneg (x-59/136+z/4)]

variable {a b c : ℝ} (hs : a+b+c=1) (hab : b ≤ a) (hbc : c ≤ b) (hc : 0 ≤ c)

include hs hab hbc hc in
theorem tiny (h : c ≤ 3/20) :
    ∃ p, lottery p ∧ ∀ i, row (K a b c) i p ≤ 18/65 := by
  have ha : 0 ≤ a := by linarith
  have hb : 0 ≤ b := by linarith
  have hm : (a+c/2)*(b+c/2) ≤ 1/4 := by
    rw [show b = 1-a-c by linarith]
    linarith only [sq_nonneg (2*a+c-1)]
  have h1 := (mul_le_mul_of_nonneg_right (show a ≤ a+c/2 by linarith)
    (show 0 ≤ b+c/2 by positivity)).trans hm
  have h2 := (mul_le_mul_of_nonneg_left (show b ≤ b+c/2 by linarith)
    (show 0 ≤ a+c/2 by positivity)).trans hm
  refine ⟨vec (a+c/2) (b+c/2) 0,⟨fun i => ?_,?_⟩,fun i => ?_⟩
  · fin_cases i <;> simp [vec] <;> positivity
  · simp [vec,Fin.sum_univ_succ]; linarith
  · have ht : c*(a+c/2)+c*(b+c/2)=c := by nlinarith [congrArg (c * ·) hs]
    fin_cases i <;> simp [row,K,vec,vec6,Fin.sum_univ_succ] <;>
      linarith only [hm,h,h1,h2,ht]

include hs hab hbc in
theorem medium (h : 3/20 ≤ c) (h' : c ≤ 22/100) :
    ∃ p, lottery p ∧ ∀ i, row (K a b c) i p ≤ 18/65 := by
  refine ⟨vec (affine a) (affine b) (affine c),⟨fun i => ?_,?_⟩,fun i => ?_⟩
  · fin_cases i <;> simp [vec,affine] <;> linarith
  · simp [vec,Fin.sum_univ_succ,affine]; linarith
  · have h1 := affine_bound (x := a) (y := c) (z := b) (by linarith) (Or.inr (Or.inl h'))
    have h2 := affine_bound (x := b) (y := c) (z := a) (by linarith) (Or.inr (Or.inl h'))
    have h3 := affine_bound (x := c) (y := b) (z := a) (by linarith) (Or.inl h')
    have h4 := affine_bound (x := a) (y := b) (z := c) hs (Or.inr (Or.inr h'))
    have h5 := affine_bound (x := b) (y := a) (z := c) (by linarith) (Or.inr (Or.inr h'))
    have h6 := affine_bound (x := c) (y := a) (z := b) (by linarith) (Or.inl h')
    fin_cases i <;> simp [row,K,vec,vec6,Fin.sum_univ_succ] <;>
      linarith only [h1,h2,h3,h4,h5,h6]

include hs hab hbc hc in
theorem sorted {w : ℝ} (hw : Sharp w) :
    ∃ p, lottery p ∧ ∀ i, form (entry (orders i)) (vec a b c) p ≤ w := by
  have hsix : ∃ p, lottery p ∧ ∀ i, row (K a b c) i p ≤ w := by
    rcases le_total (22/100) c with h|h
    · have t : Triangle a b c := ⟨hs,hab,hbc,h⟩
      exact ⟨_,(lotteries t).2.1, fun i => (six t i).trans (value hw t).1⟩
    have lo : 18/65 ≤ w := by linarith [(sharp_range hw).1]
    have sub : ∃ p, lottery p ∧ ∀ i, row (K a b c) i p ≤ 18/65 :=
      (le_total c (3/20)).elim (tiny hs hab hbc hc) (fun u => medium hs hab hbc u h)
    obtain ⟨p,hp,hj⟩ := sub
    exact ⟨p,hp,fun i => (hj i).trans lo⟩
  obtain ⟨p,hp,hj⟩ := hsix
  refine ⟨p,hp,fun i => ?_⟩
  rw [← ballot_row orders,ballot_matrix]
  exact hj i

#print axioms affine_bound
#print axioms tiny
#print axioms medium
#print axioms sorted
end FourRanks.Core
