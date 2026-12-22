import FullThree

/-! Compress a strict order to an arbitrary retained set. Heights are
zero based. The order outside the retained set is used only to compare
the denominators of the original payoff. -/
noncomputable section
namespace FourRanks
open Finset
variable {A : Type} (r : A → ℕ) (S : Finset A)

def height (a : A) := (S.filter fun b => r b < r a).card

theorem height_lt {a : A} (ha : a ∈ S) : height r S a < S.card := by
  apply card_lt_card
  refine ⟨filter_subset _ _,fun h => ?_⟩
  exact lt_irrefl _ (mem_filter.mp (h ha)).2

theorem height_mono {a b : A} (ha : a ∈ S) (h : r a < r b) :
    height r S a < height r S b := by
  apply card_lt_card
  constructor
  · intro i hi
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.trans h⟩
  · intro he
    exact lt_irrefl _ (mem_filter.mp (he (mem_filter.mpr ⟨ha,h⟩))).2

variable {r S}

theorem height_strict (hr : Set.InjOn r ↑S) {a b : A}
    (ha : a ∈ S) (hb : b ∈ S) :
    height r S a < height r S b ↔ r a < r b := by
  refine ⟨fun h => ?_,height_mono r S ha⟩
  rcases lt_trichotomy (r a) (r b) with hl|he|hg
  · exact hl
  · exact absurd (congrArg (height r S) (hr ha hb he)) h.ne
  · exact absurd (height_mono r S hb hg) (not_lt.mpr h.le)

theorem height_inj (S : Finset A) (hr : Set.InjOn r ↑S) :
    Set.InjOn (height r S) ↑S := by
  intro i hi j hj h
  apply hr hi hj
  exact le_antisymm (le_of_not_gt (fun hg => (height_mono r S hj hg).ne h.symm))
    (le_of_not_gt (fun hg => (height_mono r S hi hg).ne h))

theorem height_image (S : Finset A) (hr : Set.InjOn r ↑S) :
    S.image (height r S) = range S.card := by
  apply eq_of_subset_of_card_le
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (height_lt r S hi)
  · rw [card_range,card_image_of_injOn (height_inj S hr)]

def leftMass (r : A → ℕ) (S : Finset A) (p : A → ℝ) (k : ℕ) :=
  ∑ i ∈ S, if k ≤ height r S i then p i else 0

theorem left_step (hr : Set.InjOn r ↑S) (p : A → ℝ) {i : A} (hi : i ∈ S) :
    leftMass r S p (height r S i) - leftMass r S p (height r S i + 1) = p i := by
  unfold leftMass
  rw [← sum_sub_distrib]
  rw [sum_eq_single_of_mem i hi]
  · simp
  intro j hj hne
  rcases lt_or_gt_of_ne (show height r S j ≠ height r S i from
      fun h => hne (height_inj S hr hj hi h)) with h|h
  · rw [if_neg (not_le.mpr h),if_neg (by omega),sub_zero]
  · rw [if_pos h.le,if_pos (Nat.succ_le_of_lt h),sub_self]

theorem left_end (r : A → ℕ) (S : Finset A) (p : A → ℝ) :
    leftMass r S p S.card = 0 := by
  exact sum_eq_zero fun i hi => if_neg (not_le.mpr (height_lt r S hi))

theorem collapse (S : Finset A) (hr : Set.InjOn r ↑S) (p : A → ℝ) :
    (∑ i ∈ S, (p i + 3/25) * (leftMass r S p (height r S i+1) /
         ((height r S i:ℝ)+1))) = numFull (leftMass r S p) S.card := by
  unfold numFull
  rw [← height_image S hr,sum_image (height_inj S hr)]
  apply sum_congr rfl
  intro i hi
  rw [left_step hr p hi,mul_div_assoc]

#print axioms height_image
#print axioms left_step
#print axioms left_end
#print axioms collapse
end FourRanks
