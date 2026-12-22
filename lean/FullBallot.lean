import KeepPayoff

/-! Full-ranking localization for the original entry matrix. Any strict
ranking works, including one whose rank labels contain gaps. -/
noncomputable section
namespace FourRanks
open Finset
variable {A : Type} [Fintype A] [DecidableEq A] {r : A → ℕ}
    {q : A → ℝ} {t : ℝ} {S : Finset A}

theorem row_compress (hr : Set.InjOn r ↑S) (hp : lottery (cut q t))
    (hs : active q t ⊆ S) {i : A} (hi : i ∈ S) :
    rowMean (entry r) (cut q t) i ≤
      leftMass r S (cut q t) (height r S i+1) / ((height r S i:ℝ)+1) := by
  have hd : (height r S i:ℝ)+1 ≤ (top r i).card := by
    have he : height r S i + 1 ≤ (top r i).card := by
      apply Nat.succ_le_of_lt
      apply card_lt_card
      constructor
      · intro j hj
        exact (mem_top r i j).mpr (Or.inr (mem_filter.mp hj).2)
      · intro h
        have hx := h ((mem_top r i i).mpr (Or.inl rfl))
        exact lt_irrefl _ (mem_filter.mp hx).2
    exact_mod_cast he
  unfold rowMean
  rw [← sum_subset (subset_univ S) (f:=fun j => cut q t j * entry r i j)
        (fun j _ hj => by rw [kept_support hp hs hj,zero_mul]),leftMass,sum_div]
  refine sum_le_sum fun j hj => ?_
  have e : height r S i + 1 ≤ height r S j ↔ r i < r j := height_strict hr hi hj
  unfold entry
  by_cases h : r i < r j
  · have h' : j ∉ top r i := by
      intro hmem
      rcases (mem_top r i j).mp hmem with rfl|hji
      · exact lt_irrefl _ h
      · exact (not_lt.mpr h.le) hji
    rw [if_neg h',if_pos (e.mpr h),mul_one_div]
    exact div_le_div_of_nonneg_left (hp.1 j) (by positivity) hd
  · have h' : j ∈ top r i := by
      apply (mem_top r i j).mpr
      rcases (not_lt.mp h).eq_or_lt with he|he
      · exact Or.inl (hr hj hi he)
      · exact Or.inr he
    rw [if_pos h',if_neg (mt e.mp h),mul_zero,zero_div]

omit [DecidableEq A] in
theorem exactly_three (hr : Set.InjOn r ↑S) (hp : lottery (cut q t))
    (hs : active q t ⊆ S)
    (h : (18/65)*(1+(S.card:ℝ)*(3/25)) ≤ numFull (leftMass r S (cut q t)) S.card) :
    (active q t).card = 3 ∧ ∀ i ∈ active q t, interiorWeight (cut q t i) := by
  obtain ⟨hd,hw⟩ := full_positions _ _ (left_start hp hs r) (left_end _ _ _) h
  have h1 (i) (hi : i ∈ S) : interiorWeight (cut q t i) := by
    have hm := hw _ (height_lt r S hi)
    rwa [left_step hr _ hi] at hm
  have he : active q t = S := by
    refine Subset.antisymm hs (fun i hi => mem_filter.mpr ⟨mem_univ _,?_⟩)
    linarith only [(h1 i hi).1]
  exact ⟨he ▸ hd,fun i hi => h1 i (hs hi)⟩

theorem localize_full (hr : Function.Injective r) (hq : lottery q) (ht : 0 < t)
    (hp : lottery (cut q t)) (hh : 18/65 ≤ form (entry r) q (cut q t)) :
    (active q t).card = 3 ∧ ∀ i,
      (i ∈ active q t → 11/50 < q i / (∑ j ∈ active q t, q j) ∧
        q i / (∑ j ∈ active q t, q j) < 11/25) ∧
      (i ∉ active q t → q i / (∑ j ∈ active q t, q j) ≤ 3/34) := by
  obtain ⟨S,hs,h⟩ := choose_kept hq ht hp hh
  have hrS : Set.InjOn r ↑S := hr.injOn
  have hb := h.trans ((sum_le_sum (fun i hi =>
    mul_le_mul_of_nonneg_left (row_compress hrS hp hs hi)
      (add_nonneg (hp.1 i) (by norm_num : (0:ℝ) ≤ 3/25)))).trans_eq
        (collapse S hrS (cut q t)))
  obtain ⟨hd,hw⟩ := exactly_three hrS hp hs hb
  refine ⟨hd,fun i => ?_⟩
  obtain ⟨hi,ho⟩ := normalized_three hq ht hp hd i
  refine ⟨fun hmem => ?_,ho⟩
  rw [hi hmem]
  exact hw i hmem

#print axioms row_compress
#print axioms exactly_three
#print axioms localize_full
end FourRanks
