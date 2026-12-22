import FirstResponse

/-! Normalize by the actual active rival mass before treating outsiders.
No restriction on the number of inactive candidates is used. -/
noncomputable section
namespace FourRanks
open Finset
variable {A : Type} [Fintype A] {q : A → ℝ} {t : ℝ}

def active (q : A → ℝ) (t : ℝ) := univ.filter fun i => 0 < cut q t i

theorem active_mass (hq : lottery q) (ht : 0 < t) (hp : lottery (cut q t)) :
    t * (∑ i ∈ active q t, q i) = 1 + (active q t).card * (3/25:ℝ) := by
  have h0 : ∑ i ∈ active q t, cut q t i = 1 := by
    rw [← hp.2]
    apply sum_subset (subset_univ _)
    intro i _ hi
    exact le_antisymm (not_lt.mp (fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩))) (hp.1 i)
  rw [mul_sum]
  calc
    _ = ∑ i ∈ active q t, (cut q t i + 3/25) := by
      apply sum_congr rfl
      intro i hi
      have h := ((cut_decomposition hq ht hp).2 i).2.2.2 (mem_filter.mp hi).2
      unfold slack at h
      linarith
    _ = _ := by rw [sum_add_distrib,h0,sum_const,nsmul_eq_mul]

theorem normalized_three (hq : lottery q) (ht : 0 < t) (hp : lottery (cut q t))
    (hs : (active q t).card = 3) (i : A) :
    (i ∈ active q t → q i / (∑ j ∈ active q t, q j) = (25*cut q t i + 3)/34) ∧
    (i ∉ active q t → q i / (∑ j ∈ active q t, q j) ≤ 3/34) := by
  have hm := active_mass hq ht hp
  rw [hs] at hm
  norm_num at hm
  rw [← mul_div_mul_left (q i) _ ht.ne',hm]
  obtain ⟨_,_,hl,he⟩ := (cut_decomposition hq ht hp).2 i
  unfold slack at hl he
  constructor
  · intro hi
    specialize he (mem_filter.mp hi).2
    linarith
  · intro hi
    have h : cut q t i ≤ 0 := not_lt.mp (fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩))
    linarith

#print axioms active_mass
#print axioms normalized_three
end FourRanks
