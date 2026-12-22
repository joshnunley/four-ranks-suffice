import KeptRanks
import Mixture

/-! Linearize at the tested threshold. An inactive name is retained
exactly when its row coefficient is at least the threshold. -/
noncomputable section
namespace FourRanks
open Finset
variable {A : Type} [Fintype A] {q : A → ℝ} {t : ℝ}

def rowMean (K : A → A → ℝ) (p : A → ℝ) (i : A) := ∑ j, p j * K i j

theorem choose_kept (hq : lottery q) (ht : 0 < t) (hp : lottery (cut q t))
    {K : A → A → ℝ} {h : ℝ} (hh : h ≤ form K q (cut q t)) :
    ∃ S : Finset A, active q t ⊆ S ∧
      h * (1 + (S.card:ℝ)*(3/25)) ≤
        ∑ i ∈ S, (cut q t i + 3/25) * rowMean K (cut q t) i := by
  let p := cut q t
  let b := rowMean K p
  let S := univ.filter fun i => 0 < p i ∨ h ≤ b i
  have he : (∑ i, t*q i * b i) = t * form K q p := by
    simp only [form,b,rowMean,mul_sum,mul_assoc]
  have h1 : h ≤ ∑ i, (t*q i * b i - slack q t i * h) := by
    rw [sum_sub_distrib,he,← sum_mul]
    have hw : t * h ≤ t * form K q p := mul_le_mul_of_nonneg_left hh ht.le
    have hu := (cut_decomposition hq ht hp).1
    rw [show (∑ i, slack q t i) = t-1 by linarith only [hu]]
    linarith only [hw]
  have h2 : h ≤ ∑ i ∈ S, ((p i + 3/25)*b i - (3/25)*h) := by
    unfold S
    rw [sum_filter]
    apply h1.trans
    apply sum_le_sum
    intro i _
    obtain ⟨_,hs,hu,hq'⟩ := (cut_decomposition hq ht hp).2 i
    rw [show t*q i = p i + slack q t i by unfold slack p; ring]
    split
    next hi =>
      rcases hi with hpos|hbig
      · rw [hq' hpos]
      · linarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hbig)]
    next hi =>
      rw [not_or,not_lt,not_le] at hi
      rw [show p i = 0 from le_antisymm hi.1 (hp.1 i)]
      linarith only [mul_nonneg hs (sub_nonneg.mpr hi.2.le)]
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at h2
  refine ⟨S,fun i hi => mem_filter.mpr ⟨mem_univ _,Or.inl (mem_filter.mp hi).2⟩,?_⟩
  change h*(1 + (S.card:ℝ)*(3/25)) ≤ ∑ i ∈ S, (p i + 3/25)*b i
  linarith only [h2]

theorem kept_support (hp : lottery (cut q t)) {S : Finset A} (hs : active q t ⊆ S)
    {i : A} (hi : i ∉ S) : cut q t i = 0 :=
  le_antisymm (not_lt.mp fun h => hi (hs (mem_filter.mpr ⟨mem_univ _,h⟩))) (hp.1 i)

theorem left_start (hp : lottery (cut q t)) {S : Finset A} (hs : active q t ⊆ S)
    (r : A → ℕ) : leftMass r S (cut q t) 0 = 1 := by
  simp only [leftMass,Nat.zero_le,if_true]
  exact (sum_subset (subset_univ _) (fun _ _ hi => kept_support hp hs hi)).trans hp.2

#print axioms choose_kept
#print axioms kept_support
#print axioms left_start
end FourRanks
