import Ballots
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Exp

/-! The first response to any finite rival lottery. The threshold is
specified by a continuous mass equation and is unique, including at ties. -/
noncomputable section
namespace FourRanks
open Finset
variable {A : Type} [Fintype A] {q : A → ℝ} {t u : ℝ}

def cut (q : A → ℝ) (t : ℝ) (i : A) := max (t*q i - 3/25) 0
def slack (q : A → ℝ) (t : ℝ) (i : A) := t*q i - cut q t i

theorem scale_strict (hq : lottery q) (hp : lottery (cut q t)) (hu : t < u) :
    1 < ∑ i, cut q u i := by
  have ex : ∃ i, 0 < cut q t i := by
    by_contra! h
    have h0 := sum_nonpos (s:=univ) (fun i _ => h i)
    linarith [hp.2]
  obtain ⟨j,hj⟩ := ex
  have hj' : 0 < t*q j - 3/25 := by
    by_contra! h
    simp [cut,max_eq_right h] at hj
  have hq' : 0 < q j := by
    rcases (hq.1 j).eq_or_lt with h|h
    · rw [← h,mul_zero] at hj'
      linarith
    exact h
  calc
    1 = ∑ i, cut q t i := hp.2.symm
    _ < _ := by
      refine sum_lt_sum (fun i _ => max_le_max
        (sub_le_sub (mul_le_mul_of_nonneg_right hu.le (hq.1 i)) le_rfl) le_rfl) ⟨j,mem_univ _,?_⟩
      rw [cut,max_eq_left hj'.le]
      apply lt_of_lt_of_le _ (le_max_left _ _)
      linarith [mul_lt_mul_of_pos_right hu hq']

theorem scale_exists (hq : lottery q) : ∃! t : ℝ, 0 < t ∧ lottery (cut q t) := by
  let f (s : ℝ) := ∑ i, cut q s i
  let U : ℝ := 1 + (Fintype.card A : ℝ)*(3/25)
  have hc : Continuous f := continuous_finsetSum _ fun i _ =>
    ((continuous_id.mul continuous_const).sub continuous_const).max continuous_const
  have h0 : f 0 = 0 := by simp [f,cut,show -(3/25:ℝ) ≤ 0 by norm_num]
  have h1 : 1 ≤ f U := by
    have h : ∑ i, (U * q i - 3/25) ≤ f U :=
      sum_le_sum fun i _ => le_max_left _ _
    rw [sum_sub_distrib,← mul_sum,hq.2,sum_const,card_univ,nsmul_eq_mul] at h
    unfold U at *
    linarith
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc (show 0 ≤ U by unfold U; positivity)
    hc.continuousOn (show (1:ℝ) ∈ Set.Icc (f 0) (f U) from ⟨by linarith,h1⟩)
  have ht' : 0 < t := lt_of_le_of_ne ht.1 (by intro h; rw [← h,h0] at he; norm_num at he)
  have hp : lottery (cut q t) := ⟨fun _ => le_max_right _ _,he⟩
  refine ⟨t,⟨ht',hp⟩,?_⟩
  rintro u ⟨_,hu⟩
  exact le_antisymm (le_of_not_gt fun h => (scale_strict hq hp h).ne hu.2.symm)
    (le_of_not_gt fun h => (scale_strict hq hu h).ne hp.2.symm)

theorem cut_decomposition (hq : lottery q) (ht : 0 < t) (hp : lottery (cut q t)) :
    t = 1 + ∑ i, slack q t i ∧
    ∀ i, q i = (cut q t i + slack q t i) / t ∧
      0 ≤ slack q t i ∧ slack q t i ≤ 3/25 ∧
      (0 < cut q t i → slack q t i = 3/25) := by
  constructor
  · unfold slack
    rw [sum_sub_distrib,← mul_sum,hq.2,hp.2]
    ring
  intro i
  have h0 := mul_nonneg ht.le (hq.1 i)
  unfold slack cut
  rcases le_total (t*q i-3/25) 0 with h|h
  · rw [max_eq_right h]
    exact ⟨(eq_div_iff ht.ne').mpr (by ring),by linarith,by linarith,by simp⟩
  · rw [max_eq_left h]
    exact ⟨(eq_div_iff ht.ne').mpr (by ring),by linarith,by linarith,fun _ => by ring⟩

#print axioms scale_strict
#print axioms scale_exists
#print axioms cut_decomposition
end FourRanks
