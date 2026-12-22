import PrefixBound
import Mathlib.Tactic.IntervalCases

/-! The only purpose of the small quadratics is to exclude at least
two retained omitted names. Check directly by squares. No decimal
approximations or enumeration of active faces enter the proof. -/
noncomputable section
namespace FourRanks

theorem close_case (x : ℝ) :
    prefixBound 2 x + omitted 2 x ≤ 34741/124875*(1+(2+2)*(3/25)) := by
  norm_num [prefixBound,omitted]
  linarith only [sq_nonneg (675*x-364)]

set_option maxHeartbeats 900000 in
theorem small_omitted (g k : ℕ) (hg : g ≤ 4) (hk : 2 ≤ k) (hk' : k ≤ 5)
    {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    prefixBound g x + omitted k x < required g k := by
  have hx2 : x^2 ≤ 1 := by nlinarith
  interval_cases g
  · interval_cases k <;> norm_num [prefixBound,omitted,required] <;>
      linarith only [hx',hx2]
  · interval_cases k <;> norm_num [prefixBound,omitted,required]
    · linarith only [sq_nonneg (225*x-143)]
    · linarith only [sq_nonneg (325*x-219)]
    · linarith only [sq_nonneg (425*x-298)]
    · linarith only [sq_nonneg (105*x-76)]
  · interval_cases k
    · exact (close_case x).trans_lt (by norm_num [required])
    · norm_num [prefixBound,omitted,required]
      linarith only [sq_nonneg (1825*x-1164)]
    · norm_num [prefixBound,omitted,required]
      linarith only [sq_nonneg (575*x-412)]
    · norm_num [prefixBound,omitted,required]
      linarith only [sq_nonneg (555*x-436)]
  · interval_cases k <;> norm_num [prefixBound,omitted,required]
    · linarith only [sq_nonneg (2675*x-1524)]
    · linarith only [sq_nonneg (2150*x-1713)]
    · linarith only [hx',sq_nonneg (x-1)]
    · linarith only [hx',sq_nonneg (x-1)]
  · interval_cases k <;> norm_num [prefixBound,omitted,required]
    · linarith only [sq_nonneg (12525*x-7552)]
    · linarith only [hx',sq_nonneg (x-1)]
    · linarith only [hx',sq_nonneg (x-1)]
    · linarith only [hx',sq_nonneg (x-1)]

theorem exclude_omitted (R : ℕ → ℝ) (h0 : R 0 = 1) (h4 : R 4 ≤ R 3)
    {g k : ℕ} (hg : g ≤ 4) (hk : 2 ≤ k) (hx : 0 ≤ R g) (hx' : R g ≤ 1) :
    numFull R g + omitted k (R g) < required g k := by
  apply lt_of_le_of_lt (add_le_add (prefix_le R h0 h4 hg) le_rfl)
  rcases le_total k 5 with h|h
  · exact small_omitted g k hg hk h hx hx'
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm 5 n]
  exact tail_five hx hx' g (small_omitted g 5 hg (by decide) le_rfl hx hx') n

#print axioms close_case
#print axioms small_omitted
#print axioms exclude_omitted
end FourRanks
