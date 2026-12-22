import Rounding
import SmallCheck

/-! The rounding estimates for every number of voters. Large sizes use the
limiting frequencies, sizes below 256 use the check in SmallCheck.lean. -/
open Finset
noncomputable section
namespace FourRanks
open Core (Sharp)

variable {g : ℝ} {n : ℕ}

theorem Usable.lower (hn : 0 < n) {c : Fin 6 → ℕ} (h : Usable n c) :
    (cost3 c : ℝ) / scale3 c ≤ worst (m := 3) Function.Injective n :=
  (formula_le h.2.1 h.2.2).trans ((worst_counts hn).2 ⟨c,h.1,rfl⟩)

/-- Four voters can lose 3/11. -/
theorem four_lower : 3/11 ≤ worst (m := 3) Function.Injective 4 := by
  have u : Usable 4 (Core.vec6 1 1 1 1 0 0) := by decide +kernel
  have a : cost3 (Core.vec6 1 1 1 1 0 0) = 72 := by decide +kernel
  have b : scale3 (Core.vec6 1 1 1 1 0 0) = 264 := by decide +kernel
  have := u.lower (by norm_num)
  rw [a,b] at this
  norm_num at this ⊢; linarith

/-- With n voters the worst loss is within 1/n² of the sharp constant. -/
theorem rounding (hg : Sharp g) (hn : 0 < n) : g - 1 / (n : ℝ)^2 ≤ worst (m := 3) Function.Injective n := by
  have high := hg.high
  have np : (0 : ℝ) < n := by exact_mod_cast hn
  rcases le_or_gt 256 n with h|h
  · exact large_rounding hg h
  rcases le_or_gt 27 n with k|k
  · obtain ⟨c,_,u,hc⟩ := close_check n (by rw [List.mem_range'_1]; omega)
    refine le_trans ?_ (u.lower hn)
    have pos : (0 : ℝ) < scale3 c := by exact_mod_cast u.2.2
    have hc : (n : ℝ)^2 * (27830159364469010 * scale3 c - 10^17 * cost3 c) ≤ 10^17 * scale3 c := by
      exact_mod_cast hc
    rw [le_div_iff₀ pos,sub_mul,sub_le_iff_le_add,div_mul_eq_mul_div,one_mul]
    have : (27830159364469010 / 10^17 * scale3 c - cost3 c : ℝ) ≤ scale3 c / (n : ℝ)^2 := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have := mul_le_mul_of_nonneg_right high pos.le
    linarith
  -- the three families are close enough for at most 26 voters
  have near (h : n = 3 ∨ 5 ≤ n) : g - 1 / (n : ℝ)^2 ≤ worst (m := 3) Function.Injective n := by
    refine le_trans ?_ (three_large h)
    have : (1 : ℝ) / 26^2 ≤ 1 / (n : ℝ)^2 := by
      apply one_div_le_one_div_of_le (by positivity)
      have : (n : ℝ) ≤ 26 := by exact_mod_cast (by omega : n ≤ 26)
      nlinarith
    norm_num at this ⊢; linarith
  have zero : 0 ≤ worst (m := 3) Function.Injective n := by
    have w := (worst_counts hn).2 ⟨Core.vec6 n 0 0 0 0 0,by simp [voters3,Fin.sum_univ_succ,Core.vec6],rfl⟩
    refine le_trans ?_ w
    exact counts_lower (y := fun _ => 1) (by simpa [voters3,Fin.sum_univ_succ,Core.vec6] using hn)
      (fun _ => zero_le_one) (by simp) fun b => by rw [zero_mul]; positivity
  obtain rfl|rfl|rfl|h : n = 1 ∨ n = 2 ∨ n = 4 ∨ (n = 3 ∨ 5 ≤ n) := by omega
  · norm_num; linarith
  · -- two opposite ballots
    have := counts_lower (c := Core.vec6 1 1 0 0 0 0) (y := Core.vec 1 1 0) (L := 1/4)
      (by simp [voters3,Fin.sum_univ_succ,Core.vec6]) (fun a => by fin_cases a <;> simp [Core.vec])
      (by simp [Fin.sum_univ_succ,Core.vec]) fun b => by
        fin_cases b <;> simp [voters3,Fin.sum_univ_succ,Core.vec6,Core.vec,tally] <;> norm_num
    have := this.trans ((worst_counts (n := 2) (by norm_num)).2 ⟨_,by simp [voters3,Fin.sum_univ_succ,Core.vec6],rfl⟩)
    norm_num; linarith
  · have := four_lower
    norm_num; linarith
  · exact near h

/-- From 35 voters on, one early outsider costs more than rounding does. -/
theorem finite_gap (hg : Sharp g) (hn : 35 ≤ n) :
    27821/100000 < worst (m := 3) Function.Injective n ∧
      n * (g - worst (m := 3) Function.Injective n) < 43/10000 ∧ 43/10000 < g - 274/1000 := by
  have low := hg.low
  have high := hg.high
  have np : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  refine and_assoc.mp ⟨?_,by linarith⟩
  rcases le_or_gt 256 n with h|h
  · have n0 : (256 : ℝ) ≤ n := by exact_mod_cast h
    have r := large_rounding hg h
    have : (1 : ℝ) / n ≤ 1 / 256 := one_div_le_one_div_of_le (by norm_num) n0
    have e : (1 : ℝ) / (n : ℝ)^2 = 1 / n * (1 / n) := by field_simp
    constructor
    · rw [e] at r
      have : (1 : ℝ) / n * (1 / n) ≤ 1/256 * (1/256) := mul_le_mul this this (by positivity) (by norm_num)
      linarith
    · have : n * (g - worst (m := 3) Function.Injective n) ≤ n * (1 / (n : ℝ)^2) :=
        mul_le_mul_of_nonneg_left (by linarith) np.le
      have e : (n : ℝ) * (1 / (n : ℝ)^2) = 1 / n := by field_simp
      linarith
  · obtain ⟨c,_,u,h₁,h₂⟩ := closer_check n (by rw [List.mem_range'_1]; omega)
    have v := u.lower (by omega)
    have pos : (0 : ℝ) < scale3 c := by exact_mod_cast u.2.2
    have h₁ : (27821 * scale3 c : ℝ) < 100000 * cost3 c := by exact_mod_cast h₁
    have h₂ : (10000 * (n * (27830159364469010 * scale3 c - 10^17 * cost3 c)) : ℝ) < 43 * (10^17 * scale3 c) := by
      exact_mod_cast h₂
    refine ⟨lt_of_lt_of_le ?_ v,lt_of_le_of_lt (b := n * (27830159364469010/10^17 - (cost3 c : ℝ) / scale3 c))
      (mul_le_mul_of_nonneg_left (by linarith) np.le) ?_⟩
    · rw [lt_div_iff₀ pos]; linarith
    · have e : n * (27830159364469010/10^17 - (cost3 c : ℝ) / scale3 c) =
          (n * (27830159364469010/10^17 * scale3 c - cost3 c)) / scale3 c := by field_simp
      rw [e,div_lt_iff₀ pos]; linarith

#print axioms rounding
#print axioms finite_gap
end FourRanks
