import PlaceMixture
import PlaceData1
import PlaceData2
import PlaceData3
import PlaceData4
import PlaceData5
import PlaceData6
import PlaceData7
import PlaceData8
import PlaceData9
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-! The rival weights that remain after the first response lie in one of the
nine polytopes. With k active names and coefficients x i + y i, where i < k,
the point is a mixture of the uniform lotteries on the first i+1 names, plus
1/12 on each active name. Everything is multiplied by 12. The next name has
weight between 0 and 1, namely the sum of the y i.

A segment between two vertices is split where a polytope has an extra vertex. -/
open Finset
noncomputable section
namespace FourRanks.Three

/-- The nine polytopes. The first four contain the extremal rival lottery. -/
def hulls : List (Hull × Bool) :=
  [(hull1,true),(hull2,true),(hull3,true),(hull4,true),(hull5,false),(hull6,false),
    (hull7,false),(hull8,false),(hull9,false)]

/-- The weights v 0, ..., v (n-1), and the limit v n for other names, are up to
scale a point of one of the nine polytopes. -/
def Covered (n : ℕ) (v : ℕ → ℝ) : Prop :=
  ∃ h ∈ hulls, ∃ (t : Fin h.1.size → ℝ) (D : ℝ), h.1.names = n ∧ 0 < D ∧
    (∀ i, 0 ≤ t i) ∧ ∑ i, t i = 1 ∧ ∀ u ≤ n, rivals h.1 t u = D * v u

def point (k : ℕ) (x y : ℕ → ℝ) (u : ℕ) : ℝ :=
  if u < k then 1 + ∑ i ∈ range k, (if u ≤ i then 12 / ((i : ℝ) + 1) * (x i + y i) else 0)
  else ∑ i ∈ range k, y i

variable {x y : ℕ → ℝ}

theorem hulls_ok : ∀ h ∈ hulls, Certified h.1 h.2 := by
  simp only [hulls,List.forall_mem_cons,List.not_mem_nil,false_imp_iff,implies_true,and_true]
  exact ⟨hull1_ok,hull2_ok,hull3_ok,hull4_ok,hull5_ok,hull6_ok,hull7_ok,hull8_ok,hull9_ok⟩

/-- Finish a choice of polytope h with n vertices. All conditions are linear. -/
local macro "locate " h:ident n:num : tactic => `(tactic| (
  refine ⟨?_,?_,?_⟩
  · intro i; change Fin $n at i; fin_cases i <;> simp <;> linarith
  · change ∑ i : Fin $n, _ = _
    simp [Fin.sum_univ_succ]; linarith
  · intro u hu
    change ∑ i : Fin $n, _ = _
    interval_cases u <;> simp [Fin.sum_univ_succ,Hull.rival,$h:ident,point,sum_range_succ] <;>
      linarith))

theorem cover_four (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (one : ∑ i ∈ range 4, (x i + y i) = 1) :
    Covered 5 (point 4 x y) := by
  simp only [sum_range_succ,sum_range_zero,zero_add] at one
  have x₀ := hx 0; have x₁ := hx 1; have x₂ := hx 2; have x₃ := hx 3
  have y₀ := hy 0; have y₁ := hy 1; have y₂ := hy 2; have y₃ := hy 3
  rcases le_total (4 * x 3) (3 * x 2) with c|c
  · refine ⟨(hull1,true),by simp [hulls],(![7/3 * x 3,x 0,y 0,x 1,y 1,x 2 - 4/3 * x 3,y 2,y 3] : Fin 8 → ℝ),7,rfl,by norm_num,?_⟩
    locate hull1 8
  obtain ⟨z,hz⟩ : ∃ z, z = x 3 - 3/4 * x 2 := ⟨_,rfl⟩
  rcases le_total z (3 * x 0) with d|d
  · refine ⟨(hull2,true),by simp [hulls],(![7/4 * x 2,x 0 - 1/3 * z,y 0,x 1,y 1,y 2,4/3 * z,y 3] : Fin 8 → ℝ),28,rfl,by norm_num,?_⟩
    locate hull2 8
  rcases le_total (z - 3 * x 0) (3 * x 1) with f|f
  · refine ⟨(hull3,true),by simp [hulls],(![7/4 * x 2,4 * x 0,y 0,x 1 - 1/3 * (z - 3 * x 0),y 1,y 2,4/3 * (z - 3 * x 0),y 3] : Fin 8 → ℝ),28,rfl,by norm_num,?_⟩
    locate hull3 8
  · refine ⟨(hull4,true),by simp [hulls],(![7/4 * x 2,4 * x 0,y 0,4 * x 1,y 1,y 2,z - 3 * x 0 - 3 * x 1,y 3] : Fin 8 → ℝ),28,rfl,by norm_num,?_⟩
    locate hull4 8

theorem cover_five (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (one : ∑ i ∈ range 5, (x i + y i) = 1) :
    Covered 6 (point 5 x y) := by
  simp only [sum_range_succ,sum_range_zero,zero_add] at one
  have x₀ := hx 0; have x₁ := hx 1; have x₂ := hx 2; have x₃ := hx 3; have x₄ := hx 4
  have y₀ := hy 0; have y₁ := hy 1; have y₂ := hy 2; have y₃ := hy 3; have y₄ := hy 4
  rcases le_total (x 3) (x 4) with c|c
  · refine ⟨(hull5,false),by simp [hulls],(![x 0,y 0,x 1,y 1,x 2,y 2,2 * x 3,y 3,x 4 - x 3,y 4] : Fin 10 → ℝ),10,rfl,by norm_num,?_⟩
    locate hull5 10
  · refine ⟨(hull6,false),by simp [hulls],(![x 0,y 0,x 1,y 1,x 2,y 2,x 3 - x 4,y 3,2 * x 4,y 4] : Fin 10 → ℝ),10,rfl,by norm_num,?_⟩
    locate hull6 10

theorem cover_six (hy : ∀ i, 0 ≤ y i) (one : ∑ i ∈ range 6, y i = 1) :
    Covered 6 (point 6 0 y) := by
  have y₀ := hy 0; have y₁ := hy 1; have y₂ := hy 2; have y₃ := hy 3; have y₄ := hy 4; have y₅ := hy 5
  simp only [sum_range_succ,sum_range_zero,zero_add] at one
  refine ⟨(hull7,false),by simp [hulls],(![y 0,y 1,y 2,y 3,y 4,y 5] : Fin 6 → ℝ),5,rfl,by norm_num,?_⟩
  locate hull7 6

theorem cover_seven (hy : ∀ i, 0 ≤ y i) (one : ∑ i ∈ range 7, y i = 1) :
    Covered 7 (point 7 0 y) := by
  have y₀ := hy 0; have y₁ := hy 1; have y₂ := hy 2; have y₃ := hy 3; have y₄ := hy 4; have y₅ := hy 5; have y₆ := hy 6
  simp only [sum_range_succ,sum_range_zero,zero_add] at one
  refine ⟨(hull8,false),by simp [hulls],(![y 0,y 1,y 2,y 3,y 4,y 5,y 6] : Fin 7 → ℝ),35,rfl,by norm_num,?_⟩
  locate hull8 7

theorem cover_eight (hy : ∀ i, 0 ≤ y i) (one : ∑ i ∈ range 8, y i = 1) :
    Covered 8 (point 8 0 y) := by
  have y₀ := hy 0; have y₁ := hy 1; have y₂ := hy 2; have y₃ := hy 3; have y₄ := hy 4; have y₅ := hy 5; have y₆ := hy 6; have y₇ := hy 7
  simp only [sum_range_succ,sum_range_zero,zero_add] at one
  refine ⟨(hull9,false),by simp [hulls],(![y 0,y 1,y 2,y 3,y 4,y 5,y 6,y 7] : Fin 8 → ℝ),70,rfl,by norm_num,?_⟩
  locate hull9 8

#print axioms cover_four
#print axioms cover_eight
end FourRanks.Three
