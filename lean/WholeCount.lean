import SecondOrder

/-! Whole voters with three reported places, third part: the integer problem.
Among counts of the twelve types with 3t + 1 or 3t + 2 voters the second-order
cost has exactly one minimizer up to relabeling. Completing squares leaves a
small box, which the kernel enumerates. -/
open Finset
namespace FourRanks.Three

/-- Accumulated row and column deviations of c w ballots of each type. -/
def rowsOf (c : Fin 12 → ℤ) (a : Fin 4) : ℤ := ∑ w, c w * rowDev (types w) a
def colsOf (c : Fin 12 → ℤ) (a : Fin 4) : ℤ := ∑ w, c w * colDev (types w) a

/-- Size of the additional types. -/
def extra (c : Fin 12 → ℤ) : ℤ := 12 * (c 3 + c 4 + c 5) + 18 * (c 6 + c 7 + c 8 + c 9 + c 10 + c 11)

/-- First places of the three favorites. -/
def firsts (c : Fin 12 → ℤ) : Fin 3 → ℤ :=
  ![c 0 + c 3 + c 6 + c 7,c 1 + c 4 + c 8 + c 9,c 2 + c 5 + c 10 + c 11]

/-- Weight of the additional types on each favorite. -/
def tilt (c : Fin 12 → ℤ) : Fin 3 → ℤ :=
  ![3 * c 3 - 3 * (c 6 + c 7) - 15 * (c 8 + c 10),3 * c 4 - 3 * (c 8 + c 9) - 15 * (c 6 + c 11),
    3 * c 5 - 3 * (c 10 + c 11) - 15 * (c 7 + c 9)]

/-- Three times a vector minus its total. -/
def center3 (x : Fin 3 → ℤ) (i : Fin 3) : ℤ := 3 * x i - (x 0 + x 1 + x 2)

/-- Nine times the second-order cost, with the squares completed. -/
def cost9 (c : Fin 12 → ℤ) : ℤ :=
  (216 * center3 (firsts c) 0 - 5 * center3 (tilt c) 0)^2 +
  (216 * center3 (firsts c) 1 - 5 * center3 (tilt c) 1)^2 +
  (216 * center3 (firsts c) 2 - 5 * center3 (tilt c) 2)^2 -
  (center3 (tilt c) 0^2 + center3 (tilt c) 1^2 + center3 (tilt c) 2^2) + 315 * extra c^2

theorem row_table : ∀ w a, rowDev (types w) a = ![![36,-18,-18,0],![-18,36,-18,0],![-18,-18,36,0],
    ![36,-15,-15,-12],![-15,36,-15,-12],![-15,-15,36,-12],![36,-6,-21,-18],![36,-21,-6,-18],
    ![-6,36,-21,-18],![-21,36,-6,-18],![-6,-21,36,-18],![-21,-6,36,-18]] w a := by decide +kernel

theorem col_table : ∀ w a, colDev (types w) a = ![![-24,12,12,0],![12,-24,12,0],![12,12,-24,0],
    ![-24,9,9,12],![9,-24,9,12],![9,9,-24,12],![-24,0,15,18],![-24,15,0,18],![0,-24,15,18],
    ![15,-24,0,18],![0,15,-24,18],![15,0,-24,18]] w a := by decide +kernel

/-- Rows and columns in the paper's coordinates. -/
theorem rowsOf_eq (c : Fin 12 → ℤ) : 6 * rowsOf c 0 = 108 * center3 (firsts c) 0 - 2 * center3 (tilt c) 0 + extra c ∧
    6 * rowsOf c 1 = 108 * center3 (firsts c) 1 - 2 * center3 (tilt c) 1 + extra c ∧
    6 * rowsOf c 2 = 108 * center3 (firsts c) 2 - 2 * center3 (tilt c) 2 + extra c ∧
    rowsOf c 3 = - extra c := by
  simp only [rowsOf,row_table,Fin.sum_univ_succ,center3,firsts,tilt,extra]
  simp [Fin.succ,Matrix.cons_val]
  refine ⟨?_,?_,?_,?_⟩ <;> ring

theorem colsOf_eq (c : Fin 12 → ℤ) : 6 * colsOf c 0 = -72 * center3 (firsts c) 0 + 2 * center3 (tilt c) 0 - extra c ∧
    6 * colsOf c 1 = -72 * center3 (firsts c) 1 + 2 * center3 (tilt c) 1 - extra c ∧
    6 * colsOf c 2 = -72 * center3 (firsts c) 2 + 2 * center3 (tilt c) 2 - extra c ∧
    colsOf c 3 = extra c := by
  simp only [colsOf,col_table,Fin.sum_univ_succ,center3,firsts,tilt,extra]
  simp [Fin.succ,Matrix.cons_val]
  refine ⟨?_,?_,?_,?_⟩ <;> ring

theorem second_eq (c : Fin 12 → ℤ) : 9 * second (rowsOf c) (colsOf c) = cost9 c := by
  obtain ⟨r₀,r₁,r₂,r₃⟩ := rowsOf_eq c
  obtain ⟨c₀,c₁,c₂,c₃⟩ := colsOf_eq c
  have f : center3 (firsts c) 2 = - center3 (firsts c) 0 - center3 (firsts c) 1 := by
    simp only [center3]; ring
  have d : center3 (tilt c) 2 = - center3 (tilt c) 0 - center3 (tilt c) 1 := by
    simp only [center3]; ring
  have e : 36 * second (rowsOf c) (colsOf c) = second (fun a => 6 * rowsOf c a) fun a => 6 * colsOf c a := by
    simp only [second,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have : 36 * second (rowsOf c) (colsOf c) = 4 * cost9 c := by
    rw [e]
    simp only [second,Fin.sum_univ_four,r₀,r₁,r₂,r₃,c₀,c₁,c₂,c₃,cost9,f,d,inv4]
    simp [Matrix.cons_val]; ring
  linarith

/-- Counts after removing t ballots of each main type, given first places,
i x y ballots and i j x ballots. -/
def boxed (a₀ a₁ a₂ y₀ y₁ y₂ z₀ z₁ z₂ z₃ z₄ z₅ : ℕ) : Fin 12 → ℤ :=
  ![a₀ - y₀ - z₀ - z₁,a₁ - y₁ - z₂ - z₃,a₂ - y₂ - z₄ - z₅,y₀,y₁,y₂,z₀,z₁,z₂,z₃,z₄,z₅]

/-- The favorite that a ballot i j x leaves out. -/
def third (w : Fin 12) : Fin 12 := ![0,1,2,0,1,2,2,1,2,0,1,0] w

/-- One additional main ballot. -/
def One (e : Fin 12 → ℤ) : Prop := ∃ k : Fin 12, k.val < 3 ∧ ∀ w, e w = if w = k then 1 else 0

/-- One ballot i j x and one additional main ballot for the third favorite. -/
def Two (e : Fin 12 → ℤ) : Prop :=
  ∃ k : Fin 12, 6 ≤ k.val ∧ ∀ w, e w = (if w = k then 1 else 0) + if w = third k then 1 else 0

instance : DecidablePred One := fun e => by unfold One; infer_instance
instance : DecidablePred Two := fun e => by unfold Two; infer_instance

/-- A cost at or below the claimed minimum has the claimed shape. -/
def Settled (e : Fin 12 → ℤ) (s : ℕ) : Prop :=
  (s = 1 → cost9 e ≤ 9 * 31104 → One e) ∧ (s = 2 → cost9 e ≤ 9 * 26028 → Two e)

instance (e : Fin 12 → ℤ) (s : ℕ) : Decidable (Settled e s) := by unfold Settled; infer_instance

/-- The enumeration of the box. -/
theorem box_check : ∀ y : Fin 3 → Fin 3, 2 * ∑ i, (y i).val ≤ 5 → ∀ z : Fin 6 → Fin 2,
    2 * ∑ i, (y i).val + 3 * ∑ i, (z i).val ≤ 5 → ∀ a : Fin 3 → Fin 2,
    Settled (boxed (a 0) (a 1) (a 2) (y 0) (y 1) (y 2) (z 0) (z 1) (z 2) (z 3) (z 4) (z 5))
      (∑ i, (a i).val) := by decide +kernel

/-- A cost at or below the smaller of the two candidates forces the box. -/
theorem in_box {c : Fin 12 → ℤ} {t r : ℤ} (h : ∀ w, 0 ≤ c w) (hr : r = 1 ∨ r = 2)
    (n : firsts c 0 + firsts c 1 + firsts c 2 = 3 * t + r) (le : cost9 c ≤ 9 * 31104) :
    extra c ≤ 30 ∧ ∀ i, 0 ≤ firsts c i - t ∧ firsts c i - t ≤ 1 := by
  have h₃ := h 3; have h₄ := h 4; have h₅ := h 5; have h₆ := h 6; have h₇ := h 7; have h₈ := h 8
  have h₉ := h 9; have h₁₀ := h 10; have h₁₁ := h 11
  have T0 : 0 ≤ extra c := by unfold extra; omega
  have size (i) : |center3 (tilt c) i| * 2 ≤ 3 * extra c := by
    have : -(3 * extra c) ≤ 2 * center3 (tilt c) i ∧ 2 * center3 (tilt c) i ≤ 3 * extra c := by
      fin_cases i <;> simp [center3,tilt,extra] <;> constructor <;> omega
    have := abs_le.mpr this
    rw [abs_mul] at this; norm_num at this; linarith
  have sq (i) : 4 * center3 (tilt c) i^2 ≤ 9 * extra c^2 := by
    have := mul_self_le_mul_self (by positivity) (size i)
    rw [← sq_abs]; nlinarith
  have s₀ := sq 0; have s₁ := sq 1; have s₂ := sq 2
  have p₀ := sq_nonneg (216 * center3 (firsts c) 0 - 5 * center3 (tilt c) 0)
  have p₁ := sq_nonneg (216 * center3 (firsts c) 1 - 5 * center3 (tilt c) 1)
  have p₂ := sq_nonneg (216 * center3 (firsts c) 2 - 5 * center3 (tilt c) 2)
  have cost := le
  unfold cost9 at cost
  have T1 : extra c ≤ 30 := by
    by_contra! far
    have : 31 * 31 ≤ extra c^2 := by nlinarith
    omega
  have T2 : extra c^2 ≤ 900 := by nlinarith
  have T3 := sq_nonneg (extra c)
  refine ⟨T1,fun i => ?_⟩
  have near : (216 * center3 (firsts c) i - 5 * center3 (tilt c) i)^2 ≤ 535^2 := by
    fin_cases i <;> simp only [Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk] <;> omega
  have b := abs_le.mp (abs_le_of_sq_le_sq near (by norm_num))
  have d := abs_le.mp (show |center3 (tilt c) i| ≤ 45 by have := size i; omega)
  have e : center3 (firsts c) i = 3 * (firsts c i - t) - r := by unfold center3; omega
  omega

/-- The minimizers for 3t + 1 and 3t + 2 voters. -/
theorem minimizers {c : Fin 12 → ℤ} {t r : ℤ} (h : ∀ w, 0 ≤ c w)
    (n : firsts c 0 + firsts c 1 + firsts c 2 = 3 * t + r) :
    (r = 1 → second (rowsOf c) (colsOf c) ≤ 31104 → One fun w => c w - if w.val < 3 then t else 0) ∧
    (r = 2 → second (rowsOf c) (colsOf c) ≤ 26028 → Two fun w => c w - if w.val < 3 then t else 0) := by
  suffices r = 1 ∨ r = 2 → cost9 c ≤ 9 * 31104 →
      (r = 1 → One fun w => c w - if w.val < 3 then t else 0) ∧
      (r = 2 → cost9 c ≤ 9 * 26028 → Two fun w => c w - if w.val < 3 then t else 0) by
    have e := second_eq c
    exact ⟨fun k l => (this (Or.inl k) (by omega)).1 k,fun k l => (this (Or.inr k) (by omega)).2 k (by omega)⟩
  intro hr le
  obtain ⟨T,a⟩ := in_box h hr n le
  unfold extra at T
  have nat (x : ℤ) (hx : 0 ≤ x) : ∃ k : ℕ, x = k := Int.eq_ofNat_of_zero_le hx
  obtain ⟨a₀,ha₀⟩ := nat _ (a 0).1
  obtain ⟨a₁,ha₁⟩ := nat _ (a 1).1
  obtain ⟨a₂,ha₂⟩ := nat _ (a 2).1
  have b₀ := (a 0).2; have b₁ := (a 1).2; have b₂ := (a 2).2
  obtain ⟨y₀,h₃⟩ := nat _ (h 3)
  obtain ⟨y₁,h₄⟩ := nat _ (h 4)
  obtain ⟨y₂,h₅⟩ := nat _ (h 5)
  obtain ⟨z₀,h₆⟩ := nat _ (h 6)
  obtain ⟨z₁,h₇⟩ := nat _ (h 7)
  obtain ⟨z₂,h₈⟩ := nat _ (h 8)
  obtain ⟨z₃,h₉⟩ := nat _ (h 9)
  obtain ⟨z₄,h₁₀⟩ := nat _ (h 10)
  obtain ⟨z₅,h₁₁⟩ := nat _ (h 11)
  have f₀ : firsts c 0 = c 0 + c 3 + c 6 + c 7 := rfl
  have f₁ : firsts c 1 = c 1 + c 4 + c 8 + c 9 := rfl
  have f₂ : firsts c 2 = c 2 + c 5 + c 10 + c 11 := rfl
  have shape : (fun w : Fin 12 => c w - if w.val < 3 then t else 0) =
      boxed a₀ a₁ a₂ y₀ y₁ y₂ z₀ z₁ z₂ z₃ z₄ z₅ := by
    funext w
    fin_cases w <;> simp [boxed] <;> omega
  have same : cost9 c = cost9 (boxed a₀ a₁ a₂ y₀ y₁ y₂ z₀ z₁ z₂ z₃ z₄ z₅) := by
    rw [← shape]
    simp [cost9,center3,firsts,tilt,extra]; ring
  have key := box_check ![⟨y₀,by omega⟩,⟨y₁,by omega⟩,⟨y₂,by omega⟩]
    (by simp [Fin.sum_univ_succ]; omega)
    ![⟨z₀,by omega⟩,⟨z₁,by omega⟩,⟨z₂,by omega⟩,⟨z₃,by omega⟩,⟨z₄,by omega⟩,⟨z₅,by omega⟩]
    (by simp [Fin.sum_univ_succ]; omega) ![⟨a₀,by omega⟩,⟨a₁,by omega⟩,⟨a₂,by omega⟩]
  have total : ∑ i, ((![⟨a₀,by omega⟩,⟨a₁,by omega⟩,⟨a₂,by omega⟩] : Fin 3 → Fin 2) i).val = a₀ + a₁ + a₂ := by
    simp [Fin.sum_univ_succ]; ring
  rw [total] at key
  change Settled (boxed a₀ a₁ a₂ y₀ y₁ y₂ z₀ z₁ z₂ z₃ z₄ z₅) _ at key
  unfold Settled at key
  rw [← same,← shape] at key
  exact ⟨fun k => key.1 (by omega) le,fun k => key.2 (by omega)⟩

#print axioms second_eq
#print axioms minimizers
end FourRanks.Three
