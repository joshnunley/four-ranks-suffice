import PlaceSpots

/-! Whole voters with three reported places, second part: an explicit winner
lottery. It corrects the extremal lottery twice, so that every row pays 2/7 up
to a term of order 1/n³. The total weight then shows the second-order loss. -/
open Finset
noncomputable section
namespace FourRanks.Three
open Core.Insert (Prefix pos pos_one)
open Solve (entry_above entry_pos)

/-- The mean regret matrix of the three main kinds. -/
def mean4 (a b : Fin 4) : ℝ :=
  ![![0,5/12,5/12,1/3],![5/12,0,5/12,1/3],![5/12,5/12,0,1/3],![1/3,1/3,1/3,0]] a b

/-- Ten times its inverse. -/
def inv4 (a b : Fin 4) : ℤ :=
  ![![-16,8,8,10],![8,-16,8,10],![8,8,-16,10],![10,10,10,-25]] a b

/-- The second-order cost of accumulated row and column deviations. -/
def second (R C : Fin 4 → ℤ) : ℤ := ∑ a, ∑ b, C a * inv4 a b * R b

theorem mean_inv (x : Fin 4 → ℝ) (a : Fin 4) :
    ∑ b, mean4 a b * ∑ c, (inv4 b c : ℝ) / 10 * x c = x a := by
  fin_cases a <;> simp [Fin.sum_univ_succ,mean4,inv4] <;> ring

theorem inv_size (a : Fin 4) : ∑ b, |(inv4 a b : ℝ)| ≤ 55 := by
  fin_cases a <;> simp [Fin.sum_univ_succ,inv4] <;> norm_num

/-- The extremal lottery on the four names. -/
def best (a : Fin 4) : ℝ := bar a / 7

theorem best_sum : ∑ a, best a = 1 := by simp [Fin.sum_univ_succ,best,bar]; norm_num
theorem mean_best (a : Fin 4) : ∑ b, mean4 a b * best b = 2/7 := by
  fin_cases a <;> simp [Fin.sum_univ_succ,mean4,best,bar] <;> norm_num
theorem best_mean (b : Fin 4) : ∑ a, best a * mean4 a b = 2/7 := by
  fin_cases b <;> simp [Fin.sum_univ_succ,mean4,best,bar] <;> norm_num

/-- Solving against the base matrix enlarges a vector at most six times. -/
def solve (v : Fin 4 → ℝ) (a : Fin 4) : ℝ := ∑ c, (inv4 a c : ℝ) / 10 * v c

theorem solve_le {v : Fin 4 → ℝ} {K : ℝ} (h : ∀ a, |v a| ≤ K) (a : Fin 4) : |solve v a| ≤ 6 * K := by
  have K0 : 0 ≤ K := (abs_nonneg _).trans (h 0)
  calc |solve v a| ≤ ∑ c, |(inv4 a c : ℝ)| * (K / 10) := (abs_sum_le_sum_abs _ _).trans <|
        sum_le_sum fun c _ => by
          rw [abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 10)]
          have := mul_le_mul_of_nonneg_left (h c) (abs_nonneg (inv4 a c : ℝ))
          linarith
    _ ≤ 55 * (K / 10) := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (inv_size a) (by linarith)
    _ ≤ 6 * K := by linarith

theorem apply_le {E : Fin 4 → Fin 4 → ℝ} {x : Fin 4 → ℝ} {K X : ℝ} (hE : ∀ a b, |E a b| ≤ K)
    (hx : ∀ b, |x b| ≤ X) (a : Fin 4) : |∑ b, E a b * x b| ≤ 4 * (K * X) := by
  have K0 : 0 ≤ K := (abs_nonneg _).trans (hE 0 0)
  calc _ ≤ ∑ _ : Fin 4, K * X := (abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun b _ => by
          rw [abs_mul]; exact mul_le_mul (hE a b) (hx b) (abs_nonneg _) K0
    _ = _ := by simp

/-- The sum of the solution measures the first-order loss. -/
theorem solve_sum (v : Fin 4 → ℝ) : ∑ a, solve v a = 7/2 * ∑ a, best a * v a := by
  simp [Fin.sum_univ_succ,solve,inv4,best,bar]; ring

variable {E : Fin 4 → Fin 4 → ℝ} {v : Fin 4 → ℝ} {K n : ℝ}

/-- The corrected weights. -/
def correct (E : Fin 4 → Fin 4 → ℝ) (v : Fin 4 → ℝ) (n : ℝ) (a : Fin 4) : ℝ :=
  best a - solve v a / n + solve (fun b => ∑ c, E b c * solve v c) a / n^2

/-- With the corrected weights the rows are equal up to third order. -/
theorem correct_row (hn : n ≠ 0) (hv : ∀ a, v a = ∑ b, E a b * best b) (a : Fin 4) :
    ∑ b, (n * mean4 a b + E a b) * correct E v n b =
      2/7 * n + (∑ b, E a b * solve (fun b => ∑ c, E b c * solve v c) b) / n^2 := by
  set y := solve fun b => ∑ c, E b c * solve v c with hy
  have h₁ : ∑ b, mean4 a b * solve v b = v a := mean_inv v a
  have h₂ : ∑ b, mean4 a b * y b = ∑ c, E a c * solve v c := mean_inv _ a
  have split : ∑ b, (n * mean4 a b + E a b) * correct E v n b =
      n * ∑ b, mean4 a b * best b + ∑ b, E a b * best b - ∑ b, mean4 a b * solve v b -
        (∑ b, E a b * solve v b) / n + (∑ b, mean4 a b * y b) / n + (∑ b, E a b * y b) / n^2 := by
    rw [mul_sum,sum_div,sum_div,sum_div,← sum_add_distrib,← sum_sub_distrib,← sum_sub_distrib,
      ← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    rw [correct,← hy]; field_simp; ring
  rw [split,h₁,h₂,mean_best,← hv a]; ring

theorem correct_sum (n : ℝ) (E : Fin 4 → Fin 4 → ℝ) (v : Fin 4 → ℝ) :
    ∑ a, correct E v n a = 1 - 7/2 * (∑ a, best a * v a) / n +
      7/2 * (∑ b, (∑ a, best a * E a b) * solve v b) / n^2 := by
  simp only [correct,sum_add_distrib,sum_sub_distrib,← sum_div,solve_sum,best_sum]
  congr 3
  simp only [mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- For large n the corrected weights are close to the extremal ones. -/
theorem correct_near (K1 : 1 ≤ K) (hE : ∀ a b, |E a b| ≤ K) (hv : ∀ a, |v a| ≤ K)
    (big : 10^4 * K^2 ≤ n) (a : Fin 4) : |correct E v n a - best a| ≤ 1/1000 := by
  have K2 : K ≤ K^2 := by nlinarith
  have np : 0 < n := by nlinarith
  have x := solve_le hv
  have y := solve_le (apply_le hE x)
  have h₁ : |solve v a / n| ≤ 6/10^4 := by
    rw [abs_div,abs_of_pos np,div_le_iff₀ np]
    refine (x a).trans ?_
    norm_num at big ⊢; linarith
  have h₂ : |solve (fun b => ∑ c, E b c * solve v c) a / n^2| ≤ 1/10^4 := by
    rw [abs_div,abs_of_pos (by positivity : 0 < n^2),div_le_iff₀ (by positivity)]
    refine (y a).trans ?_
    have : 10^4 * K^2 * 10^4 ≤ n * n := mul_le_mul big (by nlinarith) (by norm_num) np.le
    nlinarith
  have e : correct E v n a - best a =
      -(solve v a / n) + solve (fun b => ∑ c, E b c * solve v c) a / n^2 := by unfold correct; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]; norm_num at h₁ h₂ ⊢; linarith

/-! ### The loss of a profile close to the extremal one -/

variable {A V : Type} [Fintype A] [DecidableEq A] [Fintype V] {rank : V → A → ℕ} {g : Fin 4 → A}
  {spot : V → Fin 4 → Fin 4} {N : ℕ}

/-- Accumulated deviation of the rows. -/
def rows (spot : V → Fin 4 → Fin 4) (a : Fin 4) : ℤ := ∑ i, rowDev (spot i) a

/-- Accumulated deviation of the columns. -/
def cols (spot : V → Fin 4 → Fin 4) (a : Fin 4) : ℤ := ∑ i, colDev (spot i) a

/-- The regret matrix on the four names, minus its main part. -/
def excess4 (spot : V → Fin 4 → Fin 4) (a b : Fin 4) : ℝ :=
  ∑ i, (pay (spot i) a b : ℝ) / 12 - Fintype.card V * mean4 a b

theorem excess_row (spot : V → Fin 4 → Fin 4) (a : Fin 4) :
    ∑ b, excess4 spot a b * best b = rows spot a / 84 := by
  have e (i) : ∑ b, (pay (spot i) a b : ℝ) / 12 * best b = (rowDev (spot i) a + 24) / 84 := by
    simp only [rowDev]; push_cast
    rw [sub_add_cancel,sum_div]
    exact sum_congr rfl fun b _ => by unfold best; ring
  simp only [excess4,sub_mul,sum_sub_distrib,sum_mul,mul_assoc,← mul_sum,mean_best]
  rw [sum_comm]
  simp only [e,rows]
  push_cast
  rw [← sum_div,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]; ring

theorem excess_col (spot : V → Fin 4 → Fin 4) (b : Fin 4) :
    ∑ a, best a * excess4 spot a b = cols spot b / 84 := by
  have e (i) : ∑ a, best a * ((pay (spot i) a b : ℝ) / 12) = (colDev (spot i) b + 24) / 84 := by
    simp only [colDev]; push_cast
    rw [sub_add_cancel,sum_div]
    exact sum_congr rfl fun a _ => by unfold best; ring
  simp only [excess4,mul_sub,sum_sub_distrib,mul_sum,mul_left_comm _ (Fintype.card V : ℝ)]
  rw [← mul_sum,best_mean,sum_comm]
  simp only [e,cols]
  push_cast
  rw [← sum_div,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]; ring

/-- First plus second order, as one integer. -/
def drop (spot : V → Fin 4 → Fin 4) : ℤ :=
  -120 * Fintype.card V * ∑ i, dev (spot i) + second (rows spot) (cols spot)

/-- The profile is close to the extremal one. -/
structure Near4 (rank : V → A → ℕ) (g : Fin 4 → A) (spot : V → Fin 4 → Fin 4) (K : ℝ) : Prop where
  inj : Function.Injective g
  at_spot : ∀ i, At g (rank i) (spot i)
  size : ∀ a b, |excess4 spot a b| ≤ K
  few : ∑ i, (1 - ∑ k, hit g k (rank i)) ≤ K

theorem dev_rows (spot : V → Fin 4 → Fin 4) :
    ∑ a, best a * ((rows spot a : ℝ) / 84) = (∑ i, dev (spot i) : ℤ) / 588 := by
  simp only [dev,rows]
  rw [sum_comm]
  simp only [← mul_sum]
  push_cast
  rw [sum_div]
  exact sum_congr rfl fun a _ => by unfold best; ring

/-- An outside rival gains at most 1/5 on the main ballots. -/
theorem outside_main {p : A → ℝ} (hg : Function.Injective g) (hp : lottery p) (support : ∀ x ∉ Set.range g, p x = 0)
    (cap : ∀ k : Fin 3, p (g k.castSucc) ≤ 3/10) {r : A → ℕ} {x : A} (hx : x ∉ Set.range g) :
    row (entry r) x p ≤ 1/5 + (1 - ∑ k, hit g k r) := by
  classical
  have most : row (entry r) x p ≤ 1 :=
    (sum_le_sum fun y _ => mul_le_of_le_one_right (hp.1 y) (entry_le r x y)).trans_eq hp.2
  by_cases some : ∃ k, Kind g k r
  · obtain ⟨k,hk⟩ := some
    have one : ∑ j, hit g j r = 1 := by
      rw [sum_eq_single k (fun j _ ne => by rw [hit_eq,if_neg fun h => ne (h.unique hg hk)]) (by simp),
        hit_eq,if_pos hk]
    have places := hk.at hg
    have far : 3 ≤ pos r x := by
      obtain ⟨y,hy,he⟩ := hk
      by_cases h : x ∈ Set.range ![g k.castSucc,g 3,y]
      · obtain ⟨j,rfl⟩ := h
        fin_cases j
        · exact absurd ⟨_,rfl⟩ hx
        · exact absurd ⟨_,rfl⟩ hx
        · exact (place_shown he 2).ge
      · rw [place_other he h]; norm_num
    have third : 1 / (pos r x : ℝ) ≤ 1/3 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast far)
    have eq : row (entry r) x p = ∑ a, p (g a) * entry r x (g a) := by
      rw [row,← sum_image (f := fun y => p y * entry r x y) (s := univ) (g := g) fun a _ b _ h => hg h]
      refine (sum_subset (subset_univ _) fun y _ hy => ?_).symm
      rw [support y (by simpa using hy),zero_mul]
    have zero (a : Fin 4) (h : types (k.castLE (by norm_num)) a ≤ 1) : entry r x (g a) = 0 :=
      entry_above (Or.inr (by rw [places a]; have : (types (k.castLE (by norm_num)) a).val ≤ 1 := h; omega))
    have le (a : Fin 4) (c : p (g a) ≤ 3/10) : p (g a) * entry r x (g a) ≤ 1/10 := by
      have := mul_le_mul c ((entry_pos r x (g a)).trans third) (entry_nonneg r x (g a)) (by norm_num)
      linarith
    have c₀ := le 0 (cap 0)
    have c₁ := le 1 (cap 1)
    have c₂ := le 2 (cap 2)
    rw [eq,one,Fin.sum_univ_four]
    have z₃ := zero 3 (by fin_cases k <;> decide)
    rw [z₃,mul_zero]
    fin_cases k
    · rw [zero 0 (by decide),mul_zero]; linarith
    · rw [zero 1 (by decide),mul_zero]; linarith
    · rw [zero 2 (by decide),mul_zero]; linarith
  · have none (k) : hit g k r = 0 := by rw [hit_eq]; exact if_neg fun h => some ⟨k,h⟩
    simp only [none,sum_const_zero]; linarith

#print axioms correct_row
#print axioms correct_sum
#print axioms correct_near
#print axioms outside_main
end FourRanks.Three
