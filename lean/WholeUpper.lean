import Lift
import WholeCount

/-! Whole voters with three reported places, fourth part: a profile that
loses nearly as much as the best rounding uses only the twelve types, and its
second-order cost is at most that of the rounding. -/
open Finset
noncomputable section
namespace FourRanks.Three
open Core.Insert (Prefix pos)
open Solve (lift lift_at lift_out lift_row lift_lottery)
variable {A : Type} [Fintype A] [DecidableEq A] {n : ℕ} {rank : Fin n → A → ℕ} {g : Fin 4 → A}
  {spot : Fin n → Fin 4 → Fin 4} {K : ℝ}

theorem best_range (a : Fin 4) : 1/7 ≤ best a ∧ best a ≤ 2/7 := by
  fin_cases a <;> norm_num [best,bar]

theorem Near4.rows_le (h : Near4 rank g spot K) (a : Fin 4) : |(rows spot a : ℝ) / 84| ≤ K := by
  have K0 : 0 ≤ K := (abs_nonneg _).trans (h.size 0 0)
  rw [← excess_row]
  calc _ ≤ ∑ b, K * best b := (abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun b _ => by
          rw [abs_mul,abs_of_nonneg (by linarith [(best_range b).1] : 0 ≤ best b)]
          exact mul_le_mul_of_nonneg_right (h.size a b) (by linarith [(best_range b).1])
    _ = K := by rw [← mul_sum,best_sum,mul_one]

theorem Near4.cols_le (h : Near4 rank g spot K) (b : Fin 4) : |(cols spot b : ℝ) / 84| ≤ K := by
  have K0 : 0 ≤ K := (abs_nonneg _).trans (h.size 0 0)
  rw [← excess_col]
  calc _ ≤ ∑ a, best a * K := (abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun a _ => by
          rw [abs_mul,abs_of_nonneg (by linarith [(best_range a).1] : 0 ≤ best a)]
          exact mul_le_mul_of_nonneg_left (h.size a b) (by linarith [(best_range a).1])
    _ = K := by rw [← sum_mul,best_sum,one_mul]

/-- The total weight of the corrected lottery shows both orders of the loss. -/
theorem weight_eq (hn : (n : ℝ) ≠ 0) (spot : Fin n → Fin 4 → Fin 4) :
    ∑ a, correct (excess4 spot) (fun a => rows spot a / 84) n a = 1 + drop spot / (20160 * (n : ℝ)^2) := by
  have e : ∑ b, (∑ a, best a * excess4 spot a b) * solve (fun a => (rows spot a : ℝ) / 84) b =
      second (rows spot) (cols spot) / 70560 := by
    simp only [excess_col,solve,second]
    push_cast
    rw [sum_div]
    refine sum_congr rfl fun b _ => ?_
    rw [mul_sum,sum_div]
    exact sum_congr rfl fun c _ => by ring
  rw [correct_sum,e,dev_rows,drop,Fintype.card_fin]
  push_cast; field_simp; ring

theorem Near4.loss_le [Nonempty A] (h : Near4 rank g spot K) (K1 : 1 ≤ K) (big : 10^4 * K^2 ≤ n) :
    loss rank (equal n) * (1 + drop spot / (20160 * (n : ℝ)^2)) ≤ 2/7 + 576 * K^3 / (n : ℝ)^3 := by
  have K2 : K ≤ K^2 := by nlinarith
  have np : (0:ℝ) < n := by nlinarith
  have hn : 0 < n := by exact_mod_cast np
  set v : Fin 4 → ℝ := fun a => rows spot a / 84 with hv
  have v1 (a) : |v a| ≤ K := h.rows_le a
  have near := correct_near K1 h.size v1 big
  rw [← weight_eq np.ne' spot]
  set p := correct (excess4 spot) v n with hp
  set P := ∑ a, p a with hP
  have low (a) : 0 ≤ p a := by linarith [(abs_le.mp (near a)).1,(best_range a).1]
  have P1 : 996/1000 ≤ P ∧ P ≤ 1004/1000 := by
    have s := best_sum
    rw [Fin.sum_univ_four] at s
    rw [hP,Fin.sum_univ_four]
    have n₀ := abs_le.mp (near 0); have n₁ := abs_le.mp (near 1)
    have n₂ := abs_le.mp (near 2); have n₃ := abs_le.mp (near 3)
    constructor <;> linarith
  have Pp : 0 < P := by linarith
  let e : Fin 4 ↪ A := ⟨g,h.inj⟩
  have lot : lottery fun a => p a / P := ⟨fun a => div_nonneg (low a) Pp.le,by rw [← sum_div,div_self Pp.ne']⟩
  have small : 0 ≤ 576 * K^3 / (n : ℝ)^3 := by positivity
  rw [← le_div_iff₀ Pp,loss_value (equal_lottery hn)]
  refine value_le (lift_lottery (e := e) lot) fun x => ?_
  by_cases hx : x ∈ Set.range g
  · obtain ⟨a,rfl⟩ := hx
    have entry (b) : matrix rank (equal n) (g a) (g b) = (n * mean4 a b + excess4 spot a b) / n := by
      simp only [matrix,equal,(h.at_spot _).entry h.inj,← mul_sum,excess4,Fintype.card_fin]
      field_simp; ring
    have row_eq : row (matrix rank (equal n)) (g a) (lift e fun a => p a / P) =
        (∑ b, (n * mean4 a b + excess4 spot a b) * p b) / (n * P) := by
      rw [lift_row,sum_div]
      refine sum_congr rfl fun b _ => ?_
      change _ * matrix rank (equal n) (g a) (g b) = _
      rw [entry]; field_simp
    rw [row_eq,correct_row np.ne' (fun a => (excess_row spot a).symm)]
    have third := (abs_le.mp (apply_le h.size (solve_le (apply_le h.size (solve_le v1))) a)).2
    rw [div_le_div_iff₀ (by positivity) Pp]
    have e : (2/7 + 576 * K^3 / (n:ℝ)^3) * (n * P) = (2/7 * n + 576 * K^3 / (n:ℝ)^2) * P := by
      field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_right (add_le_add_right ?_ _) Pp.le
    refine div_le_div_of_nonneg_right (third.trans_eq (by ring)) (by positivity)
  · have mem (y : A) : y ∉ Set.range g → y ∉ univ.map e := fun n m => by
      obtain ⟨a,_,rfl⟩ := mem_map.mp m; exact n ⟨a,rfl⟩
    have cap (k : Fin 3) : lift e (fun a => p a / P) (g k.castSucc) ≤ 3/10 := by
      change lift e _ (e k.castSucc) ≤ _
      rw [lift_at,div_le_iff₀ Pp]
      linarith [(abs_le.mp (near k.castSucc)).2,(best_range k.castSucc).2]
    rw [row_average']
    refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (outside_main h.inj (lift_lottery (e := e) lot)
      (fun y hy => lift_out (mem y hy)) cap hx) ((equal_lottery hn).1 i)).trans ?_
    have s : ∑ i, equal n i * (1/5 + (1 - ∑ k, hit g k (rank i))) =
        1/5 + (∑ i, (1 - ∑ k, hit g k (rank i))) / n := by
      simp only [mul_add,sum_add_distrib]
      rw [← sum_mul,(equal_lottery hn).2,one_mul,sum_div]
      exact congrArg _ (sum_congr rfl fun i _ => by simp only [equal]; ring)
    have f := h.few
    generalize ∑ i, (1 - ∑ k, hit g k (rank i)) = F at s f
    have few : F / n ≤ 1/10^4 := by
      rw [div_le_iff₀ np]; norm_num at big ⊢; linarith
    rw [s,le_div_iff₀ Pp]
    have : (1/5 + F / n) * P ≤ (1/5 + 1/10^4) * (1004/1000) :=
      mul_le_mul (by linarith) P1.2 Pp.le (by norm_num)
    norm_num at this ⊢; linarith

/-- A loss close to that of the best rounding bounds the integer cost. -/
theorem Near4.drop_le [Nonempty A] (h : Near4 rank g spot K) (K1 : 1 ≤ K) (big : 10^9 * K^3 ≤ n)
    {c : ℤ} (c0 : 0 ≤ c) (c1 : c ≤ 31104) (hl : 2/7 - c / (70560 * (n : ℝ)^2) ≤ loss rank (equal n)) :
    drop spot ≤ c := by
  have K2 : 1 ≤ K^2 := one_le_pow₀ K1
  have K3 : K^2 ≤ K^3 := by nlinarith
  have np : (10:ℝ)^9 ≤ n := by nlinarith
  have n0 : (0:ℝ) < n := by linarith
  have up := h.loss_le K1 (by nlinarith)
  by_contra! far
  have far : (c + 1 : ℝ) ≤ drop spot := by exact_mod_cast far
  have c0 : (0:ℝ) ≤ c := by exact_mod_cast c0
  have c1 : (c:ℝ) ≤ 31104 := by exact_mod_cast c1
  set X := 1 / (n:ℝ)^2 with hX
  have X0 : 0 < X := by positivity
  have X1 : X ≤ 1/10^18 := one_div_le_one_div_of_le (by norm_num) (by
    have := pow_le_pow_left₀ (by norm_num) np 2; norm_num at this ⊢; exact this)
  have e₁ : (c:ℝ) / (70560 * (n:ℝ)^2) = c * X / 70560 := by rw [hX]; field_simp
  have e₂ : (drop spot : ℝ) / (20160 * (n:ℝ)^2) = drop spot * X / 20160 := by rw [hX]; field_simp
  have e₃ : 576 * K^3 / (n:ℝ)^3 ≤ 576 / 10^9 * X := by
    have : 576 * K^3 / (n:ℝ)^3 = 576 * (K^3 / n) * X := by rw [hX]; field_simp
    rw [this]
    refine mul_le_mul_of_nonneg_right ?_ X0.le
    have : K^3 / n ≤ 1/10^9 := by rw [div_le_iff₀ n0]; linarith
    linarith
  rw [e₁] at hl
  rw [e₂] at up
  have cX : c * X ≤ 31104 * X := mul_le_mul_of_nonneg_right c1 X0.le
  have left : (2/7 - c * X / 70560) * (1 + (c + 1) * X / 20160) ≤
      loss rank (equal n) * (1 + drop spot * X / 20160) := by
    refine mul_le_mul hl ?_ (by positivity) ?_
    · have := mul_le_mul_of_nonneg_right far X0.le; linarith
    · refine le_trans ?_ hl; norm_num at X1; linarith
  have expand : (2/7 - c * X / 70560) * (1 + (c + 1) * X / 20160) =
      2/7 + X / 70560 - c * (c + 1) * X * X / (70560 * 20160) := by ring
  have tiny : (c:ℝ) * (c + 1) * X * X ≤ X := by
    have : (c:ℝ) * (c + 1) ≤ 31104 * 31105 := mul_le_mul c1 (by linarith) (by linarith) (by norm_num)
    have : (c:ℝ) * (c + 1) * X ≤ 1 := by
      refine (mul_le_mul this X1 X0.le (by norm_num)).trans (by norm_num)
    exact mul_le_of_le_one_left X0.le this
  rw [expand] at left
  norm_num at e₃
  linarith

/-- Then all ballots are of the twelve types. -/
theorem Near4.twelve [Nonempty A] (h : Near4 rank g spot K) (K1 : 1 ≤ K) (big : 10^9 * K^3 ≤ n)
    (proper : ∀ i, Proper (spot i))
    {c : ℤ} (c0 : 0 ≤ c) (c1 : c ≤ 31104) (hl : 2/7 - c / (70560 * (n : ℝ)^2) ≤ loss rank (equal n)) :
    (∀ i, ∃ w, spot i = types w) ∧ second (rows spot) (cols spot) ≤ c := by
  have low := h.drop_le K1 big c0 c1 hl
  have K2 : 1 ≤ K^2 := one_le_pow₀ K1
  have K3 : K^2 ≤ K^3 := by nlinarith
  have size : |(second (rows spot) (cols spot) : ℝ)| ≤ 220 * (84 * K)^2 := by
    have r (a) : |(rows spot a : ℝ)| ≤ 84 * K := by
      have := h.rows_le a
      rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 84),div_le_iff₀ (by norm_num)] at this; linarith
    have s (a) : |(cols spot a : ℝ)| ≤ 84 * K := by
      have := h.cols_le a
      rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 84),div_le_iff₀ (by norm_num)] at this; linarith
    unfold second
    push_cast
    calc _ ≤ ∑ a, ∑ b, 84 * K * |(inv4 a b : ℝ)| * (84 * K) :=
          (abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun a _ =>
            (abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun b _ => by
              rw [abs_mul,abs_mul]
              exact mul_le_mul (mul_le_mul_of_nonneg_right (s a) (abs_nonneg _)) (r b) (abs_nonneg _)
                (by positivity)
      _ = (∑ a, ∑ b, |(inv4 a b : ℝ)|) * (84 * K)^2 := by
          simp only [sum_mul]
          exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      _ ≤ 220 * (84 * K)^2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          refine (sum_le_sum fun a _ => inv_size a).trans (by simp; norm_num)
  have each (i) : dev (spot i) ≤ 0 := by
    rcases dev_other _ (proper i) with h|⟨w,h⟩
    · omega
    · rw [h,dev_types]
  have all (i) : ∃ w, spot i = types w := by
    refine (dev_other _ (proper i)).resolve_left fun bad => ?_
    have sum : ∑ i, dev (spot i) ≤ -4 :=
      (sum_le_sum fun j _ => show dev (spot j) ≤ if j = i then -4 else 0 by
        split
        · next e => rw [e]; exact bad
        · exact each j).trans (by simp)
    have : (drop spot : ℝ) ≤ 31104 := by exact_mod_cast low.trans c1
    unfold drop at this
    rw [Fintype.card_fin] at this
    push_cast at this
    have sum : (∑ i, (dev (spot i) : ℝ)) ≤ -4 := by exact_mod_cast sum
    have := mul_le_mul_of_nonneg_left sum (show (0:ℝ) ≤ 120 * n by positivity)
    have := (abs_le.mp size).1
    nlinarith
  refine ⟨all,?_⟩
  have : ∑ i, dev (spot i) = 0 := sum_eq_zero fun i _ => by
    obtain ⟨w,hw⟩ := all i; rw [hw,dev_types]
  unfold drop at low
  rw [this] at low
  linarith

#print axioms Near4.loss_le
#print axioms Near4.twelve
end FourRanks.Three
