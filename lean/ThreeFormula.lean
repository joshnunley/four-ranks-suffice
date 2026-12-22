import Counts

/-! The paper's finite formula. The rival weights are the column sums of the
adjugate of the tally matrix, so every winner costs the determinant. All
numbers are integers. A profile that loses more than 1/4 has exactly this value. -/
open Finset
noncomputable section
namespace FourRanks
open Core (orders)

/-- Rival weights that make the three columns equal. -/
def rival (c : Fin 6 → ℕ) : Fin 3 → ℤ :=
  let t := fun a b => (tally c a b : ℤ)
  Core.vec (t 1 2 * t 2 0 + t 1 0 * t 2 1 - t 1 2 * t 2 1)
    (t 0 2 * t 2 1 + t 0 1 * t 2 0 - t 0 2 * t 2 0)
    (t 0 1 * t 1 2 + t 0 2 * t 1 0 - t 0 1 * t 1 0)

/-- The common cost of the three winners, before normalization. -/
def cost3 (c : Fin 6 → ℕ) : ℤ :=
  let t := fun a b => (tally c a b : ℤ)
  t 0 1 * t 1 2 * t 2 0 + t 0 2 * t 1 0 * t 2 1

/-- Total rival weight times twice the number of voters. -/
def scale3 (c : Fin 6 → ℕ) : ℤ := 2 * voters3 c * (rival c 0 + rival c 1 + rival c 2)

theorem rival_col (c : Fin 6 → ℕ) (b : Fin 3) : ∑ a, rival c a * tally c a b = cost3 c := by
  fin_cases b <;> simp [Fin.sum_univ_succ,rival,cost3,Core.vec,tally] <;> ring

/-- The formula is a lower bound when the weights are nonnegative. -/
theorem formula_le {c : Fin 6 → ℕ} (hy : ∀ a, 0 ≤ rival c a) (pos : 0 < scale3 c) :
    (cost3 c : ℝ) / scale3 c ≤ loss orders (shares c) := by
  have s : (0 : ℤ) < rival c 0 + rival c 1 + rival c 2 := by
    by_contra! n
    have : scale3 c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) n
    omega
  have hn : 0 < voters3 c := by
    rcases (voters3 c).eq_zero_or_pos with e|h
    · rw [scale3,e] at pos; simp at pos
    · exact h
  have split : ∑ a, (rival c a : ℝ) = rival c 0 + rival c 1 + rival c 2 := Fin.sum_univ_three _
  refine counts_lower hn (y := fun a => rival c a) (fun a => by exact_mod_cast hy a)
    (by rw [split]; exact_mod_cast s) fun b => ?_
  have h : ((∑ a, rival c a * tally c a b : ℤ) : ℝ) = cost3 c := by rw [rival_col]
  push_cast at h
  rw [h,split]
  have pos : (0 : ℝ) < scale3 c := by exact_mod_cast pos
  refine le_of_eq ?_
  rw [div_mul_eq_mul_div,div_eq_iff pos.ne',scale3]
  push_cast; ring

/-- With two rivals the loss is at most their product, so a loss above 1/4
needs three. -/
theorem three_rivals {V : Type} [Fintype V] {rank : V → Fin 3 → ℕ} {v : V → ℝ} (hv : lottery v)
    (late : ∀ i, Core.Insert.Late (rank i)) {L : ℝ} (big : 1/4 < L) {q : Fin 3 → ℝ} (hq : lottery q)
    (hb : ∀ b, L ≤ col (matrix rank v) q b) (a : Fin 3) : 0 < q a := by
  refine (hq.1 a).lt_of_ne' fun zero => ?_
  have low := le_form hq hb
  have total := hq.2
  have pair (x y : Fin 3) (ne : x ≠ y) := Solve.pair_le hv x y ne late
  have m0 (x) := Solve.matrix_self rank v x
  rw [form,Fin.sum_univ_three] at low
  simp only [Fin.sum_univ_three] at low total
  simp only [m0] at low
  have key (x y : Fin 3) (ne : x ≠ y) (s : q x + q y = 1) :
      q x * q y * (matrix rank v x y + matrix rank v y x) ≤ 1/4 := by
    have h := mul_le_mul_of_nonneg_left (pair x y ne) (mul_nonneg (hq.1 x) (hq.1 y))
    nlinarith [sq_nonneg (q x - q y)]
  fin_cases a
  · have := key 1 2 (by decide) (by linarith [show q 0 = 0 from zero])
    simp only [show q 0 = 0 from zero] at low; linarith
  · have := key 0 2 (by decide) (by linarith [show q 1 = 0 from zero])
    simp only [show q 1 = 0 from zero] at low; linarith
  · have := key 0 1 (by decide) (by linarith [show q 2 = 0 from zero])
    simp only [show q 2 = 0 from zero] at low; linarith

theorem orders_late (i : Fin 6) : Core.Insert.Late (orders i) := fun a b ne h =>
  absurd ((Core.strict_orders i).2 a b (Core.Insert.pos_eq.mp h)) ne

/-- A loss above 1/4 equals the formula, and all three rival weights are positive. -/
theorem formula_eq {c : Fin 6 → ℕ} (hn : 0 < voters3 c) (big : 1/4 < loss orders (shares c)) :
    (∀ a, 0 < rival c a) ∧ 0 < scale3 c ∧ loss orders (shares c) = (cost3 c : ℝ) / scale3 c := by
  have hv : 0 < volume c := by rw [volume_eq]; exact_mod_cast hn
  have hl := whole_lottery c hv
  have n0 : (0 : ℝ) < voters3 c := by exact_mod_cast hn
  set L := loss orders (shares c) with hL
  set M := matrix orders (shares c) with hM
  have rigid : Solve.Rigid (Matrix.of M) L :=
    ⟨(loss_value hl).symm,by linarith,fun q hq hb => three_rivals hl orders_late big hq hb⟩
  obtain ⟨_,q,_,hq,_,hc⟩ := saddle M
  rw [← loss_value hl] at hc
  have qp := three_rivals hl orders_late big hq hc
  -- all winners of positive probability cost the same, and all are positive
  obtain ⟨p,_,hp,_,hr,_⟩ := saddle M
  rw [← loss_value hl] at hr
  have pp := (rigid.solution hp hr).2.2.2
  have cols (b) : col M q b = L := by
    have up := form_le hq hr
    have zero : ∑ b, p b * (col M q b - L) = 0 := by
      refine le_antisymm ?_ (sum_nonneg fun b _ => mul_nonneg (hp.1 b) (sub_nonneg.mpr (hc b)))
      simp only [mul_sub,sum_sub_distrib,← sum_mul,hp.2,one_mul]
      exact sub_nonpos.mpr ((by_cols M q p).symm.trans_le up)
    have := (sum_eq_zero_iff_of_nonneg fun b _ => mul_nonneg (hp.1 b) (sub_nonneg.mpr (hc b))).mp
      zero b (mem_univ b)
    linarith [(mul_eq_zero.mp this).resolve_left (pp b).ne']
  -- clear denominators
  let t (a b : Fin 3) : ℝ := tally c a b
  have e (a b) : M a b * (2 * voters3 c) = t a b := by
    rw [hM,tally_matrix,div_mul_cancel₀ _ (by positivity)]
  have eqs (b) : ∑ a, q a * t a b = 2 * voters3 c * L := by
    rw [← cols b,col,mul_sum]
    exact sum_congr rfl fun a _ => by rw [← e]; ring
  have diag (a) : t a a = 0 := by
    have : tally c a a = 0 := by fin_cases a <;> rfl
    simp only [t,this,Nat.cast_zero]
  have e0 := eqs 0
  have e1 := eqs 1
  have e2 := eqs 2
  simp only [Fin.sum_univ_three,diag] at e0 e1 e2
  have total : q 0 + q 1 + q 2 = 1 := by rw [← Fin.sum_univ_three]; exact hq.2
  have r0 : (rival c 0 : ℝ) = t 1 2 * t 2 0 + t 1 0 * t 2 1 - t 1 2 * t 2 1 := by
    simp [rival,Core.vec,t]
  have r1 : (rival c 1 : ℝ) = t 0 2 * t 2 1 + t 0 1 * t 2 0 - t 0 2 * t 2 0 := by
    simp [rival,Core.vec,t]
  have r2 : (rival c 2 : ℝ) = t 0 1 * t 1 2 + t 0 2 * t 1 0 - t 0 1 * t 1 0 := by
    simp [rival,Core.vec,t]
  have d : (cost3 c : ℝ) = t 0 1 * t 1 2 * t 2 0 + t 0 2 * t 1 0 * t 2 1 := by simp [cost3,t]
  have K0 : 0 < 2 * voters3 c * L := by have : 0 < L := by linarith
                                        positivity
  -- the weights solve the same equations as q
  have s0 : (cost3 c : ℝ) * q 0 = 2 * voters3 c * L * rival c 0 := by
    rw [r0,d]
    linear_combination (-(t 1 2) * t 2 1) * e0 + (t 1 2 * t 2 0) * e1 + (t 1 0 * t 2 1) * e2
  have s1 : (cost3 c : ℝ) * q 1 = 2 * voters3 c * L * rival c 1 := by
    rw [r1,d]
    linear_combination (t 0 2 * t 2 1) * e0 + (-(t 0 2) * t 2 0) * e1 + (t 0 1 * t 2 0) * e2
  have s2 : (cost3 c : ℝ) * q 2 = 2 * voters3 c * L * rival c 2 := by
    rw [r2,d]
    linear_combination (t 0 1 * t 1 2) * e0 + (t 0 2 * t 1 0) * e1 + (-(t 0 1) * t 1 0) * e2
  have sum : (cost3 c : ℝ) = L * scale3 c := by
    have : (cost3 c : ℝ) = 2 * voters3 c * L * (rival c 0 + rival c 1 + rival c 2) := by
      linear_combination s0 + s1 + s2 - (cost3 c : ℝ) * total
    rw [this,scale3]; push_cast; ring
  have c0 : (cost3 c : ℝ) ≠ 0 := fun z => by
    -- otherwise the matrix would be singular
    have det : (Matrix.of M).det * (2 * voters3 c) ^ 3 = cost3 c := by
      rw [d,Matrix.det_fin_three]
      simp only [Matrix.of_apply,← e]
      have m (a) : M a a = 0 := Solve.matrix_self _ _ a
      simp only [m]; ring
    exact rigid.det_ne ((mul_eq_zero.mp (det.trans z)).resolve_right (by positivity))
  have cp : 0 < (cost3 c : ℝ) := by
    refine lt_of_le_of_ne ?_ c0.symm
    rw [d]; positivity
  have pos (a) : 0 < rival c a := by
    have : 0 < (rival c a : ℝ) := by
      have h : (cost3 c : ℝ) * q a = 2 * voters3 c * L * rival c a := by
        fin_cases a
        exacts [s0,s1,s2]
      exact pos_of_mul_pos_right (h ▸ mul_pos cp (qp a)) K0.le
    exact_mod_cast this
  have sp : 0 < scale3 c := by
    have := pos 0; have := pos 1; have := pos 2
    unfold scale3; positivity
  exact ⟨pos,sp,by rw [eq_div_iff (by exact_mod_cast sp.ne')]; exact sum.symm⟩

#print axioms formula_le
#print axioms formula_eq
end FourRanks
