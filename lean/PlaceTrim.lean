import PlaceFar
import PrefixForm
import Mathlib.Algebra.Order.Chebyshev

/-! The first response for three reported places. Scale the rival weights,
subtract 1/12 from each and keep the positive part. If at most three or at
least nine names stay positive, this winner lottery already loses at most
571/2000 on every ballot. -/
open Finset
noncomputable section
namespace FourRanks.Three
variable {A : Type} [Fintype A] {q : A → ℝ} {t : ℝ}

def trim (q : A → ℝ) (t : ℝ) (x : A) : ℝ := max (t * q x - 1/12) 0

/-- What is subtracted from the scaled rival weight. -/
def removed (q : A → ℝ) (t : ℝ) (x : A) : ℝ := t * q x - trim q t x

theorem trim_exists (hq : lottery q) : ∃ t, 1 ≤ t ∧ lottery (trim q t) := by
  let f (s : ℝ) := ∑ x, trim q s x
  let U : ℝ := 1 + (Fintype.card A : ℝ) / 12
  have hc : Continuous f := continuous_finsetSum _ fun x _ =>
    ((continuous_id.mul continuous_const).sub continuous_const).max continuous_const
  have h0 : f 1 ≤ 1 :=
    (sum_le_sum fun x _ => max_le (by linarith) (hq.1 x)).trans_eq hq.2
  have h1 : 1 ≤ f U := by
    have h : ∑ x, (U * q x - 1/12) ≤ f U := sum_le_sum fun x _ => le_max_left _ _
    rw [sum_sub_distrib,← mul_sum,hq.2,sum_const,card_univ,nsmul_eq_mul] at h
    simp only [U] at *
    linarith
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc (show 1 ≤ U by simp only [U]; linarith [
    (Nat.cast_nonneg (Fintype.card A) : (0:ℝ) ≤ _)]) hc.continuousOn (show (1:ℝ) ∈ Set.Icc (f 1) (f U) from ⟨h0,h1⟩)
  exact ⟨t,ht.1,fun _ => le_max_right _ _,he⟩

omit [Fintype A] in
theorem trim_add (q : A → ℝ) (t : ℝ) (x : A) : t * q x = trim q t x + removed q t x := by
  unfold removed; ring

theorem removed_ok (hq : lottery q) (ht : 0 ≤ t) (x : A) : Removed (trim q t x) (removed q t x) := by
  have := mul_nonneg ht (hq.1 x)
  unfold Removed removed trim
  rcases le_total (t * q x - 1/12) 0 with h|h
  · rw [max_eq_right h]
    exact ⟨by linarith,by linarith,fun h => absurd h (lt_irrefl _)⟩
  · rw [max_eq_left h]
    exact ⟨by linarith,by linarith,fun _ => by ring⟩

theorem trim_scale (hq : lottery q) (hp : lottery (trim q t)) : t = 1 + ∑ x, removed q t x := by
  have h : ∑ x, t * q x = t := by rw [← mul_sum,hq.2,mul_one]
  simp only [trim_add q t,sum_add_distrib,hp.2] at h
  exact h.symm

variable [DecidableEq A] {r : A → ℕ} {e : Fin 3 → A}

/-- Number of names with a positive winner weight. -/
def active (q : A → ℝ) (t : ℝ) : ℕ := (univ.filter fun x => 0 < trim q t x).card

theorem trim_far (hr : Reports r e) (hq : lottery q) (ht : 1 ≤ t) (hp : lottery (trim q t))
    (k : active q t < 4 ∨ 8 < active q t) : form (entry r) q (trim q t) ≤ 571/2000 := by
  set p := trim q t with hpdef
  set U := (univ.image e)ᶜ with hU
  set D := U.filter fun x => 0 < p x with hD
  set P := rest e p with hP
  have t0 : 0 ≤ t := by linarith
  have rm := removed_ok hq t0
  have hrest : P = 1 - p (e 0) - p (e 1) - p (e 2) := by
    rw [hP,rest_eq hr.inj hp,Fin.sum_univ_three]; ring
  have P0 : 0 ≤ P := sum_nonneg fun x _ => hp.1 x
  have P1 : P ≤ 1 := by rw [hrest]; linarith [hp.1 (e 0),hp.1 (e 1),hp.1 (e 2)]
  have zero {x} (hx : x ∈ U) (hn : x ∉ D) : p x = 0 :=
    le_antisymm (not_lt.mp fun h => hn (mem_filter.mpr ⟨hx,h⟩)) (hp.1 x)
  have sumD : ∑ x ∈ D, p x = P := sum_subset (filter_subset _ _) fun x hx hn => zero hx hn
  have hidden : ∑ x ∈ U, (t * q x * (P - p x) / 4 - 571/2000 * removed q t x) ≤
      hiddenPart D.card P := by
    rw [← sum_filter_add_sum_filter_not U fun x => 0 < p x]
    have idle : ∑ x ∈ U.filter (fun x => ¬ 0 < p x),
        (t * q x * (P - p x) / 4 - 571/2000 * removed q t x) ≤ 0 := by
      refine sum_nonpos fun x hx => ?_
      rw [trim_add q t x,← hpdef,le_antisymm (not_lt.mp (mem_filter.mp hx).2) (hp.1 x)]
      linarith [mul_le_mul_of_nonneg_left P1 (rm x).1,(rm x).1]
    have busy : ∑ x ∈ D, (t * q x * (P - p x) / 4 - 571/2000 * removed q t x) =
        (P ^ 2 - ∑ x ∈ D, p x ^ 2 + 1/12 * ((D.card : ℝ) - 1) * P) / 4 - 571/2000 * ((D.card : ℝ) / 12) := by
      have term : ∀ x ∈ D, t * q x * (P - p x) / 4 - 571/2000 * removed q t x =
          (P - 1/12) / 4 * p x - p x ^ 2 / 4 + (P / 48 - 571/24000) := fun x hx => by
        rw [trim_add q t x,← hpdef,(rm x).2.2 (mem_filter.mp hx).2]; ring
      rw [sum_congr rfl term,sum_add_distrib,sum_sub_distrib,← mul_sum,sumD,← sum_div,sum_const,
        nsmul_eq_mul]
      ring
    have cauchy : 1 / (D.card : ℝ) * P ^ 2 ≤ ∑ x ∈ D, p x ^ 2 := by
      rcases Nat.eq_zero_or_pos D.card with h|h
      · rw [h]; simpa using sum_nonneg fun x (_ : x ∈ D) => sq_nonneg (p x)
      · have := sq_sum_le_card_mul_sum_sq (s := D) (f := p)
        rw [sumD] at this
        rw [one_div,inv_mul_le_iff₀ (by exact_mod_cast h)]
        exact this
    rw [busy]
    unfold hiddenPart
    linarith
  have total (g : A → ℝ) : ∑ x, g x = g (e 0) + g (e 1) + g (e 2) + ∑ x ∈ U, g x := by
    rw [← sum_add_sum_compl (univ.image e),sum_image hr.inj.injOn,Fin.sum_univ_three]
  have count : active q t = (if 0 < p (e 0) then 1 else 0) + (if 0 < p (e 1) then 1 else 0) +
      (if 0 < p (e 2) then 1 else 0) + D.card := by
    rw [active,card_filter,← sum_add_sum_compl (univ.image e),sum_image hr.inj.injOn,
      Fin.sum_univ_three,hD,card_filter]
  have none (h : D.card = 0) : P = 0 := by rw [← sumD,card_eq_zero.mp h,sum_empty]
  have key := far (hp.1 (e 0)) (hp.1 (e 1)) (hp.1 (e 2)) (by linarith) (rm (e 0)) (rm (e 1)) (rm (e 2))
    (fun h => by linarith [none h]) (count ▸ k)
  rw [← hrest] at key
  have scale := trim_scale hq hp
  rw [total] at scale
  have pay : t * form (entry r) q p = shownPart (p (e 0)) (p (e 1)) (p (e 2))
      (removed q t (e 0)) (removed q t (e 1)) (removed q t (e 2)) +
      ∑ x ∈ U, (t * q x * (P - p x) / 4 - 571/2000 * removed q t x) + 571/2000 * (t - 1) := by
    have f0 : (univ.filter fun j : Fin 3 => j ≤ 0) = {0} := by decide
    have f1 : (univ.filter fun j : Fin 3 => j ≤ 1) = {0,1} := by decide
    have f2 : (univ.filter fun j : Fin 3 => j ≤ 2) = {0,1,2} := by decide
    have u : ∑ x ∈ U, (t * q x * (P - p x) / 4 - 571/2000 * removed q t x) =
        t * ∑ x ∈ U, q x * ((P - p x) / (((3:ℕ) : ℝ) + 1)) - 571/2000 * ∑ x ∈ U, removed q t x := by
      rw [mul_sum,mul_sum,← sum_sub_distrib]
      exact sum_congr rfl fun _ _ => by push_cast; ring
    rw [hr.form_eq hp,← hU,← hP,u]
    simp only [Fin.sum_univ_three,f0,f1,f2,sum_singleton]
    rw [sum_pair (by decide),sum_insert (by decide),sum_pair (by decide)]
    unfold shownPart
    rw [hpdef,← trim_add,← trim_add,← trim_add]
    norm_num
    linear_combination (-571/2000) * scale
  have : t * form (entry r) q p ≤ t * (571/2000) := by linarith
  exact le_of_mul_le_mul_left this (by linarith)

#print axioms trim_exists
#print axioms trim_far
end FourRanks.Three
