import InsertOut

/-! The active part only needs the ranks of the first two active names
and whether the third is tied with the second. -/
noncomputable section
namespace FourRanks.Core.Insert
open Finset
variable {A : Type} [Fintype A] [DecidableEq A] {S : Finset A}
  {i j k x : A} {r : A → ℕ} {q p : A → ℝ} {g : ℝ}

def inside (S : Finset A) (r : A → ℕ) (q p : A → ℝ) :=
  ∑ x ∈ S, q x * rowMean (entry r) p x

private theorem shrink {d m : ℕ} {b x : ℝ} (h : x ≤ b / d) (hb : 0 ≤ b)
    (hm : 1 ≤ m) (hd : m ≤ d) : x ≤ b / m :=
  h.trans (div_le_div_of_nonneg_left hb (by exact_mod_cast hm) (by exact_mod_cast hd))

theorem Ready.lead (s : Ready S q p g) (l : List3 S i j k) {m : ℕ} (hm : 1 ≤ m)
    (hi : m ≤ pos r i) : rowMean (entry r) p i ≤ (p j+p k) / m := by
  apply shrink _ (add_nonneg (s.play.1 _) (s.play.1 _)) hm hi
  rw [s.row l,show after r p i i = 0 by simp [after],zero_add]
  exact div_le_div_of_nonneg_right (add_le_add (after_le r s.play _ _)
    (after_le r s.play _ _)) (by positivity)

theorem Ready.middle (s : Ready S q p g) (l : List3 S i j k) {m : ℕ} (hm : 1 ≤ m)
    (a : pos r i < pos r j) (hj : m ≤ pos r j) :
    rowMean (entry r) p j ≤ p k / m := by
  apply shrink _ (s.play.1 _) hm hj
  rw [s.row l,show after r p j i = 0 by simp [after,a],
    show after r p j j = 0 by simp [after],zero_add,zero_add]
  exact div_le_div_of_nonneg_right (after_le r s.play _ _) (by positivity)

theorem Ready.last (s : Ready S q p g) (l : List3 S i j k)
    (a : pos r i < pos r k) (b : pos r j < pos r k) : rowMean (entry r) p k = 0 := by
  rw [s.row l]
  simp [after,a,b]

theorem Ready.strict (s : Ready S q p g) (l : List3 S i j k)
    (a : pos r i < pos r j) (b : pos r j < pos r k)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hi : m ≤ pos r i) (hj : n ≤ pos r j) :
    inside S r q p ≤ q i * ((p j+p k)/m) + q j * (p k/n) := by
  rw [inside,l.sum,s.last l (a.trans b) b,mul_zero,add_zero]
  exact add_le_add (mul_le_mul_of_nonneg_left (s.lead l hm hi) (s.rival _))
    (mul_le_mul_of_nonneg_left (s.middle l hn a hj) (s.rival _))

theorem Ready.tied (s : Ready S q p g) (l : List3 S i j k)
    (hr : Late r) (a : pos r i < pos r j) (b : pos r j = pos r k)
    {m : ℕ} (hm : 1 ≤ m) (hi : m ≤ pos r i) :
    inside S r q p ≤ q i * ((p j+p k)/m) + (q j * p k + q k * p j)/5 := by
  have ej := hr j k l.jk b
  have ek := hr k j l.jk.symm b.symm
  have z := mul_le_mul_of_nonneg_left (s.middle l (by decide : 1 ≤ 5) a ej) (s.rival j)
  have y := mul_le_mul_of_nonneg_left (s.middle l.flip (by decide : 1 ≤ 5) (a.trans_eq b) ek) (s.rival k)
  rw [inside,l.sum,add_assoc]
  apply add_le_add (mul_le_mul_of_nonneg_left (s.lead l hm hi) (s.rival _))
  norm_num at z y
  linarith

theorem Ready.deep (s : Ready S q p g) (l : List3 S i j k) (hi : 5 ≤ pos r i) :
    q i * rowMean (entry r) p i ≤ (q i - 11/50 * p i)/5 := by
  have e := mul_le_mul_of_nonneg_left (s.lead l (by decide : 1 ≤ 5) hi) (s.rival i)
  norm_num at e
  rw [show p j+p k = 1-p i by linarith [s.sum l]] at e
  linarith only [e,mul_le_mul_of_nonneg_right (s.active i l.mem.1).1 (s.play.1 i)]

theorem Ready.all_deep (s : Ready S q p g) (l : List3 S i j k) (hi : 5 ≤ pos r i)
    (hj : 5 ≤ pos r j) (hk : 5 ≤ pos r k) : inside S r q p ≤ 156/1000 := by
  have m := s.mass
  rw [l.sum] at m
  rw [inside,l.sum]
  linarith only [s.deep l hi,s.deep l.turn hj,s.deep l.turn.turn hk,s.sum l,m]

theorem Ready.ordinary (s : Ready S q p g) (l : List3 S i j k) (hr : Late r)
    (hi : pos r i = 1) (hj : pos r j = 2) (hg : Sharp g) : out S r q p g ≤ 0 := by
  refine sum_nonpos fun x hx => mul_nonpos_of_nonneg_of_nonpos (s.rival x) (sub_nonpos.mpr ?_)
  have n := mem_compl.mp hx
  have a := hr.apart l n (by omega)
  have b := hr.apart l.turn n (by omega)
  have e := pos_one r x
  have f := shrink (s.behind_two l (show pos r i < pos r x by omega)
      (show pos r j < pos r x by omega)) (s.play.1 _) (by decide : 1 ≤ 3) (by omega)
  norm_num at f
  linarith [s.cap k,hg.low]

#print axioms Ready.strict
#print axioms Ready.tied
#print axioms Ready.ordinary
end FourRanks.Core.Insert
