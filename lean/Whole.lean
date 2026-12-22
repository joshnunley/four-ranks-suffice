import Single
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! Integer counts versus arbitrary ballot distributions. Round each
coordinate upward. The relative increase in mass is at most |V|/N.
Nonnegativity avoids any continuity assumption on the election rule. -/
open Finset
noncomputable section
namespace FourRanks
variable {V A : Type} [Fintype V] [Fintype A] [DecidableEq A]

def volume (k : V → ℕ) : ℝ := ∑ i, (k i : ℝ)
def shares (k : V → ℕ) (i : V) := (k i : ℝ) / volume k

theorem whole_lottery (k : V → ℕ) (hk : 0 < volume k) : lottery (shares k) := by
  constructor
  · intro i; exact div_nonneg (Nat.cast_nonneg _) hk.le
  · unfold shares
    rw [← sum_div]
    exact div_self hk.ne'

theorem round_up {v : V → ℝ} (hv : lottery v) {N : ℝ} (hN : 0 < N) :
    ∃ k : V → ℕ, (∀ i, N*v i ≤ (k i : ℝ)) ∧ N ≤ volume k ∧
      volume k ≤ N + Fintype.card V := by
  let k (i : V) := ⌈N*v i⌉₊
  have h₁ (i : V) : N*v i ≤ (k i : ℝ) := Nat.le_ceil _
  have h₂ (i : V) : (k i : ℝ) ≤ N*v i+1 :=
    (Nat.ceil_lt_add_one (mul_nonneg hN.le (hv.1 i))).le
  refine ⟨k,h₁,?_,?_⟩
  · simpa only [volume,← mul_sum,hv.2,mul_one] using
      sum_le_sum (s := univ) fun i _ => h₁ i
  · simpa only [volume,sum_add_distrib,← mul_sum,hv.2,mul_one,sum_const,card_univ,
      nsmul_eq_mul] using sum_le_sum (s := univ) fun i _ => h₂ i

variable (rank : V → A → ℕ)

def finiteGuarantee (b : ℝ) : Prop :=
  ∀ k, 0 < volume k → ∃ p, lottery p ∧
    ∀ a u, (∀ i, admissible (rank i) (u i)) → regret (shares k) p u a ≤ b

omit [Fintype V] in
theorem charge_nonneg {p : A → ℝ} (hp : lottery p) (i : V) (a : A) :
    0 ≤ ∑ j, p j * entry (rank i) a j := by
  refine sum_nonneg fun j _ => mul_nonneg (hp.1 j) ?_
  unfold entry
  split
  · exact le_rfl
  · exact (one_div_pos.mpr (card_pos _ _)).le

theorem rounding_row (a : A) {p : A → ℝ} (hp : lottery p)
    {v : V → ℝ} {N : ℝ} {k : V → ℕ} (hk : 0 < volume k)
    (h : ∀ i, N*v i ≤ (k i : ℝ)) :
    N*row (matrix rank v) a p ≤ volume k * row (matrix rank (shares k)) a p := by
  rw [row_average,row_average,mul_sum,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_assoc,← mul_assoc,shares,mul_div_cancel₀ _ hk.ne']
  exact mul_le_mul_of_nonneg_right (h i) (charge_nonneg rank hp i a)

variable [Nonempty A]

theorem real_of_whole {b : ℝ} (hb : 0 ≤ b) (h : finiteGuarantee rank b) :
    universal rank b := by
  intro v hv
  obtain ⟨p,q,hp,hq,_,h₂,hu,_⟩ := profile_program rank v hv
  refine ⟨p,hp,fun a u hU => (hu a u hU).trans ?_⟩
  let val := form (matrix rank v) q p
  by_contra! he
  have hg : 0 < val-b := sub_pos.mpr he
  let N := ((Fintype.card V : ℝ)*b+1)/(val-b)
  have hn : 0 < N := by unfold N; positivity
  obtain ⟨k,hk,hl,hh⟩ := round_up hv hn
  have hvk := hn.trans_le hl
  obtain ⟨p',hp',h'⟩ := h k hvk
  have ht : N*val ≤ (N+Fintype.card V)*b := by
    refine (mul_le_mul_of_nonneg_left (h₂ p' hp') hn.le).trans ?_
    obtain ⟨i,hi⟩ := some_row (matrix rank v) q p' hq
    refine (mul_le_mul_of_nonneg_left hi hn.le).trans ?_
    refine (rounding_row rank i hp' hvk hk).trans ?_
    rw [← regret_eq rank (shares k) hp']
    exact (mul_le_mul_of_nonneg_left (h' i _ (fun j => level_ok _ _)) hvk.le).trans
      (mul_le_mul_of_nonneg_right hh hb)
  have hx : N*(val-b) = (Fintype.card V : ℝ)*b+1 := div_mul_cancel₀ _ hg.ne'
  linarith only [hx,ht]

theorem integer_ballots [Nonempty V] {b : ℝ} (hb : 0 ≤ b) :
    finiteGuarantee rank b ↔ response rank b := by
  rw [← single_ballot]
  exact ⟨real_of_whole rank hb,fun h k hk => h _ (whole_lottery k hk)⟩

#print axioms round_up
#print axioms rounding_row
#print axioms real_of_whole
#print axioms integer_ballots
end FourRanks
