import Strategies
import Single
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-! Rank columns are A, B, C. Rows are ACB, BCA, CBA, ABC, BAC, CAB.
Build all six rows from the voter loss, with no table of prices as input. -/
noncomputable section
namespace FourRanks.Core

def vec {α : Type} (x y z : α) (i : Fin 3) : α :=
  match i.val with
  | 0 => x
  | 1 => y
  | _ => z

def vec6 {α : Type} (x y z r s t : α) (i : Fin 6) : α :=
  match i.val with
  | 0 => x
  | 1 => y
  | 2 => z
  | 3 => r
  | 4 => s
  | _ => t

def orders : Fin 6 → Fin 3 → ℕ :=
  (vec6 ((vec 1 3 2)) ((vec 3 1 2)) ((vec 3 2 1)) ((vec 1 2 3)) ((vec 2 1 3)) ((vec 2 3 1)))

theorem top_counts : ∀ i j, (top (orders i) j).card = orders i j := by decide

theorem at_or_above : ∀ i j k, k ∈ top (orders i) j ↔ orders i k ≤ orders i j := by decide

theorem complete_orders (r : Fin 3 → ℕ) (h : ∀ i, 1 ≤ r i ∧ r i ≤ 3)
    (hi : Function.Injective r) : ∃ j, r = orders j := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have n01 : r 0 ≠ r 1 := hi.ne (by decide)
  have n02 : r 0 ≠ r 2 := hi.ne (by decide)
  have n12 : r 1 ≠ r 2 := hi.ne (by decide)
  have hc : (r 0 = 1 ∧ r 1 = 3 ∧ r 2 = 2) ∨ (r 0 = 3 ∧ r 1 = 1 ∧ r 2 = 2) ∨
      (r 0 = 3 ∧ r 1 = 2 ∧ r 2 = 1) ∨ (r 0 = 1 ∧ r 1 = 2 ∧ r 2 = 3) ∨
      (r 0 = 2 ∧ r 1 = 1 ∧ r 2 = 3) ∨ (r 0 = 2 ∧ r 1 = 3 ∧ r 2 = 1) := by omega
  rcases hc with h|h|h|h|h|h
  · use 0; funext j; fin_cases j <;> simp [orders,vec,vec6,h]
  · use 1; funext j; fin_cases j <;> simp [orders,vec,vec6,h]
  · use 2; funext j; fin_cases j <;> simp [orders,vec,vec6,h]
  · use 3; funext j; fin_cases j <;> simp [orders,vec,vec6,h]
  · use 4; funext j; fin_cases j <;> simp [orders,vec,vec6,h]
  · use 5; funext j; fin_cases j <;> simp [orders,vec,vec6,h]

def K (a b c : ℝ) : Fin 6 → Fin 3 → ℝ :=
  (vec6 ((vec 0 (a+c/2) a)) ((vec (b+c/2) 0 b)) ((vec (c+b/2) c 0)) ((vec 0 a (a+b/2))) ((vec b 0 (b+a/2))) ((vec c (c+a/2) 0)))

set_option maxHeartbeats 1500000 in
theorem ballot_matrix (a b c : ℝ) : ballotGame orders (vec a b c) = K a b c := by
  funext i j
  simp only [ballotGame,entry,at_or_above,top_counts]
  fin_cases i <;> fin_cases j <;>
    simp [orders,K,vec,vec6,Fin.sum_univ_succ] <;> norm_num <;> ring

def win (a b c : ℝ) : Fin 3 → ℝ :=
  (vec (x₁ a b c / Z a b) (x₂ a b / Z a b) (x₃ a c / Z a b))

def freq (a b c : ℝ) : Fin 6 → ℝ :=
  (vec6 (y₁ a / Z a b) (y₂ a c / Z a b) (y₃ a b c / Z a b) 0 0 0)

variable {a b c : ℝ}

theorem lotteries (t : Triangle a b c) :
    lottery (vec a b c) ∧ lottery (win a b c) ∧ lottery (freq a b c) := by
  obtain ⟨ha,hb,hc⟩ := abc_pos t
  obtain ⟨h1,h2,h3⟩ := x_positive t
  obtain ⟨h4,h5,h6⟩ := y_positive t
  obtain ⟨hx,hy,_⟩ := identities t
  have hz := z_pos t
  refine ⟨⟨fun i => ?_,?_⟩,⟨fun i => ?_,?_⟩,⟨fun i => ?_,?_⟩⟩
  · fin_cases i <;> simp [vec] <;> positivity
  · simpa [Fin.sum_univ_succ,add_assoc,vec] using t.total
  · fin_cases i <;> simp [win,vec] <;> positivity
  · simpa [win,vec, Fin.sum_univ_succ,← add_div,← add_assoc,hx] using div_self hz.ne'
  · fin_cases i <;> simp [freq,vec6] <;> positivity
  · simpa [freq,vec6,Fin.sum_univ_succ,← add_div,← add_assoc,hy] using div_self hz.ne'

#print axioms complete_orders
#print axioms ballot_matrix
#print axioms lotteries
end FourRanks.Core
