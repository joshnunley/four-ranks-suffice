import Profile

/-! Universal guarantees reduce to answering one rival lottery, using
one common winner lottery for all possible ballots. The equivalence is
for arbitrary distributions on a finite ballot set, as in Lemma 1. -/
open Finset
noncomputable section
namespace FourRanks
variable {A V : Type} [Fintype A] [Fintype V] [DecidableEq A]
  (rank : V → A → ℕ)

def ballotGame (q : A → ℝ) (i : V) (j : A) :=
  ∑ a, q a * entry (rank i) a j

theorem payoff_switch (v : V → ℝ) (p q : A → ℝ) :
    form (matrix rank v) q p = form (ballotGame rank q) v p := by
  simp only [matrix, ballotGame, form, mul_sum]
  conv_lhs =>
    arg 2; ext a; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp only [mul_left_comm, mul_comm]

omit [Fintype V] in
theorem ballot_row (i : V) (p q : A → ℝ) :
    row (ballotGame rank q) i p = form (entry (rank i)) q p := by
  simp only [row, ballotGame, form, mul_sum]
  rw [sum_comm]
  simp only [mul_assoc, mul_left_comm]

def universal (b : ℝ) : Prop :=
  ∀ v, lottery v → ∃ p, lottery p ∧
    ∀ a u, (∀ i, admissible (rank i) (u i)) → regret v p u a ≤ b

def response (b : ℝ) : Prop :=
  ∀ q, lottery q → ∃ p, lottery p ∧ ∀ i, form (entry (rank i)) q p ≤ b

theorem weighted_le {B : Type} [Fintype B] (K : V → B → ℝ) (v : V → ℝ)
    (p : B → ℝ) (hv : lottery v) {b : ℝ} (h : ∀ i, row K i p ≤ b) :
    form K v p ≤ b := by
  rw [by_rows]
  calc
    _ ≤ ∑ i, v i * b :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hv.1 i)
    _ = b := by rw [← sum_mul, hv.2, one_mul]

variable [Nonempty A]

theorem universal_of_response {b : ℝ} (h : response rank b) : universal rank b := by
  intro v hv
  obtain ⟨p,q,hp,hq,_,h₂,hu,_⟩ := profile_program rank v hv
  obtain ⟨p',hp',h'⟩ := h q hq
  refine ⟨p,hp,fun a u hU => (hu a u hU).trans ((h₂ _ hp').trans ?_)⟩
  rw [payoff_switch]
  apply weighted_le _ _ _ hv
  intro i
  rw [ballot_row]
  exact h' i

theorem single_ballot [Nonempty V] {b : ℝ} :
    universal rank b ↔ response rank b := by
  classical
  refine ⟨?_, universal_of_response rank⟩
  intro h q hq
  obtain ⟨p,v,hp,hv,h₁,h₂⟩ := finite_game (ballotGame rank q)
  obtain ⟨p',hp',h'⟩ := h v hv
  refine ⟨p,hp,fun i => ?_⟩
  rw [← ballot_row rank, ← pure_row]
  refine (h₁ _ (point_ok i)).trans ((h₂ _ hp').trans ?_)
  rw [← payoff_switch]
  apply weighted_le _ _ _ hq
  intro a
  rw [← regret_eq rank v hp']
  exact h' a _ (fun i => level_ok (rank i) a)

#print axioms universal_of_response
#print axioms single_ballot
end FourRanks
