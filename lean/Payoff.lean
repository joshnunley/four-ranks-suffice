import Prices
import Mixture

/-! Join the executable certificate to the regret matrix of the paper. -/
open Finset
namespace FourRanks.Cells
variable {a m n : ℕ}
variable (E : Cells (Fin a) (Fin m) (Fin n)) (r : Fin a → ℕ)
  (rank : Fin m → ℕ) (jmap : Fin n → Fin m)

def verify : Bool :=
  validTest rank && (decide (∀ i j, E.price i j = twelfths rank i (jmap j))) &&
    E.check r

theorem payoff (h : E.verify r rank jmap = true)
    (t : Fin a → ℝ) (ht : ∀ i, 0 ≤ t i) (hs : ∑ i, t i = 1) :
    form (fun i j => entry rank i (jmap j))
        (fun i => E.rivals t i / ∑ u, E.rivals t u)
        (fun j => E.wins t j / ∑ v, E.wins t v) +
      (∑ i, t i * (r i : ℝ)) ^ 2 / (252 * ((∑ u, E.rivals t u) * (∑ v, E.wins t v))) ≤
      2 / 7 := by
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at h
  have he : (fun i j => entry rank i (jmap j)) =
      (fun i j => (E.price i j : ℝ) / 12) := by
    funext i j
    rw [h.1.2 i j, price_entry rank h.1.1]
  rw [he]
  exact E.payoff_from_check r h.2 t ht hs

#print axioms payoff
end FourRanks.Cells
