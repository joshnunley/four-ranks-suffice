import Cells

/-! The same integer test can be evaluated as a Boolean and used as a
hypothesis in a proof. Evaluating it externally is a computation. -/
namespace FourRanks.Cells
open Finset
variable {a m n : ℕ} (D : Cells (Fin a) (Fin m) (Fin n)) (r : Fin a → ℕ)

/-- The actual executable test for one hull and one prefix. -/
def check : Bool :=
  decide ((∀ b c j, D.w b c j = D.w c b j) ∧
          (∀ i, 0 < ∑ j, D.Q i j) ∧
          (∀ i, 0 < ∑ j, D.w i i j) ∧
          (∀ i j k, i ≤ j → j ≤ k →
            7 * triple D.loss i j k + bonus r i j k ≤ 24 * triple D.mass i j k))

theorem check_iff : D.check r = true ↔ D.Verified r := by
  unfold check
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨hs, hq, hd, ht⟩
    exact ⟨fun i j => funext (hs i j), hq, hd, ht⟩
  · intro h
    exact ⟨fun i j => congrFun (h.symmetric i j), h.qpos, h.diagonal, h.tests⟩

theorem from_check (h : D.check r = true) (t : Fin a → ℝ)
    (ht : ∀ i, 0 ≤ t i) (hs : ∑ i, t i = 1) :
    avg3 t (realTerm D.loss) / (12 * avg3 t (realTerm D.mass)) +
      (∑ i, t i * (r i : ℝ)) ^ 2 / (252 * avg3 t (realTerm D.mass)) ≤ 2/7 :=
  D.response ((D.check_iff r).mp h) t ht hs

#print axioms check_iff
#print axioms from_check
end FourRanks.Cells
