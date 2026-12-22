import ThreeFormula

/-! The finite computation behind the rounding estimates for fewer than 256
voters. For each size a short list of count vectors is tried and the integer
formula is evaluated by the Lean kernel. The list is the one in the paper:
counts near 0.4326 n and 0.3726 n, with at most three ballots of other orders. -/
open Finset
noncomputable section
namespace FourRanks

/-- The count vectors tried for n voters. -/
def trials (n : ℕ) : List (Fin 6 → ℕ) :=
  (List.range 4).flatMap fun x => (List.range 4).flatMap fun y => (List.range 2).flatMap fun s =>
    (List.range 3).map fun t =>
      let i := 4326 * n / 10000 + x - 1
      let l := 3726 * n / 10000 + y - 1
      Core.vec6 (i - s) l (n - i - l - t) s 0 t

/-- The vector has n voters and the formula applies to it. -/
def Usable (n : ℕ) (c : Fin 6 → ℕ) : Prop := voters3 c = n ∧ (∀ a, 0 ≤ rival c a) ∧ 0 < scale3 c

instance (n : ℕ) (c : Fin 6 → ℕ) : Decidable (Usable n c) := by unfold Usable; infer_instance

/-- The value V of the formula satisfies n² (g - V) ≤ 1. -/
def Close (n : ℕ) (c : Fin 6 → ℕ) : Prop :=
  n^2 * (27830159364469010 * scale3 c - 10^17 * cost3 c) ≤ 10^17 * scale3 c

/-- The value V exceeds 0.27821 and satisfies n (g - V) < 0.0043. -/
def Closer (n : ℕ) (c : Fin 6 → ℕ) : Prop :=
  27821 * scale3 c < 100000 * cost3 c ∧
    10000 * (n * (27830159364469010 * scale3 c - 10^17 * cost3 c)) < 43 * (10^17 * scale3 c)

instance (n : ℕ) (c : Fin 6 → ℕ) : Decidable (Close n c) := by unfold Close; infer_instance
instance (n : ℕ) (c : Fin 6 → ℕ) : Decidable (Closer n c) := by unfold Closer; infer_instance

theorem close_check : ∀ n ∈ List.range' 27 229, ∃ c ∈ trials n, Usable n c ∧ Close n c := by
  decide +kernel

theorem closer_check : ∀ n ∈ List.range' 35 221, ∃ c ∈ trials n, Usable n c ∧ Closer n c := by
  decide +kernel

#print axioms close_check
#print axioms closer_check
end FourRanks
