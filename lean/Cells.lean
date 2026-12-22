import Sorted

/-! On one hull and one prefix, R indexes rivals, including any fresh
outsiders. C indexes possible winners, restricted to the retained names.
Integer Q is obtained with the same denominator at all vertices. -/
open Finset
namespace FourRanks
variable {A R C : Type} [Fintype A] [Fintype R] [Fintype C]

structure Cells (A R C : Type) where
  Q : A → R → ℕ
  w : A → A → C → ℕ
  price : R → C → ℕ

namespace Cells
variable (D : Cells A R C)

/-- Mass before summing permutations of a triple. -/
def mass (a b c : A) : ℕ :=
  (∑ i, D.Q a i) * (∑ j, D.w b c j)

/-- Loss in twelfths before summing permutations. -/
def loss (a b c : A) : ℕ :=
  ∑ i, ∑ j, D.Q a i * D.w b c j * D.price i j

/-- Positive diagonal data suffice. A single supported vertex contributes
a positive term to the threefold mean. -/
theorem pos_avg (t : A → ℝ) (ht : ∀ a, 0 ≤ t a) (hs : ∑ a, t a = 1)
    (hq : ∀ a, 0 < ∑ i, D.Q a i) (hw : ∀ a, 0 < ∑ j, D.w a a j) :
    0 < avg3 t (realTerm D.mass) := by
  have hx : ∃ a, 0 < t a := by
    by_contra! hn
    have hz := sum_nonpos (s := (univ : Finset A)) (f := t) (fun i _ => hn i)
    linarith
  obtain ⟨a, ha⟩ := hx
  have nn (i j k : A) : 0 ≤ t i * t j * t k * realTerm D.mass i j k :=
    mul_nonneg (mul_nonneg (mul_nonneg (ht i) (ht j)) (ht k)) (Nat.cast_nonneg _)
  have hp : 0 < realTerm D.mass a a a := by
    exact Nat.cast_pos.mpr (Nat.mul_pos (hq a) (hw a))
  unfold avg3
  refine sum_pos' (fun i _ => sum_nonneg fun j _ => sum_nonneg fun k _ => nn i j k)
    ⟨a, mem_univ _, ?_⟩
  refine sum_pos' (fun j _ => sum_nonneg fun k _ => nn a j k) ⟨a, mem_univ _, ?_⟩
  exact sum_pos' (fun k _ => nn a a k) ⟨a, mem_univ _, mul_pos (mul_pos (mul_pos ha ha) ha) hp⟩

variable [LinearOrder A]

/-- This is the finite predicate a checker must supply. No mixtures,
limits, real optimization, or ordered permutations are assumed. -/
structure Verified (r : A → ℕ) : Prop where
  symmetric : ∀ a b, D.w a b = D.w b a
  qpos : ∀ a, 0 < ∑ i, D.Q a i
  diagonal : ∀ a, 0 < ∑ j, D.w a a j
  tests : SortedTests D.mass D.loss r

theorem response {r : A → ℕ} (v : D.Verified r)
    (t : A → ℝ) (ht : ∀ a, 0 ≤ t a) (hs : ∑ a, t a = 1) :
    avg3 t (realTerm D.loss) / (12 * avg3 t (realTerm D.mass)) +
      (∑ a, t a * (r a : ℝ)) ^ 2 / (252 * avg3 t (realTerm D.mass)) ≤ 2/7 := by
  have hm : SymPair D.mass := by
    intro a b c
    unfold mass
    rw [v.symmetric b c]
  have hl : SymPair D.loss := by
    intro a b c
    unfold loss
    rw [v.symmetric b c]
  exact normalized_bound t _ _ _ ht hs (coefficient hm hl v.tests)
    (D.pos_avg t ht hs v.qpos v.diagonal)

#print axioms pos_avg
#print axioms response
end Cells
end FourRanks
