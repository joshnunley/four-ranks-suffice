import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Eighteen inequalities for the second response, in homogeneous
coordinates on a sorted triple. Each is checked as a polynomial identity
and nonnegativity of monomials. -/
noncomputable section
namespace FourRanks.Core.Insert

/-- Dual conditions for the two possible positive outsider excesses
when the first reported name is active and the second is an outsider. -/
structure Allow (L V h : ℝ) : Prop where
  none : L ≤ h
  one : L + 3/34 * (V/2-h) ≤ h
  both : L + 3/34 * (V/2-h) + 3/34 * (V/3-h) ≤ h

/-- Use the strict-order bound if the last two names are distinct in rank.
Use the tied-tail bound otherwise. -/
def Pair (i j k v w z scale : ℝ) : Prop :=
  Allow (i*(v+w) + j*w/3) ((v+w)*scale) (267/1000*z) ∧
  Allow (i*(v+w) + (j*w + k*v)/5) ((v+w)*scale) (274/1000*z)

namespace Hom
def A (s t r : ℝ) := s/3 + t*(14/25) + r*(39/100)
def B (s t r : ℝ) := s/3 + t*(11/50) + r*(39/100)
def C (s t r : ℝ) := s/3 + t*(11/50) + r*(11/50)
def H (s t r : ℝ) := s+t+r
def U (s t r : ℝ) := A s t r * (H s t r-A s t r) - B s t r * C s t r / 2
def V (s t r : ℝ) := ((A s t r)^2 - A s t r * H s t r - (B s t r)^2 +
  2*B s t r * H s t r) / 2
def W (s t r : ℝ) := (2*(A s t r)^2 + A s t r * C s t r - 2*A s t r * H s t r +
  3*C s t r * H s t r)/4
def Z (s t r : ℝ) := (U s t r + V s t r + W s t r) * H s t r

variable {s t r : ℝ}

set_option maxHeartbeats 6000000 in
theorem firstA (hs : 0 ≤ s) (ht : 0 ≤ t) (hr : 0 ≤ r) (he : H s t r = 1) :
    Pair (A s t r) (C s t r) (B s t r) (W s t r) (V s t r) (Z s t r) (H s t r) := by
  unfold Pair
  constructor <;> constructor
  all_goals rw [← sub_nonneg]
  rotate_left 1
  · have lift (x : ℝ) (h : 0 ≤ x * H s t r ^ 2) : 0 ≤ x := by simpa [he] using h
    apply lift
    unfold Z U V W A B C H
    ring_nf
    positivity
  all_goals unfold Z U V W A B C H; ring_nf; positivity

set_option maxHeartbeats 6000000 in
theorem firstB (hs : 0 ≤ s) (ht : 0 ≤ t) (hr : 0 ≤ r) :
    Pair (B s t r) (C s t r) (A s t r) (W s t r) (U s t r) (Z s t r) (H s t r) := by
  unfold Pair
  constructor <;> constructor
  all_goals rw [← sub_nonneg]
  all_goals unfold Z U V W A B C H; ring_nf; positivity

set_option maxHeartbeats 6000000 in
theorem firstC (hs : 0 ≤ s) (ht : 0 ≤ t) (hr : 0 ≤ r) (he : H s t r = 1) :
    Pair (C s t r) (B s t r) (A s t r) (V s t r) (U s t r) (Z s t r) (H s t r) := by
  unfold Pair
  constructor <;> constructor
  all_goals rw [← sub_nonneg]
  rotate_left 4
  · have lift (x : ℝ) (h : 0 ≤ x * H s t r ^ 1) : 0 ≤ x := by simpa [he] using h
    apply lift
    unfold Z U V W A B C H
    ring_nf
    positivity
  all_goals unfold Z U V W A B C H; ring_nf; positivity
end Hom
end FourRanks.Core.Insert
