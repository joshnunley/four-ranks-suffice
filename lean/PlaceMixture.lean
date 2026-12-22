import PlaceCost

/-! From the finitely many vertices of a polytope to all of its points.
Winner weights are quadratic in the coefficients of the point. -/
open Finset
noncomputable section
namespace FourRanks.Three
variable {H : Hull} {extremal : Bool} {t : Fin H.size → ℝ}

/-- Rival weights at the point with coefficients t. -/
def rivals (H : Hull) (t : Fin H.size → ℝ) (u : ℕ) : ℝ := ∑ i, t i * (H.rival i u : ℝ)

/-- Winner weights at the same point. -/
def winners (H : Hull) (t : Fin H.size → ℝ) (u : ℕ) : ℝ :=
  ∑ j, t j * ∑ k, t k * (H.win j k u : ℝ)

theorem mixture (cert : Certified H extremal) (ht : ∀ i, 0 ≤ t i) (hs : ∑ i, t i = 1)
    {a b c : ℕ} (h : Word H.names a b c) :
    7 * cost H.names (rivals H t) (winners H t) a b c + (∑ i, t i * (off extremal i : ℝ)) ^ 2 / 3 ≤
      24 * (mass H.names (rivals H t) a b c * ∑ u ∈ range H.names, winners H t u) := by
  let L (i j k : Fin H.size) := cost H.names (H.rival i) (H.win j k) a b c
  let M (i j k : Fin H.size) :=
    mass H.names (H.rival i) a b c * ∑ u ∈ range H.names, H.win j k u
  have hL : SymPair L := fun i j k => by simp only [L,H.win_comm j k]
  have hM : SymPair M := fun i j k => by simp only [M,H.win_comm j k]
  have tests : SortedTests M L fun i => off extremal i := fun i j k hij hjk =>
    cert.tests a b c h i j k hij hjk k.isLt
  have key := hull_bound t _ (realTerm M) (realTerm L) ht hs (coefficient hM hL tests)
  have eL : avg3 t (realTerm L) = cost H.names (rivals H t) (winners H t) a b c := by
    have h (y : ℕ → ℝ) : cost H.names y (winners H t) a b c =
        ∑ j, t j * ∑ k, t k * cost H.names y (fun v => (H.win j k v : ℝ)) a b c := by
      refine (cost_win univ t H.names (fun j v => ∑ k, t k * (H.win j k v : ℝ)) y a b c).trans ?_
      exact sum_congr rfl fun j _ => congrArg _ (cost_win _ _ _ _ _ _ _ _)
    refine Eq.trans ?_ (cost_rival univ t H.names (fun i v => (H.rival i v : ℝ)) _ a b c).symm
    simp only [h,realTerm,L,cost_cast,avg3,mul_sum,mul_assoc]
  have eM : avg3 t (realTerm M) =
      mass H.names (rivals H t) a b c * ∑ u ∈ range H.names, winners H t u := by
    have w : ∑ u ∈ range H.names, winners H t u =
        ∑ j, t j * ∑ k, t k * ((∑ u ∈ range H.names, H.win j k u : ℕ) : ℝ) := by
      simp only [winners,mul_sum,Nat.cast_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    rw [w,show mass H.names (rivals H t) a b c = _ from
      mass_sum univ t H.names (fun i v => (H.rival i v : ℝ)) a b c,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    simp only [realTerm,M,Nat.cast_mul,mass_cast]
    simp only [mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rwa [eL,eM] at key

theorem exists_pos (hs : ∑ i, t i = 1) : ∃ i, 0 < t i := by
  by_contra! h
  linarith [sum_nonpos fun i (_ : i ∈ univ) => h i]

theorem rivals_nonneg (ht : ∀ i, 0 ≤ t i) (u : ℕ) : 0 ≤ rivals H t u :=
  sum_nonneg fun i _ => mul_nonneg (ht i) (Nat.cast_nonneg _)

theorem winners_nonneg (ht : ∀ i, 0 ≤ t i) (u : ℕ) : 0 ≤ winners H t u :=
  sum_nonneg fun i _ => mul_nonneg (ht i) (sum_nonneg fun j _ => mul_nonneg (ht j) (Nat.cast_nonneg _))

theorem winners_inside (cert : Certified H extremal) {u : ℕ} (hu : H.names ≤ u) :
    winners H t u = 0 := by
  simp [winners,cert.inside _ _ u hu]

theorem rivals_blank (cert : Certified H extremal) : rivals H t (H.names + 1) = 0 := by
  simp [rivals,cert.blank]

theorem winners_pos (cert : Certified H extremal) (ht : ∀ i, 0 ≤ t i) (hs : ∑ i, t i = 1) :
    0 < ∑ u ∈ range H.names, winners H t u := by
  obtain ⟨i,hi⟩ := exists_pos hs
  have term (u : ℕ) : t i * (t i * (H.win i i u : ℝ)) ≤ winners H t u := by
    have nn (j k : Fin H.size) : 0 ≤ t k * (H.win j k u : ℝ) :=
      mul_nonneg (ht k) (Nat.cast_nonneg _)
    refine (mul_le_mul_of_nonneg_left
      (single_le_sum (f := fun k => t k * (H.win i k u : ℝ)) (fun k _ => nn i k) (mem_univ i)) (ht i)).trans ?_
    exact single_le_sum (f := fun j => t j * ∑ k, t k * (H.win j k u : ℝ))
      (fun j _ => mul_nonneg (ht j) (sum_nonneg fun k _ => nn j k)) (mem_univ i)
  refine lt_of_lt_of_le ?_ (sum_le_sum fun u _ => term u)
  rw [← mul_sum,← mul_sum]
  have : (0 : ℝ) < ∑ u ∈ range H.names, (H.win i i u : ℝ) := by
    exact_mod_cast cert.win_pos i i.isLt
  positivity

#print axioms mixture
#print axioms winners_pos
end FourRanks.Three
