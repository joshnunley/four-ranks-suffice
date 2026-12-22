import Ballots
import Mixture
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Sion

/-! Finite minimax without an LP or a numerical optimizer. -/
open Finset
noncomputable section
namespace FourRanks
variable {A : Type} [Fintype A] [Nonempty A]

omit [Nonempty A] in
theorem point_ok [DecidableEq A] (a : A) :
    lottery (fun j => if j = a then (1 : ℝ) else 0) := by
  constructor
  · intro j
    by_cases h : j = a <;> simp [h]
  · simp

theorem finite_game {B : Type} [Fintype B] [Nonempty B] (K : A → B → ℝ) :
    ∃ p q, lottery p ∧ lottery q ∧
      (∀ q', lottery q' → form K q' p ≤ form K q p) ∧
      (∀ p', lottery p' → form K q p ≤ form K q p') := by
  classical
  let S := stdSimplex ℝ B
  let T := stdSimplex ℝ A
  let f := fun p q => form K q p
  have h : S.Nonempty := by
    obtain ⟨a⟩ := ‹Nonempty B›
    exact ⟨_, point_ok a⟩
  have h' : T.Nonempty := by
    obtain ⟨a⟩ := ‹Nonempty A›
    exact ⟨_, point_ok a⟩
  have hs : Convex ℝ S := convex_stdSimplex ℝ B
  have ht : Convex ℝ T := convex_stdSimplex ℝ A
  have hk : IsCompact S := isCompact_stdSimplex ℝ B
  have ht' : IsCompact T := isCompact_stdSimplex ℝ A
  have lo (q : A → ℝ) (_ : q ∈ T) : LowerSemicontinuousOn (fun p => f p q) S := by
    have hc : Continuous (fun p => f p q) := by
      unfold f form
      exact continuous_finsetSum _ (fun _ _ => continuous_finsetSum _ fun j _ =>
        (continuous_const.mul (continuous_apply j)).mul continuous_const)
    exact hc.lowerSemicontinuous.lowerSemicontinuousOn S
  have hi (p : B → ℝ) (_ : p ∈ S) : UpperSemicontinuousOn (fun q => f p q) T := by
    have hc : Continuous (fun q => f p q) := by
      unfold f form
      exact continuous_finsetSum _ (fun i _ => continuous_finsetSum _ fun _ _ =>
        ((continuous_apply i).mul continuous_const).mul continuous_const)
    exact hc.upperSemicontinuous.upperSemicontinuousOn T
  have cv (q : A → ℝ) (_ : q ∈ T) : QuasiconvexOn ℝ S (fun p => f p q) := by
    refine ConvexOn.quasiconvexOn ⟨hs, ?_⟩
    intro x _ y _ a b _ _ _
    simp only [f, form, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, add_mul,
      sum_add_distrib, mul_sum, mul_assoc, mul_left_comm, le_refl]
  have cc (p : B → ℝ) (_ : p ∈ S) : QuasiconcaveOn ℝ T (fun q => f p q) := by
    refine ConcaveOn.quasiconcaveOn ⟨ht, ?_⟩
    intro x _ y _ a b _ _ _
    simp only [f, form, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
      sum_add_distrib, mul_sum, mul_assoc, le_refl]
  obtain ⟨p,hp,q,hq,hpq⟩ := Sion.exists_isSaddlePointOn (f := f) h hs hk lo cv ht h' ht' hi cc
  exact ⟨p,q,hp,hq,fun y hy => hpq p hp y hy,fun x hx => hpq x hx q hq⟩

#print axioms finite_game
end FourRanks
