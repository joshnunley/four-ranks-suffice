import SmallElectorates
import Mathlib.NumberTheory.Real.Irrational

/-! The sharp constant is irrational, so no electorate of equal voters reaches it. -/
open Finset
noncomputable section
namespace FourRanks

/-- Five times the constant is a root of a monic integer polynomial but not an integer. -/
theorem sharp_irrational {g : ℝ} (hg : Core.Sharp g) : Irrational g := by
  rintro ⟨x,rfl⟩
  have zero := hg.zero
  have low := hg.low
  have high := hg.high
  unfold Core.g at zero
  -- write x = a / b in lowest terms and clear denominators
  have eq : 5*x^5 + 42*x^4 + 5348*x^3 + 93960*x^2 - 1728*x - 6912 = 0 := by exact_mod_cast zero
  have bn : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  have hx : x = x.num / x.den := (Rat.num_div_den x).symm
  have clear : 5 * x.num^5 = (x.den : ℤ) * (-(42*x.num^4) - 5348*x.num^3*x.den - 93960*x.num^2*x.den^2 +
      1728*x.num*x.den^3 + 6912*x.den^4) := by
    have : (5 * (x.num:ℚ)^5) = (x.den : ℚ) * (-(42*x.num^4) - 5348*x.num^3*x.den - 93960*x.num^2*x.den^2 +
        1728*x.num*x.den^3 + 6912*x.den^4) := by
      rw [hx] at eq
      field_simp at eq
      linear_combination eq
    exact_mod_cast this
  have cop : IsCoprime (x.den : ℤ) (x.num^5) :=
    (Int.isCoprime_iff_gcd_eq_one.mpr (by rw [Int.gcd_comm]; exact x.reduced)).pow_right
  have dvd : (x.den : ℤ) ∣ 5 := cop.dvd_of_dvd_mul_right ⟨_,clear⟩
  have dvd : x.den ∣ 5 := by exact_mod_cast dvd
  -- so 5 x is an integer between 1 and 2
  obtain ⟨c,hc⟩ := dvd
  have five : 5 * x = (x.num * c : ℤ) := by
    have h : (5:ℚ) = x.den * c := by exact_mod_cast hc
    push_cast
    rw [h]; nth_rw 2 [hx]
    field_simp
  have five : 5 * (x:ℝ) = (x.num * c : ℤ) := by exact_mod_cast five
  have a : (1:ℝ) < (x.num * c : ℤ) := by linarith
  have b : ((x.num * c : ℤ) : ℝ) < 2 := by linarith
  have a : 1 < x.num * c := by exact_mod_cast a
  have b : x.num * c < 2 := by exact_mod_cast b
  omega

variable {A V : Type} [Fintype A] [DecidableEq A] [Fintype V]

theorem matrix_rational {rank : V → A → ℕ} {k : V → ℕ} (a b : A) :
    ∃ x : ℚ, matrix rank (shares k) a b = x := by
  refine ⟨∑ i, (k i : ℚ) / (∑ j, k j : ℕ) * if b ∈ top (rank i) a then 0 else 1 / ((top (rank i) a).card : ℚ),?_⟩
  push_cast
  refine sum_congr rfl fun i _ => ?_
  rw [shares,volume,entry]
  split <;> simp

/-- Whole-number weights never give the sharp constant exactly. -/
theorem not_reached [Nonempty A] {g : ℝ} (hg : Core.Sharp g) {rank : V → A → ℕ}
    (h : ∀ i, Core.Insert.Permitted (rank i)) {k : V → ℕ} (hk : 0 < volume k) :
    loss rank (shares k) < g := by
  have hv := whole_lottery k hk
  refine lt_of_le_of_ne (loss_le_of_response hv (Core.Insert.common rank hg h)) fun e => ?_
  have s : Solve.Setting rank (shares k) (27821/100000) := ⟨hv,h,Or.inl rfl⟩
  obtain ⟨f,_,_,_,val,_⟩ := Solve.structure_theorem s (by rw [e]; linarith [hg.low]) hg
  choose M hM using matrix_rational (rank := rank) (k := k)
  have cast : Solve.sub rank (shares k) f = (Matrix.of fun a b => M (f a) (f b)).map (Rat.castHom ℝ) := by
    ext a b; simp [Solve.sub,Solve.core,hM]
  refine sharp_irrational hg ⟨(Matrix.of fun a b => M (f a) (f b)).det /
    ∑ a, ((Matrix.of fun a b => M (f a) (f b)).adjugate.mulVec 1) a,?_⟩
  rw [← e,val,cast,Solve.mass]
  have d : ((Matrix.of fun a b => M (f a) (f b)).map (Rat.castHom ℝ)).det =
      ((Matrix.of fun a b => M (f a) (f b)).det : ℝ) := (RingHom.map_det (Rat.castHom ℝ) _).symm
  have a : ((Matrix.of fun a b => M (f a) (f b)).map (Rat.castHom ℝ)).adjugate =
      (Matrix.of fun a b => M (f a) (f b)).adjugate.map (Rat.castHom ℝ) :=
    (RingHom.map_adjugate (Rat.castHom ℝ) _).symm
  rw [d,a]
  simp [Matrix.mulVec,dotProduct]

#print axioms sharp_irrational
#print axioms not_reached
end FourRanks
