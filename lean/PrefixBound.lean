import FullBallot

/-! Eliminate the first g reported weights by completing squares,
leaving only the omitted mass P. For g=4 charge the fourth mass
with a multiplier of 1/25 before dropping nonnegativity. -/
noncomputable section
namespace FourRanks
open Finset

def prefixBound : ℕ → ℝ → ℝ
  | 1, x => 28/25*x-x^2
  | 2, x => 196/625+17/50*x-7/16*x^2
  | 3, x => 1661/4375+89/525*x-17/63*x^2
  | 4, x => 4466/10625+37/425*x-209/1088*x^2
  | _, _ => 0

theorem prefix_le (R : ℕ → ℝ) (h0 : R 0 = 1) (h4 : R 4 ≤ R 3)
    {g : ℕ} (hg : g ≤ 4) : numFull R g ≤ prefixBound g (R g) := by
  have h1 : numFull R 1 ≤ prefixBound 1 (R 1) := by
    norm_num [numFull,prefixBound,h0]
    linarith only
  have h2 : numFull R 2 ≤ prefixBound 2 (R 2) := by
    rw [num_next]
    norm_num [prefixBound] at h1 ⊢
    linarith only [h1,sq_nonneg (R 1-14/25-R 2/4)]
  have h3 : numFull R 3 ≤ prefixBound 3 (R 3) := by
    rw [num_next]
    norm_num [prefixBound] at h2 ⊢
    linarith only [h2,sq_nonneg (7/8*R 2-17/50-R 3/3)]
  have h5 : numFull R 4 ≤ prefixBound 4 (R 4) := by
    rw [num_next]
    norm_num [prefixBound] at h3 ⊢
    linarith only [h3,h4,sq_nonneg (34/63*R 3-89/525-1/25-R 4/4)]
  rcases (show g=0 ∨ g=1 ∨ g=2 ∨ g=3 ∨ g=4 by omega) with rfl|rfl|rfl|rfl|rfl
  · simp [numFull,prefixBound]
  · exact h1
  · exact h2
  · exact h3
  · exact h5

def omitted (k : ℕ) (x : ℝ) := ((1-1/(k:ℝ))*x^2+3/25*((k:ℝ)-1)*x)/5

def required (g k : ℕ) := 27821/100000*(1+((g:ℝ)+(k:ℝ))*(3/25))

theorem extra_tail {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    {k : ℕ} (hk : 5 ≤ k) :
    omitted (k+1) x ≤ omitted k x + 1/150 + 3/125 := by
  have hp : 5 ≤ (k:ℝ) := by exact_mod_cast hk
  have hpos : 0 < (k:ℝ) := by linarith
  have he : 1/(k:ℝ)-1/((k:ℝ)+1) ≤ 1/30 := by
    field_simp
    nlinarith
  have he' := mul_le_mul_of_nonneg_right he (sq_nonneg x)
  unfold omitted
  push_cast
  linarith only [he',hx',mul_nonneg hx (sub_nonneg.mpr hx')]

theorem tail_five {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (g : ℕ)
    (h : y + omitted 5 x < required g 5) (n : ℕ) :
    y + omitted (n+5) x < required g (n+5) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    have hh := extra_tail hx hx' (k:=n+5) (by omega)
    rw [Nat.succ_add]
    unfold required at ih ⊢
    push_cast at ih ⊢
    linarith only [hh,ih]

#print axioms prefix_le
#print axioms extra_tail
#print axioms tail_five
end FourRanks
