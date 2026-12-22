import PlaceEnds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases

/-! Elementary bounds for the first response with threshold 1/12 when it has
at most three or at least nine active names. The bound 571/2000 is below 2/7.
The hints complete squares at the maximum of each concave quadratic. -/
noncomputable section
namespace FourRanks.Three
variable {z₁ z₂ z₃ s₁ s₂ s₃ B : ℝ}

/-- Payoff of the reported names minus 571/2000 times their removed weights.
Name i has winner weight z and rival weight z + s, where s is at most 1/12. -/
def shownPart (z₁ z₂ z₃ s₁ s₂ s₃ : ℝ) : ℝ :=
  (z₁ + s₁) * (1 - z₁) + (z₂ + s₂) * (1 - z₁ - z₂) / 2 + (z₃ + s₃) * (1 - z₁ - z₂ - z₃) / 3 -
    571/2000 * (s₁ + s₂ + s₃)

/-- The same for l active unreported names of total winner weight P. -/
def hiddenPart (l : ℕ) (P : ℝ) : ℝ :=
  ((1 - 1 / (l : ℝ)) * P ^ 2 + 1/12 * ((l : ℝ) - 1) * P) / 4 - 571/2000 * ((l : ℝ) / 12)

/-- The removed weight is 1/12 for an active name and at most that otherwise. -/
def Removed (z s : ℝ) : Prop := 0 ≤ s ∧ s ≤ 1/12 ∧ (0 < z → s = 1/12)

/-- An extreme case of Removed. -/
def Corner (z s : ℝ) : Prop := s = 1/12 ∨ s = 0 ∧ z = 0

theorem corners (h₁ : 0 ≤ z₁) (h₂ : 0 ≤ z₂) (h₃ : 0 ≤ z₃) (r₁ : Removed z₁ s₁) (r₂ : Removed z₂ s₂)
    (r₃ : Removed z₃ s₃)
    (h : ∀ s₂ s₃, Corner z₂ s₂ → Corner z₃ s₃ → shownPart z₁ z₂ z₃ (1/12) s₂ s₃ ≤ B) :
    shownPart z₁ z₂ z₃ s₁ s₂ s₃ ≤ B := by
  have a₁ : shownPart z₁ z₂ z₃ s₁ s₂ s₃ ≤ shownPart z₁ z₂ z₃ (1/12) s₂ s₃ := by
    rcases h₁.eq_or_lt with e|p
    · rw [← e]; unfold shownPart; linarith [r₁.2.1]
    · rw [r₁.2.2 p]
  have a₃ (t₂) (ht : Corner z₂ t₂) : shownPart z₁ z₂ z₃ (1/12) t₂ s₃ ≤ B := by
    rcases h₃.eq_or_lt with e|p
    · have f (s) : shownPart z₁ z₂ z₃ (1/12) t₂ s = shownPart z₁ z₂ z₃ (1/12) t₂ 0 +
          s * ((1 - z₁ - z₂ - z₃) / 3 - 571/2000) := by unfold shownPart; ring
      rw [f]
      exact line r₃.1 r₃.2.1 (h _ _ ht (Or.inr ⟨rfl,e.symm⟩)) (by rw [← f]; exact h _ _ ht (Or.inl rfl))
    · rw [r₃.2.2 p]; exact h _ _ ht (Or.inl rfl)
  refine a₁.trans ?_
  rcases h₂.eq_or_lt with e|p
  · have f (s) : shownPart z₁ z₂ z₃ (1/12) s s₃ = shownPart z₁ z₂ z₃ (1/12) 0 s₃ +
        s * ((1 - z₁ - z₂) / 2 - 571/2000) := by unfold shownPart; ring
    rw [f]
    exact line r₂.1 r₂.2.1 (a₃ _ (Or.inr ⟨rfl,e.symm⟩)) (by rw [← f]; exact a₃ _ (Or.inl rfl))
  · rw [r₂.2.2 p]; exact a₃ _ (Or.inl rfl)

/-- Beyond nine unreported names each further one lowers the bound. -/
theorem hidden_le {l : ℕ} (hl : 9 ≤ l) {P : ℝ} (h0 : 0 ≤ P) (h1 : P ≤ 1) :
    hiddenPart l P ≤ hiddenPart 9 P := by
  rcases hl.eq_or_lt with rfl|hl
  · rfl
  have hl' : (10 : ℝ) ≤ l := by exact_mod_cast hl
  have e : 1/9 - 1/(l:ℝ) ≤ ((l:ℝ) - 9) / 90 := by
    rw [div_sub_div _ _ (by norm_num) (by positivity),div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have sq : P ^ 2 ≤ 1 := pow_le_one₀ h0 h1
  have e₁ := mul_le_mul_of_nonneg_right e (sq_nonneg P)
  have e₂ := mul_le_mul_of_nonneg_left sq (show 0 ≤ ((l:ℝ) - 9) / 90 by linarith)
  have e₃ := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (l:ℝ) - 9 by linarith)
  unfold hiddenPart
  push_cast
  linarith

variable (h₁ : 0 ≤ z₁) (h₂ : 0 ≤ z₂) (h₃ : 0 ≤ z₃) (hs : z₁ + z₂ + z₃ ≤ 1)
include h₁ h₂ h₃ hs

/-- The table for 0, 1, 7, 8 and 9 active unreported names. -/
theorem table {l : ℕ} (hl : l = 0 ∧ z₁ + z₂ + z₃ = 1 ∨ l = 1 ∨ l = 7 ∨ l = 8 ∨ l = 9)
    (c₂ : Corner z₂ s₂) (c₃ : Corner z₃ s₃) :
    shownPart z₁ z₂ z₃ (1/12) s₂ s₃ + hiddenPart l (1 - z₁ - z₂ - z₃) ≤ 571/2000 := by
  have sq0 (e : z₁ + z₂ + z₃ = 1) : (1 - z₁ - z₂ - z₃) ^ 2 = 0 := by
    rw [show 1 - z₁ - z₂ - z₃ = 0 by linarith]; norm_num
  unfold shownPart hiddenPart
  rcases c₂ with rfl|⟨rfl,rfl⟩ <;> rcases c₃ with rfl|⟨rfl,rfl⟩ <;>
    rcases hl with ⟨rfl,hl⟩|rfl|rfl|rfl|rfl <;> norm_num
  · linarith [sq0 hl, sq_nonneg (z₁ + 1/4*z₂ + 1/6*z₃ - 497/1000), sq_nonneg (z₂ + 2/7*z₃ - 47/125),
      sq_nonneg (z₃ - 357/1000)]
  · linarith [sq_nonneg (z₁ + 1/4*z₂ + 1/6*z₃ - 53/125), sq_nonneg (z₂ + 2/7*z₃ - 1/4),
      sq_nonneg (z₃ - 189/1000)]
  · linarith [sq_nonneg (z₁ + 1/22*z₂ - 2/33*z₃ - 187/1000), sq_nonneg (z₂ - 4/25*z₃), sq_nonneg z₃]
  · linarith [sq_nonneg (z₁ + 1/25*z₂ - 1/15*z₃ - 169/1000), sq_nonneg (z₂ - 5/28*z₃), sq_nonneg z₃]
  · linarith [sq_nonneg (z₁ + 1/28*z₂ - 1/14*z₃ - 19/125), sq_nonneg (z₂ - 6/31*z₃), sq_nonneg z₃]
  · linarith [sq0 hl, sq_nonneg (z₁ + 1/4*z₂ - 297/500), sq_nonneg (z₂ - 271/500)]
  · linarith [sq_nonneg (z₁ + 1/4*z₂ - 219/500), sq_nonneg (z₂ - 137/500)]
  · linarith [sq_nonneg (z₁ + 1/22*z₂ - 41/200), sq_nonneg z₂]
  · linarith [sq_nonneg (z₁ + 1/25*z₂ - 187/1000), sq_nonneg z₂]
  · linarith [sq_nonneg (z₁ + 1/28*z₂ - 17/100), sq_nonneg z₂]
  · linarith [sq0 hl, sq_nonneg (z₁ + 1/6*z₃ - 549/1000), sq_nonneg (z₃ - 271/500)]
  · linarith [sq_nonneg (z₁ + 1/6*z₃ - 111/250), sq_nonneg (z₃ - 129/500)]
  · linarith [sq_nonneg (z₁ - 2/33*z₃ - 213/1000), sq_nonneg z₃]
  · linarith [sq_nonneg (z₁ - 1/15*z₃ - 49/250), sq_nonneg z₃]
  · linarith [sq_nonneg (z₁ - 1/14*z₃ - 179/1000), sq_nonneg z₃]
  · linarith [sq0 hl, sq_nonneg (z₁ - 1)]
  · linarith [sq_nonneg (z₁ - 229/500)]
  · linarith [sq_nonneg (z₁ - 231/1000)]
  · linarith [sq_nonneg (z₁ - 213/1000)]
  · linarith [sq_nonneg (z₁ - 49/250)]

/-- With two unreported active names at most one reported name is active. -/
theorem table_two (one : z₂ = 0 ∧ z₃ = 0 ∨ z₁ = 0 ∧ z₃ = 0 ∨ z₁ = 0 ∧ z₂ = 0)
    (c₂ : Corner z₂ s₂) (c₃ : Corner z₃ s₃) :
    shownPart z₁ z₂ z₃ (1/12) s₂ s₃ + hiddenPart 2 (1 - z₁ - z₂ - z₃) ≤ 571/2000 := by
  have a := sq_nonneg (z₁ - 1/3)
  have a' := sq_nonneg (z₁ - 2/5)
  have b := sq_nonneg (z₂ - 1/3)
  have b' := sq_nonneg (z₂ - 1/2)
  have c := sq_nonneg z₃
  have c' := sq_nonneg (z₃ - 1/3)
  unfold shownPart hiddenPart
  rcases one with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases c₂ with rfl|⟨rfl,_⟩ <;>
    rcases c₃ with rfl|⟨rfl,_⟩ <;> norm_num at a a' b b' c c' ⊢ <;> linarith

/-- The three reported names together with l unreported active ones. -/
theorem far {l : ℕ} (r₁ : Removed z₁ s₁) (r₂ : Removed z₂ s₂) (r₃ : Removed z₃ s₃)
    (h0 : l = 0 → z₁ + z₂ + z₃ = 1)
    (count : (if 0 < z₁ then 1 else 0) + (if 0 < z₂ then 1 else 0) + (if 0 < z₃ then 1 else 0) + l < 4 ∨
      8 < (if 0 < z₁ then 1 else 0) + (if 0 < z₂ then 1 else 0) + (if 0 < z₃ then 1 else 0) + l) :
    shownPart z₁ z₂ z₃ s₁ s₂ s₃ + hiddenPart l (1 - z₁ - z₂ - z₃) ≤ 571/2000 := by
  have easy (k) (hk : k = 0 ∧ z₁ + z₂ + z₃ = 1 ∨ k = 1 ∨ k = 7 ∨ k = 8 ∨ k = 9) :
      shownPart z₁ z₂ z₃ s₁ s₂ s₃ + hiddenPart k (1 - z₁ - z₂ - z₃) ≤ 571/2000 := by
    have := corners h₁ h₂ h₃ r₁ r₂ r₃ fun _ _ c₂ c₃ => le_sub_iff_add_le.mpr (table h₁ h₂ h₃ hs hk c₂ c₃)
    linarith
  rcases le_or_gt 9 l with hl|hl
  · linarith [hidden_le hl (show 0 ≤ 1 - z₁ - z₂ - z₃ by linarith) (by linarith),
      easy 9 (by simp)]
  have sign {z : ℝ} (h : 0 ≤ z) : 0 < z ∨ z = 0 := h.lt_or_eq.imp_right Eq.symm
  interval_cases l
  · exact easy 0 (Or.inl ⟨rfl,h0 rfl⟩)
  · exact easy 1 (by simp)
  · have one : z₂ = 0 ∧ z₃ = 0 ∨ z₁ = 0 ∧ z₃ = 0 ∨ z₁ = 0 ∧ z₂ = 0 := by
      rcases sign h₁ with a|a <;> rcases sign h₂ with b|b <;> rcases sign h₃ with c|c <;>
        simp [a,b,c] at count ⊢
    have := corners h₁ h₂ h₃ r₁ r₂ r₃ fun _ _ c₂ c₃ =>
      le_sub_iff_add_le.mpr (table_two h₁ h₂ h₃ hs one c₂ c₃)
    linarith
  · have none : z₁ = 0 ∧ z₂ = 0 ∧ z₃ = 0 := by
      rcases sign h₁ with a|a <;> rcases sign h₂ with b|b <;> rcases sign h₃ with c|c <;>
        simp [a,b,c] at count ⊢
    obtain ⟨rfl,rfl,rfl⟩ := none
    unfold shownPart hiddenPart
    norm_num
    linarith [r₁.2.1,r₂.2.1,r₃.2.1]
  · split_ifs at count <;> omega
  · split_ifs at count <;> omega
  · have all : 0 < z₁ ∧ 0 < z₂ ∧ 0 < z₃ := by
      split_ifs at count <;> first | omega | exact ⟨by assumption,by assumption,by assumption⟩
    rw [r₁.2.2 all.1,r₂.2.2 all.2.1,r₃.2.2 all.2.2]
    unfold shownPart hiddenPart
    norm_num
    linarith [sq_nonneg (z₁ + 1/19*z₂ - 1/19*z₃ - 103/500), sq_nonneg (z₂ - 3/22*z₃), sq_nonneg z₃]
  · exact easy 7 (by simp)
  · exact easy 8 (by simp)

#print axioms far
end FourRanks.Three
