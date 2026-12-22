import PlaceCost
import Mathlib.Tactic.Linarith

/-! The certificate tests a name that is not retained only at the largest
and the smallest allowed rival weight. The comparison is linear in each such
weight, so it also holds in between. -/
open Finset
noncomputable section
namespace FourRanks.Three
variable {n : ℕ} {y w : ℕ → ℝ} {W d : ℝ}

/-- Seven times the cost minus 24 times the mass, when the reported names
a, b, c have rival weights x₁, x₂, x₃. The total winner weight is W. -/
def excess (n : ℕ) (y w : ℕ → ℝ) (W : ℝ) (a b c : ℕ) (x₁ x₂ x₃ : ℝ) : ℝ :=
  7 * (12 * (x₁ * left n w {a}) + 6 * (x₂ * left n w {a,b}) + 4 * (x₃ * left n w {a,b,c}) +
    3 * ∑ u ∈ range n \ {a,b,c}, y u * left n w {a,b,c,u}) -
  24 * ((∑ u ∈ range n, y u + ((if a < n then 0 else x₁) + (if b < n then 0 else x₂) +
    (if c < n then 0 else x₃))) * W)

/-- A name is retained, or its weight lies between zero and the limit y n. -/
def Fits (n : ℕ) (y : ℕ → ℝ) (a : ℕ) (x : ℝ) : Prop :=
  a < n ∧ x = y a ∨ a = n ∧ 0 ≤ x ∧ x ≤ y n

theorem line {K X x h : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ h) (e0 : K ≤ d) (e1 : K + h * X ≤ d) :
    K + x * X ≤ d := by
  rcases le_total X 0 with hX|hX
  · linarith [mul_nonneg h0 (neg_nonneg.mpr hX)]
  · linarith [mul_le_mul_of_nonneg_right h1 hX]

theorem sdiff_congr {S T : Finset ℕ} (h : ∀ u < n, u ∈ S ↔ u ∈ T) : range n \ S = range n \ T := by
  ext u
  simp only [mem_sdiff,mem_range]
  exact and_congr_right fun hu => not_congr (h u hu)

theorem left_congr {S T : Finset ℕ} (h : ∀ u < n, u ∈ S ↔ u ∈ T) : left n w S = left n w T := by
  rw [left,left,sdiff_congr h]

/-- Which names outside the retained list are reported does not matter. -/
theorem excess_congr {a b c a' b' c' : ℕ} {x₁ x₂ x₃ : ℝ} (ha : a = a' ∨ n ≤ a ∧ n ≤ a')
    (hb : b = b' ∨ n ≤ b ∧ n ≤ b') (hc : c = c' ∨ n ≤ c ∧ n ≤ c') :
    excess n y w W a b c x₁ x₂ x₃ = excess n y w W a' b' c' x₁ x₂ x₃ := by
  have A : ∀ u < n, u = a ↔ u = a' := fun u hu => by omega
  have B : ∀ u < n, u = b ↔ u = b' := fun u hu => by omega
  have C : ∀ u < n, u = c ↔ u = c' := fun u hu => by omega
  have l₁ : left n w {a} = left n w {a'} := left_congr fun u hu => by simp [A u hu]
  have l₂ : left n w {a,b} = left n w {a',b'} := left_congr fun u hu => by simp [A u hu,B u hu]
  have l₃ : left n w {a,b,c} = left n w {a',b',c'} :=
    left_congr fun u hu => by simp [A u hu,B u hu,C u hu]
  have l₄ (v) : left n w {a,b,c,v} = left n w {a',b',c',v} :=
    left_congr fun u hu => by simp [A u hu,B u hu,C u hu]
  have s : range n \ {a,b,c} = range n \ {a',b',c'} :=
    sdiff_congr fun u hu => by simp [A u hu,B u hu,C u hu]
  have ia : a < n ↔ a' < n := by omega
  have ib : b < n ↔ b' < n := by omega
  have ic : c < n ↔ c' < n := by omega
  simp only [excess,l₁,l₂,l₃,l₄,s,ia,ib,ic]

theorem ends (blank : y (n+1) = 0)
    (h : ∀ a b c, Word n a b c → 7 * cost n y w a b c + d ≤ 24 * (mass n y a b c * W))
    {a b c : ℕ} (hw : Word n a b c) {x₁ x₂ x₃ : ℝ} (h₁ : Fits n y a x₁) (h₂ : Fits n y b x₂)
    (h₃ : Fits n y c x₃) : excess n y w W a b c x₁ x₂ x₃ ≤ -d := by
  have s₀ (a b c) (hw : Word n a b c) : excess n y w W a b c (y a) (y b) (y c) ≤ -d := by
    have e (a) (ha : a < n + 2) : (if a < n then 0 else y a) = if a = n then y n else 0 := by
      rcases (by omega : a < n ∨ a = n ∨ a = n + 1) with h|rfl|rfl
      · rw [if_pos h,if_neg h.ne]
      · simp
      · simp [blank]
    have := h a b c hw
    simp only [excess,e a hw.1.1,e b hw.1.2.1,e c hw.1.2.2]
    simp only [cost,mass] at this
    linarith
  have s₁ (a b c) (hw : Word n a b c) (x) (hx : Fits n y a x) :
      excess n y w W a b c x (y b) (y c) ≤ -d := by
    rcases hx with ⟨_,rfl⟩|⟨rfl,h0,h1⟩
    · exact s₀ a b c hw
    have affine (z) : excess a y w W a b c z (y b) (y c) = excess a y w W a b c 0 (y b) (y c) +
        z * (84 * left a w {a} - 24 * W) := by simp only [excess,lt_irrefl,if_false]; ring
    rw [affine]
    refine line h0 h1 ?_ (by rw [← affine]; exact s₀ a b c hw)
    rw [excess_congr (a' := a+1) (Or.inr ⟨le_rfl,Nat.le_succ a⟩) (Or.inl rfl) (Or.inl rfl),← blank]
    exact s₀ _ _ _ (by unfold Word at *; omega)
  have s₂ (a b c) (hw : Word n a b c) (x z) (hx : Fits n y a x) (hz : Fits n y b z) :
      excess n y w W a b c x z (y c) ≤ -d := by
    rcases hz with ⟨_,rfl⟩|⟨rfl,h0,h1⟩
    · exact s₁ a b c hw x hx
    have affine (z) : excess b y w W a b c x z (y c) = excess b y w W a b c x 0 (y c) +
        z * (42 * left b w {a,b} - 24 * W) := by simp only [excess,lt_irrefl,if_false]; ring
    rw [affine]
    refine line h0 h1 ?_ (by rw [← affine]; exact s₁ a b c hw x hx)
    rw [excess_congr (b' := b+1) (Or.inl rfl) (Or.inr ⟨le_rfl,Nat.le_succ b⟩) (Or.inl rfl),← blank]
    exact s₁ _ _ _ (by unfold Word at *; omega) x hx
  rcases h₃ with ⟨_,rfl⟩|⟨rfl,h0,h1⟩
  · exact s₂ a b c hw _ _ h₁ h₂
  have affine (z) : excess c y w W a b c x₁ x₂ z = excess c y w W a b c x₁ x₂ 0 +
      z * (28 * left c w {a,b,c} - 24 * W) := by simp only [excess,lt_irrefl,if_false]; ring
  rw [affine]
  refine line h0 h1 ?_ (by rw [← affine]; exact s₂ a b c hw _ _ h₁ h₂)
  rw [excess_congr (c' := c+1) (Or.inl rfl) (Or.inl rfl) (Or.inr ⟨le_rfl,Nat.le_succ c⟩),← blank]
  exact s₂ _ _ _ (by unfold Word at *; omega) _ _ h₁ h₂

#print axioms ends
end FourRanks.Three
