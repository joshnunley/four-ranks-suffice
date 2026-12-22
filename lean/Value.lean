import Triangle
/-! Lemma 3. For the three-row game the value is D / Z.
Its unique maximizer has the quintic value, without rounding. -/
noncomputable section
namespace FourRanks.Core

structure Triangle (a b c : ℝ) : Prop where
  total : a + b + c = 1
  ab : b ≤ a
  bc : c ≤ b
  low : 22/100 ≤ c

def D (a b c : ℝ) := (a+c/2)*b*(c+b/2) + a*(b+c/2)*c
def Z (a b : ℝ) := (1-a)*(3+a-b)/4
def X (u v : ℝ) := (1+2*u+v)/3
def Y (u v : ℝ) := (1-u+v)/3
def W (u v : ℝ) := (1-u-2*v)/3

variable {a b c w : ℝ}

theorem z_pos (t : Triangle a b c) : 0 < Z a b := by
  have h1 : 0 < 1-a := by linarith [t.low,t.total,t.bc]
  have h2 : 0 < 3+a-b := by linarith [t.ab]
  unfold Z; positivity

theorem coords (t : Triangle a b c) :
    region (a-b) (b-c) ∧ X (a-b) (b-c) = a ∧ Y (a-b) (b-c) = b ∧ W (a-b) (b-c) = c := by
  unfold region X Y W
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_⟩ <;> linarith [t.total,t.low,t.ab,t.bc]

theorem feasible {u v : ℝ} (h : region u v) :
    Triangle (X u v) (Y u v) (W u v) := by
  obtain ⟨h1,h2,h3⟩ := h
  constructor <;> simp only [X,Y,W] <;> linarith

theorem expansion (w : ℝ) (t : Triangle a b c) :
    score w (a-b) (b-c) = 36*(D a b c - w * Z a b) := by
  rw [show c = 1-a-b by linarith [t.total]]
  unfold score linear D Z
  ring

theorem value (hw : Sharp w) (t : Triangle a b c) :
    D a b c / Z a b ≤ w ∧
    (D a b c / Z a b = w ↔
      a = X (U w) (V w) ∧ b = Y (U w) (V w) ∧ c = W (U w) (V w)) := by
  obtain ⟨hr,ha,hb,hc⟩ := coords t
  obtain ⟨hle,he⟩ := maximum hw hr
  rw [expansion w t] at hle he
  rw [div_le_iff₀ (z_pos t),div_eq_iff (z_pos t).ne']
  refine ⟨by linarith,?_,?_⟩
  · intro h
    obtain ⟨hu,hv⟩ := he.mp (by linarith)
    rw [← hu,← hv,ha,hb,hc]
    exact ⟨rfl,rfl,rfl⟩
  · rintro ⟨hx,hy,hz⟩
    have hu : a-b = U w := by rw [hx,hy]; unfold X Y; ring
    have hv : b-c = V w := by rw [hy,hz]; unfold Y W; ring
    linarith [he.mpr ⟨hu,hv⟩]

theorem sharp_maximum :
    ∃ w, Sharp w ∧ ∃ a b c, Triangle a b c ∧ D a b c / Z a b = w ∧
      ∀ x y z, Triangle x y z →
        D x y z / Z x y ≤ w ∧ (D x y z / Z x y = w → x = a ∧ y = b ∧ z = c) := by
  obtain ⟨w,hw⟩ := sharp_exists
  have ht := feasible (v_region hw)
  exact ⟨w,hw,_,_,_,ht,(value hw ht).2.mpr ⟨rfl,rfl,rfl⟩,fun _ _ _ h =>
    ⟨(value hw h).1,(value hw h).2.mp⟩⟩

#print axioms expansion
#print axioms value
#print axioms sharp_maximum
end FourRanks.Core
