import InsertSigns
import Orders

/-! Turn the homogeneous tests into the prices of the sorted lottery.
The envelope includes both possible positions with a positive excess. -/
noncomputable section
namespace FourRanks.Core.Insert

variable {a b c g v w i j k z : ℝ}

def extra (u h : ℝ) :=
  3/34 * max 0 (u/2 - h) + 3/34 * max 0 (u/3 - h)

theorem Allow.bound {l u h : ℝ} (t : Allow l u h) (hu : 0 ≤ u) :
    l + extra u h ≤ h := by
  unfold extra
  by_cases a : u/3 ≤ h
  · rw [max_eq_left (sub_nonpos.mpr a),mul_zero,add_zero]
    by_cases b : u/2 ≤ h
    · rw [max_eq_left (sub_nonpos.mpr b),mul_zero,add_zero]; exact t.none
    rw [max_eq_right (sub_nonneg.mpr (le_of_not_ge b))]
    exact t.one
  rw [max_eq_right (show 0 ≤ u/2-h by linarith),max_eq_right (show 0 ≤ u/3-h by linarith),
    ← add_assoc]
  exact t.both

theorem Allow.scale {l u h : ℝ} (t : Allow l u (h*z)) (hz : 0 < z) :
    Allow (l/z) (u/z) h := by
  constructor
  · exact (div_le_iff₀ hz).mpr t.none
  · field_simp
    linarith only [t.one]
  · field_simp
    linarith only [t.both]

structure Start (i j k v w g : ℝ) : Prop where
  core : i*(v+w) + j*w/2 ≤ g
  strict : i*(v+w) + j*w/3 + extra (v+w) (267/1000) ≤ 267/1000
  tie : i*(v+w) + (j*w + k*v)/5 + extra (v+w) (274/1000) ≤ 274/1000

theorem Start.flip (s : Start i j k v w g) (h : k*v ≤ j*w) : Start i k j w v g := by
  constructor
  · rw [add_comm w];linarith only [s.core,h]
  · rw [add_comm w];linarith only [s.strict,h]
  · rw [add_comm w,add_comm (k*v)];exact s.tie

theorem Pair.start (p : Pair i j k v w z 1) (hz : 0 < z) (hv : 0 < v) (hw : 0 < w)
    (e : i*(v+w) + j*w/2 ≤ g*z) : Start i j k (v/z) (w/z) g := by
  unfold Pair at p
  rw [mul_one] at p
  have t := div_nonneg (add_pos hv hw).le hz.le
  constructor
  · field_simp
    linarith only [e]
  · rw [← add_div,← mul_div_assoc,← mul_div_assoc,div_right_comm _ z 3,← add_div]
    exact (p.1.scale hz).bound t
  · rw [← add_div,← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,← add_div,
      div_right_comm _ z 5,← add_div]
    exact (p.2.scale hz).bound t

theorem three_pairs (t : Triangle a b c) :
    Pair a c b (x₃ a c) (x₂ a b) (Z a b) 1 ∧
    Pair b c a (x₃ a c) (x₁ a b c) (Z a b) 1 ∧
    Pair c b a (x₂ a b) (x₁ a b c) (Z a b) 1 := by
  let r := (b-c)*100/17
  let u := (a-b)*50/17
  let s := 1-u-r
  have hs : 0 ≤ s := by unfold s u r;linarith [t.low,t.total]
  have hu : 0 ≤ u := by unfold u;linarith [t.ab]
  have hr : 0 ≤ r := by unfold r;linarith [t.bc]
  have h : Hom.H s u r = 1 := by unfold Hom.H s;ring
  have h₁ : Hom.A s u r = a := by unfold Hom.A s u r;linarith [t.total]
  have h₂ : Hom.B s u r = b := by unfold Hom.B s u r;linarith [t.total]
  have h₃ : Hom.C s u r = c := by unfold Hom.C s u r;linarith [t.total]
  have h₄ : Hom.U s u r = x₁ a b c := by unfold Hom.U;rw [h₁,h₂,h₃,h];rfl
  have h₅ : Hom.V s u r = x₂ a b := by unfold Hom.V;rw [h₁,h₂,h,mul_one,mul_one];rfl
  have h₆ : Hom.W s u r = x₃ a c := by unfold Hom.W;rw [h₁,h₃,h,mul_one,mul_one];rfl
  have h₇ : Hom.Z s u r = Z a b := by
    unfold Hom.Z;rw [h₄,h₅,h₆,h,mul_one,(identities t).1]
  simpa only [h,h₁,h₂,h₃,h₄,h₅,h₆,h₇] using
    And.intro (Hom.firstA hs hu hr h) (And.intro (Hom.firstB hs hu hr) (Hom.firstC hs hu hr h))

theorem sorted_starts (t : Triangle a b c) (hw : Sharp g) :
    Start a c b (x₃ a c / Z a b) (x₂ a b / Z a b) g ∧
    Start b c a (x₃ a c / Z a b) (x₁ a b c / Z a b) g ∧
    Start c b a (x₂ a b / Z a b) (x₁ a b c / Z a b) g := by
  obtain ⟨l,m,n⟩ := three_pairs t
  obtain ⟨x,y,z⟩ := x_positive t
  have p := z_pos t
  have d := (div_le_iff₀ p).mp (value hw t).1
  obtain ⟨_,_,d₁,d₂,d₃,_⟩ := identities t
  refine ⟨l.start p z y ?_,m.start p z x ?_,n.start p y x ?_⟩ <;> linarith

#print axioms three_pairs
#print axioms sorted_starts
end FourRanks.Core.Insert
