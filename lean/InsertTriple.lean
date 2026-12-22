import InsertPrices

/-! A sorted triple of normalized rivals and one lottery, chosen before
the ballot. Each of the six possible orders inherits its own price bounds. -/
noncomputable section
namespace FourRanks.Core.Insert
open Finset
variable {A : Type} [DecidableEq A] {S : Finset A} {i j k : A}

structure List3 (S : Finset A) (i j k : A) : Prop where
  names : S = {i,j,k}
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k

theorem List3.mem (l : List3 S i j k) : i ∈ S ∧ j ∈ S ∧ k ∈ S := by simp [l.names]

theorem List3.sum (l : List3 S i j k) (f : A → ℝ) :
    ∑ x ∈ S, f x = f i + f j + f k := by simp [l.names,l.ij,l.ik,l.jk,add_assoc]

theorem List3.flip (l : List3 S i j k) : List3 S i k j := by
  refine ⟨?_,l.ik,l.ij,l.jk.symm⟩
  rw [l.names]
  ext; simp [or_comm]

theorem List3.turn (l : List3 S i j k) : List3 S j k i := by
  refine ⟨?_,l.jk,l.ij.symm,l.ik.symm⟩
  rw [l.names]
  ext; simp [or_comm,or_left_comm]

theorem arrange {B : Type} [LinearOrder B] (h : S.card = 3) (f : A → B) :
    ∃ i j k, List3 S i j k ∧ f i ≤ f j ∧ f j ≤ f k := by
  obtain ⟨i,j,k,x,y,z,e⟩ := Finset.card_eq_three.mp h
  have l : List3 S i j k := ⟨e,x,y,z⟩
  rcases le_total (f i) (f j) with a|a
  · rcases le_total (f j) (f k) with b|b
    · exact ⟨_,_,_,l,a,b⟩
    rcases le_total (f i) (f k) with c|c
    · exact ⟨_,_,_,l.flip,c,b⟩
    exact ⟨_,_,_,l.turn.turn,c,a⟩
  rcases le_total (f i) (f k) with b|b
  · exact ⟨_,_,_,l.turn.flip,a,b⟩
  rcases le_total (f j) (f k) with c|c
  · exact ⟨_,_,_,l.turn,c,b⟩
  exact ⟨_,_,_,l.turn.turn.flip,c,a⟩

theorem List3.all (l : List3 S i j k) (P : A → A → A → Prop)
    (p : P i j k) (q : P i k j) (r : P j k i) (s : P j i k) (t : P k i j) (u : P k j i) :
    ∀ x y z, List3 S x y z → P x y z := by
  intro x y z m
  obtain ⟨a,b,c⟩ := m.mem
  rw [l.names] at a b c
  simp only [mem_insert,mem_singleton] at a b c
  have := m.ij
  have := m.ik
  have := m.jk
  grind

theorem prices {a b c g : ℝ} (t : Triangle a b c) (hw : Sharp g) (ha : a ≤ 11/25) :
    let u := x₁ a b c / Z a b
    let v := x₂ a b / Z a b
    let w := x₃ a c / Z a b
    (0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ u+v+w = 1 ∧ u ≤ 3/5 ∧ v ≤ 3/5 ∧ w ≤ 3/5) ∧
    Start a b c v w g ∧ Start a c b w v g ∧ Start b c a w u g ∧
    Start b a c u w g ∧ Start c a b u v g ∧ Start c b a v u g := by
  have hz := z_pos t
  obtain ⟨pa,pb,pc⟩ := abc_pos t
  obtain ⟨h1,h2,h3⟩ := x_positive t
  obtain ⟨r,s,k⟩ := ratios t
  have uv : x₂ a b ≤ x₁ a b c := le_of_mul_le_mul_left
    (r.trans (mul_le_mul_of_nonneg_right t.ab h1.le)) pa
  have uw : x₃ a c ≤ x₁ a b c := le_of_mul_le_mul_left
    (s.trans (mul_le_mul_of_nonneg_right (t.bc.trans t.ab) h1.le)) pa
  have cap : x₁ a b c ≤ 3/5 * Z a b := by
    have h : 21/50 ≤ Z a b := by
      unfold Z
      nlinarith only [ha,mul_nonneg (show 0 ≤ 1-a by linarith) (sub_nonneg.mpr t.ab)]
    unfold x₁
    nlinarith only [h,mul_nonneg pb.le pc.le,sq_nonneg (2*a-1)]
  obtain ⟨p,q,d⟩ := sorted_starts t hw
  refine ⟨⟨(div_pos h1 hz).le,(div_pos h2 hz).le,(div_pos h3 hz).le,
    ?_,(div_le_iff₀ hz).mpr cap,(div_le_iff₀ hz).mpr (uv.trans cap),
    (div_le_iff₀ hz).mpr (uw.trans cap)⟩,p.flip ?_,p,q,q.flip ?_,d.flip ?_,d⟩
  · rw [← add_div,← add_div,(identities t).1,div_self hz.ne']
  all_goals rw [← mul_div_assoc,← mul_div_assoc]; apply div_le_div_of_nonneg_right _ hz.le
  · exact k
  · exact s
  · exact r

variable [Fintype A]

structure Ready (S : Finset A) (q p : A → ℝ) (g : ℝ) : Prop where
  size : S.card = 3
  rival : ∀ x, 0 ≤ q x
  active : ∀ x ∈ S, 11/50 ≤ q x ∧ q x ≤ 11/25
  mass : ∑ x ∈ S, q x = 1
  tail : ∀ x ∉ S, q x ≤ 3/34
  play : lottery p
  cap : ∀ x, p x ≤ 3/5
  support : ∀ x ∉ S, p x = 0
  start : ∀ i j k, List3 S i j k → Start (q i) (q j) (q k) (p j) (p k) g

theorem prepare {q : A → ℝ} {g : ℝ} (h : S.card = 3) (hw : Sharp g)
    (n : ∀ x, 0 ≤ q x) (m : ∑ x ∈ S, q x = 1)
    (a : ∀ x ∈ S, 11/50 ≤ q x ∧ q x ≤ 11/25)
    (b : ∀ x ∉ S, q x ≤ 3/34) :
    ∃ p, Ready S q p g := by
  obtain ⟨i,j,k,l,y,z⟩ := arrange h (fun x => -q x)
  have tr : Triangle (q i) (q j) (q k) := ⟨(l.sum q).symm.trans m,neg_le_neg_iff.mp y,
    neg_le_neg_iff.mp z,by linarith [(a k l.mem.2.2).1]⟩
  let u := x₁ (q i) (q j) (q k) / Z (q i) (q j)
  let v := x₂ (q i) (q j) / Z (q i) (q j)
  let w := x₃ (q i) (q k) / Z (q i) (q j)
  let p := fun x => if x = i then u else if x = j then v else if x = k then w else 0
  have pi : p i = u := by simp [p]
  have pj : p j = v := by simp [p,l.ij.symm]
  have pk : p k = w := by simp [p,l.ik.symm,l.jk.symm]
  have off (x) (hx : x ∉ S) : p x = 0 := by
    simp [l.names] at hx
    simp [p,hx]
  obtain ⟨⟨u0,v0,w0,tot,cu,cv,cw⟩,s1,s2,s3,s4,s5,s6⟩ := prices tr hw (a i l.mem.1).2
  refine ⟨p,h,n,a,m,b,⟨?_,?_⟩,?_,off,?_⟩
  · intro x;unfold p;split_ifs <;> first | assumption | norm_num
  · rw [← sum_subset (subset_univ S) (fun x _ hx => off x hx),l.sum,pi,pj,pk]
    exact tot
  · intro x;unfold p;split_ifs <;> first | assumption | norm_num
  · apply l.all
    all_goals simp only [pi,pj,pk]
    all_goals assumption

#print axioms prepare
end FourRanks.Core.Insert
