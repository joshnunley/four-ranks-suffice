import InsertInside

/-! Insertion of all other names at their actual positions. The last
two active names can be tied only on the omitted part of a prefix. -/
noncomputable section
namespace FourRanks.Core.Insert
open Finset
variable {A : Type} [Fintype A] [DecidableEq A] {S : Finset A}
  {i j k : A} {r : A → ℕ} {q p : A → ℝ} {g h : ℝ}

def limit (m n d : ℕ) (g : ℝ) :=
  if m = 1 ∧ n = 2 then g else if m = n ∨ n = d then 274/1000 else
    if m = 1 then 267/1000 else 244/1000

theorem limit_le (m n d : ℕ) (hg : Sharp g) : limit m n d g ≤ g := by
  unfold limit
  split_ifs <;> linarith [hg.low]

theorem Ready.cross (s : Ready S q p g) (l : List3 S i j k) :
    q j * p k ≤ 11/25 * (3/5) :=
  mul_le_mul (s.active j l.mem.2.1).2 (s.cap _) (s.play.1 _) (by norm_num)

theorem Ready.unseen (s : Ready S q p g) (l : List3 S i j k) (hr : Late r)
    (hg : Sharp g) (hi : 2 ≤ pos r i) (a : pos r i < pos r j) (b : pos r j = pos r k) :
    inside S r q p + out S r q p (274/1000) ≤ 274/1000 := by
  have x := s.tied l hr a b (by decide : 1 ≤ 2) hi
  norm_num at x
  linarith only [x,s.cost274 l hr,(s.start _ _ _ l).core,(s.start _ _ _ l.flip).core,
    s.cross l,s.cross l.flip,hg.high]

theorem Ready.displaced (s : Ready S q p g) (l : List3 S i j k) (hr : Late r)
    (hg : Sharp g) (hi : 2 ≤ pos r i) (a : pos r i < pos r j) (b : pos r j < pos r k) :
    inside S r q p + out S r q p (244/1000) ≤ 244/1000 := by
  by_cases f : pos r i = 2
  · have x := s.strict l a b (by decide : 1 ≤ 2) (by decide : 1 ≤ 3) hi (by omega)
    norm_num at x
    linarith only [x,s.cost244_second l hr f,(s.start _ _ _ l).core,s.cross l,hg.high]
  have x := s.strict l a b (by decide : 1 ≤ 2) (by decide : 1 ≤ 4) hi (by omega)
  norm_num at x
  linarith only [x,s.cost244 l hr,(s.start _ _ _ l).core,hg.high]

theorem Ready.combine (s : Ready S q p g) (l : List3 S i j k) (hr : Late r)
    (hg : Sharp g) (a : pos r i ≤ pos r j) (b : pos r j ≤ pos r k) :
    let z := limit (pos r i) (pos r j) (pos r k) g
    inside S r q p + out S r q p z ≤ z := by
  dsimp only [limit]
  have lo := pos_one r i
  rcases a.eq_or_lt with ax|ax
  · have d := hr _ _ l.ij ax
    have e : pos r i ≠ 1 := by omega
    simp only [e,false_and,↓reduceIte]
    simp only [ax,true_or,↓reduceIte]
    linarith only [s.all_deep l d (by omega) (by omega),s.cost274 l hr]
  rcases b.eq_or_lt with bx|bx
  · have d := hr _ _ l.jk bx
    have e : pos r j ≠ 2 := by omega
    simp only [e,and_false,↓reduceIte]
    simp only [bx,or_true,↓reduceIte]
    by_cases f : pos r i = 1
    · have x := s.tied l hr ax bx (by decide : 1 ≤ 1) lo
      norm_num at x
      linarith only [x,s.head l hr f (by norm_num : (1:ℝ)/4 ≤ 274/1000),
        (s.start _ _ _ l).tie]
    exact s.unseen l hr hg (by omega) ax bx
  simp only [ax.ne,bx.ne,or_self,↓reduceIte]
  by_cases f : pos r i = 1
  · by_cases e : pos r j = 2
    · simp only [f,e,and_self,↓reduceIte]
      have x := s.strict l ax bx (by decide : 1 ≤ 1) (by decide : 1 ≤ 2) lo e.ge
      norm_num at x
      linarith only [x,s.ordinary l hr f e hg,(s.start _ _ _ l).core]
    simp only [f,e,and_false,↓reduceIte]
    have x := s.strict l ax bx (by decide : 1 ≤ 1) (by decide : 1 ≤ 3) lo (by omega)
    norm_num at x
    linarith only [x,s.head l hr f (by norm_num : (1:ℝ)/4 ≤ 267/1000),
      (s.start _ _ _ l).strict]
  simp only [f,false_and,↓reduceIte]
  exact s.displaced l hr hg (by omega) ax bx

theorem Ready.total (s : Ready S q p g) (h0 : inside S r q p + out S r q p h ≤ h) :
    form (entry r) q p ≤ h * ∑ i, q i := by
  have e : form (entry r) q p = inside S r q p + ∑ i ∈ Sᶜ, q i * rowMean (entry r) p i := by
    unfold inside rowMean
    rw [sum_add_sum_compl]
    simp only [form,mul_sum,mul_assoc]
  unfold out at h0
  simp only [mul_sub,sum_sub_distrib,← sum_mul] at h0
  rw [e,← sum_add_sum_compl S q,s.mass]
  linarith

theorem Ready.insertion (s : Ready S q p g) (l : List3 S i j k) (hr : Late r)
    (hg : Sharp g) (a : pos r i ≤ pos r j) (b : pos r j ≤ pos r k) :
    form (entry r) q p ≤ limit (pos r i) (pos r j) (pos r k) g * ∑ i, q i :=
  s.total (s.combine l hr hg a b)

theorem Ready.all (s : Ready S q p g) (hr : Late r) (hg : Sharp g) :
    form (entry r) q p ≤ g * ∑ i, q i := by
  obtain ⟨i,j,k,l,a,b⟩ := arrange s.size (pos r)
  exact (s.insertion l hr hg a b).trans
    (mul_le_mul_of_nonneg_right (limit_le _ _ _ hg) (sum_nonneg (fun _ _ => s.rival _)))

#print axioms Ready.insertion
#print axioms Ready.all
end FourRanks.Core.Insert
