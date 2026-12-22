import EarlyOutsiders
import ThreeEqual

/-! Whole voters with three reported places, first part: how one ballot treats
four given names. A spot function gives the place of each name, numbered from
zero, where 3 means not reported. All payoffs are integers after scaling. -/
open Finset
noncomputable section
namespace FourRanks.Three
open Core.Insert (Prefix pos pos_one)
open Solve (entry_above entry_below)
variable {A V : Type} [Fintype A] [DecidableEq A] [Fintype V] {rank : V → A → ℕ}
  {g : Fin 4 → A} {r : A → ℕ} {s : Fin 4 → Fin 4}

/-- The ballot puts the four names in the places given by s. -/
def At (g : Fin 4 → A) (r : A → ℕ) (s : Fin 4 → Fin 4) : Prop := ∀ i, pos r (g i) = s i + 1

/-- Reported places are not shared. -/
def Proper (s : Fin 4 → Fin 4) : Prop := ∀ i j, i ≠ j → s i = s j → s i = 3

instance : DecidablePred Proper := fun s => by unfold Proper; infer_instance

/-- Twelve times the regret entry of two of the names. -/
def pay (s : Fin 4 → Fin 4) (i j : Fin 4) : ℤ := if i = j ∨ s j < s i then 0 else ![12,6,4,3] (s i)

/-- 84 times the deviation from 2/7 of row i against the extremal lottery. -/
def rowDev (s : Fin 4 → Fin 4) (i : Fin 4) : ℤ := ∑ j, pay s i j * bar j - 24

/-- 84 times the deviation from 2/7 of column j against the extremal lottery. -/
def colDev (s : Fin 4 → Fin 4) (j : Fin 4) : ℤ := ∑ i : Fin 4, bar i * pay s i j - 24

/-- 588 times the deviation from 2/7 when both sides use the extremal lottery. -/
def dev (s : Fin 4 → Fin 4) : ℤ := ∑ i : Fin 4, bar i * rowDev s i

/-- The twelve ballot types that stay at 2/7: i D x, then i x y, then i j x. -/
def types : Fin 12 → Fin 4 → Fin 4 :=
  ![![0,3,3,1],![3,0,3,1],![3,3,0,1],![0,3,3,3],![3,0,3,3],![3,3,0,3],
    ![0,1,3,3],![0,3,1,3],![1,0,3,3],![3,0,1,3],![1,3,0,3],![3,1,0,3]]

theorem dev_types (w : Fin 12) : dev (types w) = 0 := by revert w; decide +kernel

/-- Every other ballot costs a fixed amount. -/
theorem dev_other : ∀ s, Proper s → dev s ≤ -4 ∨ ∃ w, s = types w := by decide +kernel

theorem At.unique {s' : Fin 4 → Fin 4} (h : At g r s) (h' : At g r s') : s = s' := by
  funext i; have := (h i).symm.trans (h' i); omega

theorem place_shown {e : Fin 3 → A} (h : Reports r e) (i : Fin 3) : pos r (e i) = i + 1 := by
  rw [pos,h.top_shown,shown,card_image_of_injective _ h.inj]
  have : (univ.filter fun j : Fin 3 => j ≤ i) = Iic i := by ext; simp
  rw [this,Fin.card_Iic]

theorem place_other {e : Fin 3 → A} (h : Reports r e) {x : A} (hx : x ∉ Set.range e) : pos r x = 4 := by
  have n : x ∉ univ.image e := by simpa using hx
  rw [pos,h.top_other hx,card_insert_of_notMem n,card_image_of_injective _ h.inj,card_univ,Fintype.card_fin]

theorem place_le {e : Fin 3 → A} (h : Reports r e) (x : A) : pos r x ≤ 4 := by
  by_cases hx : x ∈ Set.range e
  · obtain ⟨i,rfl⟩ := hx; rw [place_shown h]; omega
  · exact (place_other h hx).le

theorem spots_exist (hg : Function.Injective g) (hA : 3 ≤ Fintype.card A) (hr : Prefix 3 r) :
    ∃ s, At g r s ∧ Proper s := by
  obtain ⟨e,he⟩ := hr.reports hA
  have low (i) := pos_one r (g i)
  have high (i) := place_le he (g i)
  refine ⟨fun i => ⟨pos r (g i) - 1,by have := low i; have := high i; omega⟩,fun i => ?_,fun i j ne k => ?_⟩
  · have := low i; change _ = pos r (g i) - 1 + 1; omega
  · have k : pos r (g i) - 1 = pos r (g j) - 1 := congrArg Fin.val k
    have eq : pos r (g i) = pos r (g j) := by have := low i; have := low j; omega
    refine Fin.ext ?_
    change pos r (g i) - 1 = 3
    by_cases hi : g i ∈ Set.range e
    · obtain ⟨a,ha⟩ := hi
      have pa := place_shown he a
      by_cases hj : g j ∈ Set.range e
      · obtain ⟨b,hb⟩ := hj
        have pb := place_shown he b
        rw [ha] at pa; rw [hb] at pb
        have : a = b := Fin.ext (by omega)
        exact absurd (hg (ha.symm.trans ((congrArg e this).trans hb))) ne
      · have := place_other he hj
        rw [ha] at pa; omega
    · rw [place_other he hi]

theorem At.entry (hg : Function.Injective g) (h : At g r s) (i j : Fin 4) :
    entry r (g i) (g j) = pay s i j / 12 := by
  unfold pay
  by_cases c : i = j ∨ s j < s i
  · rw [if_pos c,entry_above]
    · norm_num
    · exact c.imp (congrArg g) fun l => by rw [h i,h j]; exact Nat.add_lt_add_right l 1
  · rw [if_neg c,entry_below (hg.ne (not_or.mp c).1) (by
      rw [h i,h j]; exact Nat.add_le_add_right (not_lt.mp (not_or.mp c).2) 1),h i]
    generalize s i = a
    fin_cases a <;> norm_num

theorem ballot_places {a b x : A} (h : Reports r ![a,b,x]) :
    pos r a = 1 ∧ pos r b = 2 ∧ pos r x = 3 := ⟨place_shown h 0,place_shown h 1,place_shown h 2⟩

/-- The three main kinds are the first three types. -/
theorem Kind.at (hg : Function.Injective g) {k : Fin 3} (h : Kind g k r) :
    At g r (types (k.castLE (by norm_num))) := by
  obtain ⟨x,hx,he⟩ := h
  obtain ⟨h₁,h₂,_⟩ := ballot_places he
  have other (i : Fin 4) (n₁ : i ≠ k.castSucc) (n₂ : i ≠ 3) : pos r (g i) = 4 := place_other he (by
    rintro ⟨j,hj⟩
    fin_cases j
    · exact n₁ (hg hj).symm
    · exact n₂ (hg hj).symm
    · exact hx ⟨i,hj.symm⟩)
  intro i
  fin_cases k <;> fin_cases i <;> first | exact h₁ | exact h₂ | exact other _ (by decide) (by decide)

#print axioms dev_other
#print axioms spots_exist
#print axioms At.entry
#print axioms Kind.at
end FourRanks.Three
