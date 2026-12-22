import InsertTriple
import FourBallot

/-! Relate the insertion prices to the original payoff on an arbitrary
finite candidate set. Positions are counts of strict predecessors plus one. -/
noncomputable section
namespace FourRanks.Core.Insert
open Finset
variable {A : Type} [Fintype A] [DecidableEq A] {S D : Finset A}
  {i j k x : A} {r : A → ℕ} {q p : A → ℝ} {g : ℝ}

def pos (r : A → ℕ) (i : A) := (top r i).card

theorem pos_height (r : A → ℕ) (i : A) : pos r i = height r univ i + 1 := by
  have e : top r i = insert i (univ.filter fun j => r j < r i) := by
    ext j; simp [mem_top]
  rw [pos,e,card_insert_of_notMem (by simp)]
  rfl

theorem pos_one (r : A → ℕ) (i : A) : 1 ≤ pos r i := by rw [pos_height];omega

theorem pos_lt : pos r i < pos r j ↔ r i < r j := by
  rw [pos_height,pos_height,Nat.add_lt_add_iff_right]
  refine ⟨fun h => ?_,height_mono r univ (mem_univ i)⟩
  by_contra! h'
  apply not_le_of_gt h
  apply card_le_card
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hx).2 h'⟩

theorem pos_eq : pos r i = pos r j ↔ r i = r j := by
  have a := pos_lt (r:=r) (i:=i) (j:=j)
  have b := pos_lt (r:=r) (i:=j) (j:=i)
  omega

def Late (r : A → ℕ) : Prop := ∀ i j, i ≠ j → pos r i = pos r j → 5 ≤ pos r i

theorem strict_late (h : Function.Injective r) : Late r :=
  fun _ _ ne e => (ne (h (pos_eq.mp e))).elim

theorem report_late (h : Report r D) : Late r := by
  intro i j ne eq
  have e := pos_eq.mp eq
  have hi : i ∉ D := by
    intro hi
    by_cases hj : j ∈ D
    · exact ne (h.unique hi hj e)
    · exact (h.earlier _ hi _ hj).ne e
  have l : insert i D ⊆ top r i := by
    intro x hx
    rw [mem_top]
    exact (mem_insert.mp hx).imp_right (fun m => h.earlier _ m _ hi)
  have d := card_le_card l
  rw [card_insert_of_notMem hi,h.count] at d
  exact d

theorem Ready.sum (s : Ready S q p g) (l : List3 S i j k) : p i + p j + p k = 1 := by
  rw [← l.sum, sum_subset (subset_univ S) (fun x _ hx => s.support x hx)]
  exact s.play.2

def after (r : A → ℕ) (p : A → ℝ) (x y : A) :=
  if y = x ∨ pos r y < pos r x then 0 else p y

theorem after_le (r : A → ℕ) (hp : lottery p) (x y : A) : after r p x y ≤ p y := by
  unfold after; split
  · exact hp.1 _
  · exact le_rfl

theorem Ready.row (s : Ready S q p g) (l : List3 S i j k) (r : A → ℕ) (x : A) :
    rowMean (entry r) p x = (after r p x i + after r p x j + after r p x k) / pos r x := by
  unfold rowMean
  rw [← sum_subset (subset_univ S) (f:=fun y => p y * entry r x y)
    (fun y _ hy => by rw [s.support y hy,zero_mul]),← l.sum (after r p x),sum_div]
  apply sum_congr rfl
  intro y _
  unfold entry after
  simp only [mem_top,pos_lt]
  unfold pos
  split <;> simp [div_eq_mul_inv]

theorem Ready.bound (s : Ready S q p g) (l : List3 S i j k) (r : A → ℕ) (x : A) :
    rowMean (entry r) p x ≤ 1 / (pos r x : ℝ) := by
  rw [s.row l]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (add_le_add (add_le_add (after_le r s.play x i) (after_le r s.play x j))
    (after_le r s.play x k)).trans_eq (s.sum l)

theorem Ready.behind (s : Ready S q p g) (l : List3 S i j k)
    (e : pos r i < pos r x) :
    rowMean (entry r) p x ≤ (p j+p k) / (pos r x : ℝ) := by
  rw [s.row l,show after r p x i = 0 by simp [after,e],zero_add]
  exact div_le_div_of_nonneg_right (add_le_add (after_le r s.play x j)
    (after_le r s.play x k)) (by positivity)

theorem Ready.behind_two (s : Ready S q p g) (l : List3 S i j k)
    (a : pos r i < pos r x) (b : pos r j < pos r x) :
    rowMean (entry r) p x ≤ p k / (pos r x : ℝ) := by
  rw [s.row l,show after r p x i = 0 by simp [after,a],
    show after r p x j = 0 by simp [after,b],zero_add,zero_add]
  exact div_le_div_of_nonneg_right (after_le r s.play x k) (by positivity)

end FourRanks.Core.Insert
