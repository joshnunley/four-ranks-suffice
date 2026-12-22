import SharpFormats

/-! Three reported positions fail to meet the full-information threshold.
This example uses three voters, five candidates and the actual omitted
rows. It is independent of all hull data. -/
noncomputable section
namespace FourRanks.Core.Insert.Gap
open Finset

def ballot (i : Fin 3) (x : Fin 5) : ℕ :=
  if x.val = i.val then 1 else if x.val = 3 then 2 else if x.val = 4 then 3 else 4

def shown (i : Fin 3) : Finset (Fin 5) := {⟨i.val,by omega⟩,3,4}

theorem legal (i : Fin 3) : Prefix 3 (ballot i) := by
  have h : ∀ j, (shown j).card = min 3 (Fintype.card (Fin 5)) ∧
      (∀ x ∈ shown j, ∀ y ∈ shown j, ballot j x = ballot j y → x = y) ∧
      (∀ x ∈ shown j, ∀ y ∉ shown j, ballot j x < ballot j y) ∧
      ∀ x ∉ shown j, ∀ y ∉ shown j, ballot j x = ballot j y := by decide
  exact ⟨shown i,(h i).1,fun _ hx _ hy => (h i).2.1 _ hx _ hy,(h i).2.2⟩

def count : Fin 3 → ℕ := fun _ => 1
def play (x : Fin 5) : ℝ := if x.val < 3 then 2/7 else if x.val = 3 then 1/7 else 0

theorem one_each : volume count = 3 := by norm_num [volume,count]

theorem ok : lottery play := by
  constructor
  · intro x; fin_cases x <;> norm_num [play]
  · norm_num [Fin.sum_univ_succ,play]

theorem prices : ∀ i x, (top (ballot i) x).card = ballot i x := by decide

theorem cost (x : Fin 5) :
    row (matrix ballot (shares count)) x play = if x.val = 4 then 4/21 else 2/7 := by
  rw [row_average]
  simp only [entry,prices,mem_top,shares,one_each,Fin.ext_iff]
  fin_cases x <;> norm_num [Fin.sum_univ_succ,play,ballot,count]

theorem charge (x : Fin 5) :
    ∑ a, play a * matrix ballot (shares count) a x = if x.val = 4 then 5/14 else 2/7 := by
  simp only [matrix,entry,prices,mem_top,shares,one_each,Fin.ext_iff]
  fin_cases x <;> norm_num [Fin.sum_univ_succ,play,ballot,count]

theorem lower {p : Fin 5 → ℝ} (hp : lottery p) :
    2/7 ≤ form (matrix ballot (shares count)) play p := by
  unfold form
  rw [sum_comm]
  calc
    _ = ∑ j, p j * (∑ a, play a * matrix ballot (shares count) a j) := by
      simp only [mul_sum,mul_left_comm,mul_comm]
    _ ≥ ∑ j, p j * (2/7) := by
      refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hp.1 j)
      rw [charge]
      split <;> norm_num
    _ = _ := by rw [← sum_mul,hp.2,one_mul]

theorem value (exactSum : Bool) (b : ℝ) :
    (∃ p, lottery p ∧ Bounds ballot (shares count) p b exactSum) ↔ 2/7 ≤ b := by
  have hv := whole_lottery count (by rw [one_each]; norm_num)
  constructor
  · rintro ⟨p,hp,bp⟩
    exact (lower hp).trans (weighted_le _ _ _ ok ((bounds_iff _ _ _ _ _ hv hp).mp bp))
  · intro h
    refine ⟨play,ok,(bounds_iff _ _ _ _ _ hv ok).mpr fun x => ?_⟩
    rw [cost]
    split <;> linarith

theorem separation {w : ℝ} (hw : Sharp w) (exactSum : Bool) :
    Covers 5 (Prefix 4) exactSum w ∧ ¬ Covers 5 (Prefix 3) exactSum w := by
  refine ⟨(sharp_prefix hw (by decide) le_rfl).mpr le_rfl, fun h => ?_⟩
  have e := (value exactSum w).mp (h (Fin 3) ballot legal count (by rw [one_each];norm_num))
  linarith [hw.high]

#print axioms legal
#print axioms value
#print axioms separation
end FourRanks.Core.Insert.Gap
