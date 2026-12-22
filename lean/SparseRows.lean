import LongBallots

/-! The linear program in Algorithm 1. A displayed rank is its actual
position. Keep the listed coordinates only, plus one common correction. -/
noncomputable section
namespace FourRanks.Core.Insert.Program
open Finset
variable {A V : Type} [Fintype A] [DecidableEq A]
    {D : Finset A} {r : A → ℕ} {p : A → ℝ}

structure Listed (r : A → ℕ) (D : Finset A) : Prop where
  size : D.card = min 4 (Fintype.card A)
  unique : Set.InjOn r ↑D
  first : ∀ i ∈ D, ∀ j ∉ D, r i < r j
  tied : ∀ i ∉ D, ∀ j ∉ D, r i = r j

def score (r : A → ℕ) (D : Finset A) (p : A → ℝ) (a : A) :=
  if a ∈ D then
    (1 - ∑ x ∈ D.filter (fun x => r x ≤ r a), p x) / pos r a
  else
    (1 - (∑ x ∈ D, p x) - p a) / 5

theorem Listed.before (d : Listed r D) {a : A} (ha : a ∈ D) :
    top r a = D.filter (fun x => r x ≤ r a) := by
  ext x
  rw [mem_top,mem_filter]
  constructor
  · rintro (rfl | h)
    · exact ⟨ha,le_rfl⟩
    · exact ⟨Classical.byContradiction fun hn => (d.first _ ha x hn).not_gt h,h.le⟩
  · rintro ⟨hx,h⟩
    exact h.eq_or_lt.imp_left (fun he => d.unique hx ha he)

theorem Listed.after (d : Listed r D) {a : A} (ha : a ∉ D) :
    top r a = insert a D ∧ D.card = 4 := by
  have c : D.card < Fintype.card A := by
    rw [← card_univ]
    exact card_lt_card ⟨subset_univ _,fun h => ha (h (mem_univ _))⟩
  refine ⟨?_,by have := d.size;omega⟩
  ext x
  rw [mem_top,mem_insert]
  exact or_congr Iff.rfl ⟨fun h => Classical.byContradiction fun hn => h.ne (d.tied x hn _ ha),
    fun hx => d.first x hx _ ha⟩

theorem unreduced (hp : lottery p) (r : A → ℕ) (a : A) :
    row (entry r) a p = (1 - ∑ x ∈ top r a, p x) / (top r a).card := by
  have e : (1 - ∑ x ∈ top r a, p x) = ∑ x ∈ (top r a)ᶜ, p x := by
    rw [← hp.2,← sum_add_sum_compl (top r a) p,add_sub_cancel_left]
  rw [e,sum_div]
  unfold row
  rw [← sum_subset (subset_univ ((top r a)ᶜ)) (f := fun j => p j * entry r a j)
    (fun j _ hj => by
      have hj' : j ∈ top r a := by simpa using hj
      simp [entry,hj'])]
  refine sum_congr rfl fun j hj => ?_
  simp [entry,mem_compl.mp hj,div_eq_mul_inv]

theorem formula (d : Listed r D) (hp : lottery p) (a : A) :
    score r D p a = row (entry r) a p := by
  rw [unreduced hp]
  unfold score pos
  split
  next h => rw [d.before h]
  next h =>
    obtain ⟨e,c⟩ := d.after h
    rw [e,sum_insert h,card_insert_of_notMem h,c]
    norm_num
    ring

variable [Fintype V] (rank : V → A → ℕ) (display : V → Finset A) (v : V → ℝ)

def base (D : Finset A) (p : A → ℝ) := (1 - ∑ x ∈ D, p x) / 5

def objective (display : V → Finset A) (v : V → ℝ) (p : A → ℝ) (z : ℝ) :=
  z + ∑ i, v i * base (display i) p

def constraint (p : A → ℝ) (a : A) :=
  -p a / 5 + ∑ i ∈ univ.filter (fun i => a ∈ display i),
    v i * (score (rank i) (display i) p a - base (display i) p + p a / 5)

theorem identity (d : ∀ i, Listed (rank i) (display i)) (hv : lottery v) (hp : lottery p) (a : A) :
    constraint rank display v p a + ∑ i, v i * base (display i) p =
      row (matrix rank v) a p := by
  have e (i : V) : (if a ∈ display i then
      v i * (score (rank i) (display i) p a - base (display i) p + p a / 5) else 0) =
      v i * row (entry (rank i)) a p - v i * base (display i) p + v i * (p a / 5) := by
    rw [← formula (d i) hp]
    by_cases h : a ∈ display i
    · simp only [h,↓reduceIte];ring
    · simp only [score,h,↓reduceIte,base];ring
  rw [constraint,sum_filter]
  simp only [e,sum_add_distrib,sum_sub_distrib,← sum_mul,hv.2,one_mul]
  rw [row_average]
  unfold row
  ring

#print axioms formula
#print axioms identity
end FourRanks.Core.Insert.Program
