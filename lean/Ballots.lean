import Hull

/-! Proposition 1 at the level of individual rivals. Ranks start at one.
All omitted names tie after every reported name. A voter need only respect
the strict comparisons of that report. Names tied for last can be ordered
by utility in a completion. The proof also works for more general ties. -/
open Finset
noncomputable section
namespace FourRanks
variable {A : Type} [Fintype A]

def admissible (rank : A → ℕ) (u : A → ℝ) : Prop :=
  (∀ i, 0 ≤ u i) ∧ ∑ i, u i ≤ 1 ∧ ∀ i j, rank i < rank j → u j ≤ u i

def lottery (p : A → ℝ) : Prop := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

def gain (p u : A → ℝ) (a : A) : ℝ :=
  u a - ∑ j, p j * u j

variable [DecidableEq A]

def top (rank : A → ℕ) (a : A) : Finset A :=
  univ.filter fun j => j = a ∨ rank j < rank a

theorem mem_top (rank : A → ℕ) (a j : A) :
    j ∈ top rank a ↔ j = a ∨ rank j < rank a := by simp [top]

theorem card_pos (rank : A → ℕ) (a : A) : 0 < ((top rank a).card : ℝ) := by
  exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨a, (mem_top rank a a).mpr (Or.inl rfl)⟩)

def level (rank : A → ℕ) (a j : A) : ℝ :=
  if j ∈ top rank a then 1 / (top rank a).card else 0

def entry (rank : A → ℕ) (a j : A) : ℝ :=
  if j ∈ top rank a then 0 else 1 / (top rank a).card

theorem level_ok (rank : A → ℕ) (a : A) : admissible rank (level rank a) := by
  have hn : 0 ≤ 1 / ((top rank a).card : ℝ) := (one_div_pos.mpr (card_pos rank a)).le
  refine ⟨fun i => ?_, ?_, fun i j hij => ?_⟩
  · unfold level
    split
    · exact hn
    · exact le_rfl
  · unfold level
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul,
      mul_one_div, div_self (card_pos rank a).ne']
  · by_cases h : j ∈ top rank a
    · have hi : i ∈ top rank a := by
        apply (mem_top _ _ _).mpr
        right
        rcases (mem_top rank a j).mp h with rfl | hj
        · exact hij
        · exact lt_trans hij hj
      simp only [level, if_pos h, if_pos hi, le_refl]
    · rw [level, if_neg h, level]
      split
      · exact hn
      · exact le_rfl

theorem level_bound {rank : A → ℕ} {u : A → ℝ} (a : A) (hu : admissible rank u) :
    u a ≤ 1 / (top rank a).card := by
  apply (le_div_iff₀ (card_pos rank a)).mpr
  rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
  refine le_trans (b := ∑ j ∈ top rank a, u j) (sum_le_sum fun j h => ?_) ?_
  · rcases (mem_top rank a j).mp h with rfl | hj
    · exact le_rfl
    · exact hu.2.2 _ _ hj
  · exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => hu.1 j)).trans hu.2.1

omit [DecidableEq A] in
theorem gain_sum {p : A → ℝ} (hp : lottery p) (u : A → ℝ) (a : A) :
    gain p u a = ∑ j, p j * (u a - u j) := by
  simp only [gain, mul_sub, sum_sub_distrib, ← sum_mul, hp.2, one_mul]

theorem gain_upper {p u : A → ℝ} {rank : A → ℕ} (hp : lottery p)
    (hu : admissible rank u) (a : A) :
    gain p u a ≤ ∑ j, p j * entry rank a j := by
  rw [gain_sum hp]
  refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hp.1 j)
  unfold entry
  split
  next h =>
    apply sub_nonpos.mpr
    rcases (mem_top rank a j).mp h with rfl | hj
    · exact le_rfl
    · exact hu.2.2 _ _ hj
  next => exact (sub_le_self _ (hu.1 j)).trans (level_bound a hu)

theorem gain_attain {p : A → ℝ} (hp : lottery p) (rank : A → ℕ) (a : A) :
    gain p (level rank a) a = ∑ j, p j * entry rank a j := by
  rw [gain_sum hp]
  refine sum_congr rfl fun j _ => ?_
  have ha : a ∈ top rank a := (mem_top _ _ _).mpr (Or.inl rfl)
  by_cases h : j ∈ top rank a <;> simp [level, entry, h, ha]

#print axioms level_ok
#print axioms gain_upper
#print axioms gain_attain
end FourRanks
