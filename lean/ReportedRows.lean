import TailMass

/-! D is the set of four individually reported names. The others
share a last rank. The ballot coefficients use the full electorate
of candidates, including the names dropped by thresholding. -/
noncomputable section
namespace FourRanks
open Finset
variable {A : Type} [Fintype A] [DecidableEq A] {r : A → ℕ}
  {D S : Finset A} {p : A → ℝ}

structure Report (r : A → ℕ) (D : Finset A) : Prop where
  count : D.card = 4
  unique : Set.InjOn r ↑D
  earlier : ∀ i ∈ D, ∀ j ∉ D, r i < r j
  tied : ∀ i ∉ D, ∀ j ∉ D, r i = r j

omit [Fintype A] in
theorem Report.single (h : Report r D) (hk : (S \ D).card ≤ 1) :
    Set.InjOn r ↑S := by
  intro i hi j hj he
  by_cases h1 : i ∈ D
  · by_cases h2 : j ∈ D
    · exact h.unique h1 h2 he
    · exact absurd he (h.earlier i h1 j h2).ne
  · by_cases h2 : j ∈ D
    · exact absurd he.symm (h.earlier j h2 i h1).ne
    · exact card_le_one.mp hk _ (mem_sdiff.mpr ⟨hi,h1⟩) _ (mem_sdiff.mpr ⟨hj,h2⟩)

theorem reported_split (r : A → ℕ) (D : Finset A) (hz : ∀ j ∉ S, p j = 0) (i : A) :
    rowMean (entry r) p i =
      ((∑ j ∈ S ∩ D, if j ∈ top r i then 0 else p j) +
       (∑ j ∈ S \ D, if j ∈ top r i then 0 else p j)) / (top r i).card := by
  unfold rowMean
  rw [sum_inter_add_sum_sdiff,sum_div,← sum_subset (subset_univ S)
    (f:=fun j => p j * entry r i j) (fun j _ hj => by rw [hz j hj,zero_mul])]
  apply sum_congr rfl
  intro j _
  unfold entry
  split <;> simp [div_eq_mul_inv]

theorem Report.back (h : Report r D) (hz : ∀ j ∉ S, p j = 0) {i : A} (hi : i ∈ S \ D) :
    rowMean (entry r) p i = ((∑ j ∈ S \ D, p j) - p i) / 5 := by
  have hu := (mem_sdiff.mp hi).2
  have ht : top r i = insert i D := by
    ext j
    rw [mem_top,mem_insert]
    refine or_congr_right  ⟨?_,fun hj => h.earlier j hj i hu⟩
    intro hj
    exact Classical.byContradiction fun h' => hj.ne (h.tied j h' i hu)
  have hc : ((top r i).card:ℝ) = 5 := by rw [ht,card_insert_of_notMem hu,h.count]; norm_num
  rw [reported_split r D hz,hc,ht]
  have h1 : (∑ j ∈ S ∩ D, if j ∈ insert i D then 0 else p j) = 0 :=
    sum_eq_zero fun j hj => if_pos (mem_insert_of_mem (mem_inter.mp hj).2)
  rw [h1,zero_add]
  congr 1
  rw [eq_sub_iff_add_eq,← sum_erase_add _ p hi]
  rw [← sum_erase_add _ (fun j => if j ∈ insert i D then 0 else p j) hi,if_pos (mem_insert_self _ _),add_zero]
  congr 1
  refine sum_congr rfl fun j hj => if_neg ?_
  exact fun h' => (mem_insert.mp h').elim (mem_erase.mp hj).1
    (mem_sdiff.mp (mem_erase.mp hj).2).2

theorem Report.front (h : Report r D) (hz : ∀ j ∉ S, p j = 0)
    (hp : ∀ j, 0 ≤ p j) {i : A} (hi : i ∈ S ∩ D) :
    rowMean (entry r) p i ≤
      suffix r (S ∩ D) p (∑ j ∈ S \ D, p j) (height r (S ∩ D) i + 1) /
        ((height r (S ∩ D) i:ℝ)+1) := by
  have hD := (mem_inter.mp hi).2
  have hu : Set.InjOn r ↑(S ∩ D) :=
    fun _ h1 _ h2 => h.unique (mem_inter.mp h1).2 (mem_inter.mp h2).2
  have h1 : (∑ j ∈ S ∩ D, if j ∈ top r i then 0 else p j) =
      leftMass r (S ∩ D) p (height r (S ∩ D) i + 1) := by
    apply sum_congr rfl
    intro j hj
    have he : height r (S ∩ D) i + 1 ≤ height r (S ∩ D) j ↔ r i < r j :=
      height_strict hu hi hj
    by_cases ht : j ∈ top r i
    · have hh : r j ≤ r i := by
        rcases (mem_top r i j).mp ht with rfl|e
        · exact le_rfl
        · exact e.le
      rw [if_pos ht,if_neg (mt he.mp (not_lt.mpr hh))]
    · have hh : r i < r j := by
        rcases lt_trichotomy (r i) (r j) with he'|he'|he'
        · exact he'
        · exact (ht ((mem_top r i j).mpr (Or.inl (hu hj hi he'.symm)))).elim
        · exact (ht ((mem_top r i j).mpr (Or.inr he'))).elim
      rw [if_neg ht,if_pos (he.mpr hh)]
  have h2 : (∑ j ∈ S \ D, if j ∈ top r i then 0 else p j) = ∑ j ∈ S \ D, p j := by
    apply sum_congr rfl
    intro j hj
    refine if_neg fun h' => ?_
    have hl := h.earlier i hD j (mem_sdiff.mp hj).2
    rcases (mem_top r i j).mp h' with rfl|e
    · exact lt_irrefl _ hl
    · exact (not_lt.mpr hl.le) e
  have hd : height r (S ∩ D) i + 1 ≤ (top r i).card := by
    apply Nat.succ_le_of_lt
    apply card_lt_card
    refine ⟨fun j hj => (mem_top r i j).mpr (Or.inr (mem_filter.mp hj).2),?_⟩
    intro hh
    exact lt_irrefl _ (mem_filter.mp (hh ((mem_top r i i).mpr (Or.inl rfl)))).2
  rw [reported_split r D hz,h1,h2]
  apply div_le_div_of_nonneg_left _ (by positivity) (by exact_mod_cast hd)
  refine add_nonneg (sum_nonneg fun j _ => ?_) (sum_nonneg fun j _ => hp j)
  split
  · exact hp j
  · exact le_rfl

#print axioms reported_split
namespace Report
#print axioms single
#print axioms back
#print axioms front
end Report
end FourRanks
