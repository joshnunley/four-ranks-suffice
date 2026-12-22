import WholeValue

/-! Whole voters with three reported places, seventh part: the two shapes come
out of the integer problem, and their losses are the paper's formulas. -/
open Finset
noncomputable section
namespace FourRanks.Three
open Core.Insert (Prefix pos)
variable {A : Type} [Fintype A] [DecidableEq A] {n t : ℕ} {rank : Fin n → A → ℕ} {g : Fin 4 → A}
  {spot : Fin n → Fin 4 → Fin 4} {r : A → ℕ}

theorem types_inj : Function.Injective types := by
  have : ∀ v w, types v = types w → v = w := by decide +kernel
  exact this

/-- The type of a ballot i j x. -/
def code (i j : Fin 3) : Fin 12 := ![![0,6,7],![8,0,9],![10,11,0]] i j

theorem Turn.at (hg : Function.Injective g) {i j : Fin 3} (ne : i ≠ j) (h : Turn g i j r) :
    At g r (types (code i j)) := by
  obtain ⟨x,hx,he⟩ := h
  obtain ⟨h₁,h₂,_⟩ := ballot_places he
  have other (a : Fin 4) (n₁ : a ≠ i.castSucc) (n₂ : a ≠ j.castSucc) : pos r (g a) = 4 := place_other he (by
    rintro ⟨k,hk⟩
    fin_cases k
    · exact n₁ (hg hk).symm
    · exact n₂ (hg hk).symm
    · exact hx ⟨a,hk.symm⟩)
  intro a
  have key : ∀ i j : Fin 3, i ≠ j → ∀ a : Fin 4, a = i.castSucc ∧ types (code i j) a = 0 ∨
      a = j.castSucc ∧ types (code i j) a = 1 ∨
      a ≠ i.castSucc ∧ a ≠ j.castSucc ∧ types (code i j) a = 3 := by decide +kernel
  rcases key i j ne a with ⟨rfl,k⟩|⟨rfl,k⟩|⟨n₁,n₂,k⟩ <;> rw [k]
  · exact h₁
  · exact h₂
  · exact other a n₁ n₂

/-- Reading the kind of a ballot off its type. -/
theorem kind_iff (hA : 3 ≤ Fintype.card A) (hg : Function.Injective g) (hr : Prefix 3 r) {w : Fin 12}
    (h : At g r (types w)) (k : Fin 3) : Kind g k r ↔ w = k.castLE (by norm_num) := by
  refine ⟨fun hk => types_inj (h.unique (hk.at hg)),?_⟩
  rintro rfl
  have key : ∀ k : Fin 3, types (k.castLE (by norm_num)) k.castSucc = 0 ∧
      types (k.castLE (by norm_num)) 3 = 1 ∧ ∀ c, types (k.castLE (by norm_num)) c ≠ 2 := by decide +kernel
  exact from_spots hA hr h (key k).1 (key k).2.1 (key k).2.2

theorem turn_iff (hA : 3 ≤ Fintype.card A) (hg : Function.Injective g) (hr : Prefix 3 r) {w : Fin 12}
    (h : At g r (types w)) {i j : Fin 3} (ne : i ≠ j) : Turn g i j r ↔ w = code i j := by
  refine ⟨fun hk => types_inj (h.unique (hk.at hg ne)),?_⟩
  rintro rfl
  have key : ∀ i j : Fin 3, i ≠ j → types (code i j) i.castSucc = 0 ∧
      types (code i j) j.castSucc = 1 ∧ ∀ c, types (code i j) c ≠ 2 := by decide +kernel
  exact from_spots hA hr h (key i j ne).1 (key i j ne).2.1 (key i j ne).2.2

theorem voters_congr {P Q : Fin n → Prop} (h : ∀ i, P i ↔ Q i) : voters P = voters Q := by
  unfold voters; congr 1; ext i; simp [h]

/-- The shapes follow from the integer problem. -/
theorem shapes (hA : 3 ≤ Fintype.card A) (hg : Function.Injective g) (hr : ∀ i, Prefix 3 (rank i))
    (hs : ∀ i, At g (rank i) (spot i)) (all : ∀ i, ∃ w, spot i = types w) :
    (n = 3 * t + 1 → second (rows spot) (cols spot) ≤ 31104 →
      ∃ g' : Fin 4 → A, Function.Injective g' ∧ ShapeOne g' rank t) ∧
    (n = 3 * t + 2 → second (rows spot) (cols spot) ≤ 26028 →
      ∃ g' : Fin 4 → A, Function.Injective g' ∧ ShapeTwo g' rank t) := by
  choose kind hk using all
  have hs' (i) : At g (rank i) (types (kind i)) := hk i ▸ hs i
  let c (w : Fin 12) : ℤ := voters fun i => kind i = w
  have sum (f : Fin 12 → ℤ) : ∑ i, f (kind i) = ∑ w, c w * f w := by
    rw [← sum_fiberwise univ kind]
    refine sum_congr rfl fun w _ => ?_
    rw [sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2],sum_const,nsmul_eq_mul]
    simp only [c,voters]
    congr
  have hrow : rows spot = rowsOf c := by
    funext a
    simp only [rows,rowsOf,hk]; exact sum fun w => rowDev (types w) a
  have hcol : cols spot = colsOf c := by
    funext a
    simp only [cols,colsOf,hk]; exact sum fun w => colDev (types w) a
  have total : firsts c 0 + firsts c 1 + firsts c 2 = n := by
    have := sum fun _ => 1
    simp only [mul_one,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at this
    rw [this]
    simp [Fin.sum_univ_succ,firsts]; ring
  have nonneg (w) : 0 ≤ c w := Int.natCast_nonneg _
  have some (i) : 0 < c (kind i) := by
    have : 0 < voters fun j => kind j = kind i := by
      unfold voters
      exact Finset.card_pos.mpr ⟨i,by simp⟩
    simp only [c]; exact_mod_cast this
  have kinds (k : Fin 3) : (voters fun i => Kind g k (rank i) : ℤ) = c (k.castLE (by norm_num)) := by
    simp only [c]; exact_mod_cast voters_congr fun i => kind_iff hA hg (hr i) (hs' i) k
  have turns {i j : Fin 3} (ne : i ≠ j) : (voters fun l => Turn g i j (rank l) : ℤ) = c (code i j) := by
    simp only [c]; exact_mod_cast voters_congr fun l => turn_iff hA hg (hr l) (hs' l) ne
  rw [hrow,hcol]
  constructor
  · intro hn le
    obtain ⟨k,k3,h⟩ := (minimizers (t := t) (r := 1) nonneg (by rw [total,hn]; push_cast; ring)).1 rfl le
    have h (w) : c w = (if w.val < 3 then (t:ℤ) else 0) + if w = k then 1 else 0 := by linarith [h w]
    have pick : ∀ k : Fin 12, k.val < 3 → ∃ σ : Fin 3 → Fin 3, Function.Injective σ ∧
        (σ 0).castLE (by norm_num) ≠ k ∧ (σ 1).castLE (by norm_num) ≠ k ∧ (σ 2).castLE (by norm_num) = k := by
      decide +kernel
    obtain ⟨σ,hσ,s₀,s₁,s₂⟩ := pick k k3
    have count (l : Fin 3) : (voters fun i => Kind (relabel g σ) l (rank i) : ℤ) =
        t + if (σ l).castLE (by norm_num) = k then 1 else 0 := by
      rw [voters_congr fun i => kind_relabel hσ l,kinds,h,if_pos (show ((σ l).castLE (by norm_num : 3 ≤ 12)).val < 3 from (σ l).isLt)]
    refine ⟨relabel g σ,relabel_inj hg hσ,fun i => ?_,?_,?_,?_⟩
    · have low : (kind i).val < 3 := by
        by_contra far
        have := some i
        rw [h,if_neg far,if_neg fun e : kind i = k => far (e ▸ k3)] at this
        omega
      obtain ⟨l,hl⟩ := (Finite.injective_iff_surjective.mp hσ) ⟨_,low⟩
      exact ⟨l,(kind_relabel hσ l).mpr ((kind_iff hA hg (hr i) (hs' i) _).mpr (by rw [hl]; rfl))⟩
    · have := count 0; rw [if_neg s₀] at this; exact_mod_cast this
    · have := count 1; rw [if_neg s₁] at this; exact_mod_cast this
    · have := count 2; rw [if_pos s₂] at this; exact_mod_cast this
  · intro hn le
    obtain ⟨k,k6,h⟩ := (minimizers (t := t) (r := 2) nonneg (by rw [total,hn]; push_cast; ring)).2 rfl le
    have h (w) : c w = (if w.val < 3 then (t:ℤ) else 0) + ((if w = k then 1 else 0) + if w = third k then 1 else 0) := by
      linarith [h w]
    have pick : ∀ k : Fin 12, 6 ≤ k.val → ∃ σ : Fin 3 → Fin 3, Function.Injective σ ∧
        (σ 0).castLE (by norm_num) ≠ third k ∧ (σ 1).castLE (by norm_num) ≠ third k ∧
        (σ 2).castLE (by norm_num) = third k ∧ code (σ 1) (σ 0) = k ∧ k ≠ third k ∧ (third k).val < 3 := by
      decide +kernel
    obtain ⟨σ,hσ,s₀,s₁,s₂,s₃,s₄,s₅⟩ := pick k k6
    have ne : σ 1 ≠ σ 0 := fun e => absurd (hσ e) (by decide)
    have count (l : Fin 3) : (voters fun i => Kind (relabel g σ) l (rank i) : ℤ) =
        t + if (σ l).castLE (by norm_num) = third k then 1 else 0 := by
      have : (σ l).castLE (by norm_num) ≠ k := fun e => by
        have := congrArg Fin.val e
        have := (σ l).isLt
        simp only [Fin.val_castLE] at *; omega
      rw [voters_congr fun i => kind_relabel hσ l,kinds,h,if_pos (show ((σ l).castLE (by norm_num : 3 ≤ 12)).val < 3 from (σ l).isLt),if_neg this,zero_add]
    refine ⟨relabel g σ,relabel_inj hg hσ,fun i => ?_,?_,?_,?_,?_⟩
    · by_cases low : (kind i).val < 3
      · obtain ⟨l,hl⟩ := (Finite.injective_iff_surjective.mp hσ) ⟨_,low⟩
        exact Or.inr ⟨l,(kind_relabel hσ l).mpr ((kind_iff hA hg (hr i) (hs' i) _).mpr (by rw [hl]; rfl))⟩
      · refine Or.inl ((turn_relabel hσ 1 0).mpr ((turn_iff hA hg (hr i) (hs' i) ne).mpr ?_))
        rw [s₃]
        by_contra n
        have := some i
        rw [h,if_neg low,if_neg n,if_neg fun e : kind i = third k => low (e ▸ s₅)] at this
        omega
    · have := count 0; rw [if_neg s₀] at this; exact_mod_cast this
    · have := count 1; rw [if_neg s₁] at this; exact_mod_cast this
    · have := count 2; rw [if_pos s₂] at this; exact_mod_cast this
    · have : (voters fun i => Turn (relabel g σ) 1 0 (rank i) : ℤ) = 1 := by
        rw [voters_congr fun i => turn_relabel hσ 1 0,turns ne,s₃,h,if_neg (by omega),if_pos rfl,if_neg s₄]
        norm_num
      exact_mod_cast this

#print axioms shapes
end FourRanks.Three
