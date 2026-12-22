import FrontThree

/-! Throwing away all but four positions preserves compatibility. Rank
labels need only encode order, so the reduction also handles gaps. -/
noncomputable section
namespace FourRanks.Core.Insert
open Finset
variable {A V : Type} [Fintype A] [DecidableEq A]
    {s : ℕ} {r : A → ℕ} {w : ℝ}

def Prefix (s : ℕ) (r : A → ℕ) : Prop :=
  ∃ S : Finset A, S.card = min s (Fintype.card A) ∧ Set.InjOn r ↑S ∧
    (∀ i ∈ S, ∀ j ∉ S, r i < r j) ∧ (∀ i ∉ S, ∀ j ∉ S, r i = r j)

omit [DecidableEq A] in
theorem full (h : Fintype.card A ≤ s) : Prefix s r ↔ Function.Injective r := by
  constructor
  · rintro ⟨S,c,m,_⟩
    have e : S = univ := eq_univ_of_card S (c.trans (min_eq_right h))
    subst S
    exact fun i j t => m (mem_univ i) (mem_univ j) t
  · intro h'
    exact ⟨univ,by rw [card_univ,min_eq_right h],h'.injOn,by simp,by simp⟩

theorem erase (hs : 4 ≤ s) (h : Prefix s r) :
    ∃ f : A → ℕ, Permitted f ∧ ∀ i j, f i < f j → r i < r j := by
  by_cases c : Fintype.card A ≤ s
  · exact ⟨r,Or.inl ((full c).mp h),fun _ _ => id⟩
  obtain ⟨S,m,inS,first,_⟩ := h
  rw [min_eq_left (le_of_not_ge c)] at m
  let D := S.filter fun i => height r S i < 4
  have mem (i) : i ∈ D ↔ i ∈ S ∧ height r S i < 4 := mem_filter
  have sub : D ⊆ S := filter_subset _ _
  have image : D.image (height r S) = range 4 := by
    ext n
    constructor
    · intro hn
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
      exact mem_range.mpr ((mem i).mp hi).2
    · intro hn
      have h4 := mem_range.mp hn
      have hm : n ∈ S.image (height r S) := by
        rw [height_image S inS,m]
        exact mem_range.mpr (lt_of_lt_of_le h4 hs)
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
      exact mem_image.mpr ⟨i,(mem i).mpr ⟨hi,h4⟩,rfl⟩
  let f := fun i => if i ∈ D then height r S i else 4
  have onD (i) (hi : i ∈ D) : f i = height r S i := by simp [f,hi]
  have offD (i) (hi : i ∉ D) : f i = 4 := by simp [f,hi]
  have small (i) (hi : i ∈ D) : f i < 4 := (onD i hi) ▸ ((mem i).mp hi).2
  refine ⟨f,Or.inr ⟨D,?_,?_,?_,?_⟩,?_⟩
  · rw [← card_image_of_injOn (height_inj S inS |>.mono (show (D : Set A) ⊆ S from sub)),
      image,card_range]
  · intro i hi j hj h'
    rw [onD _ hi,onD _ hj] at h'
    exact height_inj S inS (sub hi) (sub hj) h'
  · intro i hi j hj
    rw [offD _ hj]
    exact small i hi
  · intro i hi j hj
    rw [offD _ hi,offD _ hj]
  · intro i j hij
    have hi : i ∈ D := by
      by_contra hi
      rw [offD _ hi] at hij
      by_cases hj : j ∈ D
      · exact (small j hj).not_gt hij
      · exact hij.ne (offD j hj).symm
    by_cases hj : j ∈ S
    · apply (height_strict inS (sub hi) hj).mp
      by_cases h' : j ∈ D
      · rwa [onD _ hi,onD _ h'] at hij
      · have l := ((mem i).mp hi).2
        exact lt_of_lt_of_le l (le_of_not_gt (fun k => h' ((mem j).mpr ⟨hj,k⟩)))
    · exact first i (sub hi) j hj

variable [Fintype V] (rank : V → A → ℕ)

theorem longer [Nonempty A] (hw : Sharp w) (hs : 4 ≤ s) (h : ∀ i, Prefix s (rank i)) :
    universal rank w ∧ finiteGuarantee rank w := by
  choose f perm cmp using fun i => erase hs (h i)
  have u : universal rank w := by
    intro v hv
    obtain ⟨p,hp,b⟩ := (guarantee f hw perm).1 v hv
    refine ⟨p,hp,fun a z hz => b a z (fun i => ?_)⟩
    exact ⟨(hz i).1,(hz i).2.1,fun j k e => (hz i).2.2 j k (cmp i j k e)⟩
  exact ⟨u,fun k hk => u _ (whole_lottery k hk)⟩

#print axioms erase
#print axioms longer
end FourRanks.Core.Insert
