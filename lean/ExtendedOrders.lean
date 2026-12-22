import LongBallots

/-! Six concrete ballot types for the matching lower bound at each
field size. Labels after the first three occur in their natural order. -/
noncomputable section
namespace FourRanks.Core.Insert
open Finset
variable {m s : ℕ}

def embed (hm : 3 ≤ m) : Fin 3 ↪ Fin m :=
  ⟨fun j => ⟨j.val,by omega⟩,fun _ _ h => Fin.ext (congrArg (@Fin.val m) h)⟩

def extend (m s : ℕ) (i : Fin 6) (x : Fin m) :=
  if h : x.val < 3 then orders i ⟨x.val,h⟩ else min (x.val + 1) (s + 1)

theorem extend_front (hm : 3 ≤ m) (hs : 3 ≤ s) (i : Fin 6) :
    Front (embed hm) (extend m s i) i := by
  constructor
  · intro j
    unfold extend
    split
    · rfl
    next l => exact (l j.isLt).elim
  · intro x hx
    have h : ¬ x.val < 3 := fun h => hx ⟨x.val,h⟩ rfl
    simp only [extend,h,↓reduceDIte]
    omega

theorem extend_prefix (hs : 3 ≤ s) (i : Fin 6) : Prefix s (extend m s i) := by
  let D := univ.filter fun x : Fin m => x.val < s
  have mem (x : Fin m) : x ∈ D ↔ x.val < s := by simp [D]
  have off (x : Fin m) (hx : x ∉ D) : extend m s i x = s+1 := by
    have h := mt (mem x).mpr hx
    unfold extend
    split
    · omega
    · omega
  have onD (x : Fin m) (hx : x ∈ D) :
      extend m s i x ≤ s ∧
        (∀ h : x.val < 3, extend m s i x = orders i ⟨x.val,h⟩) ∧
        (3 ≤ x.val → extend m s i x = x.val + 1) := by
    have h := (mem x).mp hx
    unfold extend
    split
    next l =>
      exact ⟨le_trans ((strict_orders i).1 ⟨x.val,l⟩).2 hs,fun _ => rfl,by omega⟩
    next l => exact ⟨by omega,fun he => (l he).elim,by omega⟩
  refine ⟨D,?_,?_,?_,?_⟩
  · have e : D.image Fin.val = range (min s m) := by
      ext n
      constructor
      · intro hn
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
        exact mem_range.mpr (lt_min ((mem x).mp hx) x.isLt)
      · intro hn
        have h := mem_range.mp hn
        exact mem_image.mpr ⟨⟨n,by omega⟩,(mem _).mpr (by dsimp;omega),rfl⟩
    rw [← card_image_of_injective D Fin.val_injective,e,card_range,Fintype.card_fin]
  · intro x hx y hy h
    obtain ⟨_,a,b⟩ := onD x hx
    obtain ⟨_,c,d⟩ := onD y hy
    rcases lt_or_ge x.val 3 with l|l <;> rcases lt_or_ge y.val 3 with z|z
    · rw [a l,c z] at h
      exact Fin.ext (congrArg (@Fin.val 3) ((strict_orders i).2 _ _ h))
    · rw [a l,d z] at h
      have := ((strict_orders i).1 ⟨x.val,l⟩).2
      omega
    · rw [b l,c z] at h
      have := ((strict_orders i).1 ⟨y.val,z⟩).2
      omega
    · rw [b l,d z] at h
      exact Fin.ext (Nat.add_right_cancel h)
  · intro x hx y hy
    rw [off y hy]
    exact Nat.lt_succ_of_le (onD x hx).1
  · intro x hx y hy
    rw [off x hx,off y hy]

#print axioms extend_front
#print axioms extend_prefix
end FourRanks.Core.Insert
