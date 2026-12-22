import Loss
import Voters

/-! The lower bound 1/(s+1) for ballots of length s. Voter i reports the
names i, i+1, ..., i+s-1 in cyclic order. Against uniform rival weights a
fixed winner is unlisted on m-s of the m ballots, and then each of the other
m-s-1 unlisted names could be placed at position s+1. -/
open Finset
noncomputable section
namespace FourRanks
open Core.Insert (Prefix Electorates)

variable {m s : ℕ}

/-- Position of x on the ballot of voter i, with one tied class at the end. -/
def cyclic (m s : ℕ) (i x : Fin m) : ℕ := min (x - i).val s

section
variable [NeZero m]

theorem cyclic_prefix (hs : s ≤ m) (i : Fin m) : Prefix s (cyclic m s i) := by
  let D := univ.filter fun x : Fin m => (x - i).val < s
  have mem (x : Fin m) : x ∈ D ↔ (x - i).val < s := by simp [D]
  refine ⟨D,?_,?_,?_,?_⟩
  · have e : D.image (fun x => (x - i).val) = range s := by
      ext n
      simp only [mem_image,mem,mem_range]
      refine ⟨fun ⟨x,hx,e⟩ => e ▸ hx,fun h => ⟨i + ⟨n,by omega⟩,?_,?_⟩⟩ <;> simp [h]
    have inj : Function.Injective fun x : Fin m => (x - i).val :=
      fun x y h => sub_left_injective (Fin.val_injective h)
    rw [← card_image_of_injective D inj,e,card_range,Fintype.card_fin,min_eq_left hs]
  · intro x hx y hy h
    have a := (mem x).mp hx
    have b := (mem y).mp hy
    simp only [cyclic,min_eq_left a.le,min_eq_left b.le] at h
    exact sub_left_injective (Fin.val_injective h)
  · intro x hx y hy
    have a := (mem x).mp hx
    have b := mt (mem y).mpr hy
    unfold cyclic; omega
  · intro x hx y hy
    have a := mt (mem x).mpr hx
    have b := mt (mem y).mpr hy
    unfold cyclic; omega

theorem late_count (i : Fin m) :
    (univ.filter fun x : Fin m => s ≤ (x - i).val).card = m - s := by
  have e : (univ.filter fun x : Fin m => s ≤ (x - i).val).image (fun x => (x - i).val) =
      Ico s m := by
    ext n
    simp only [mem_image,mem_filter,mem_univ,true_and,mem_Ico]
    refine ⟨fun ⟨x,hx,e⟩ => e ▸ ⟨hx,(x - i).isLt⟩,fun h => ⟨i + ⟨n,h.2⟩,?_,?_⟩⟩ <;> simp [h.1]
  rw [← Nat.card_Ico,← e,card_image_of_injective _
    (fun x y h => sub_left_injective (Fin.val_injective h))]

theorem unlisted_pair (hs : s < m) {i a j : Fin m} (hj : s ≤ (j - i).val)
    (ha : s ≤ (a - i).val) (h : a ≠ j) : entry (cyclic m s i) a j = 1 / ((s : ℝ) + 1) := by
  have t : top (cyclic m s i) a = insert a (univ.filter fun x => ¬ s ≤ (x - i).val) := by
    ext x
    simp only [mem_top,mem_insert,mem_filter,mem_univ,true_and,cyclic]
    refine or_congr_right ?_
    omega
  have c : (top (cyclic m s i) a).card = s + 1 := by
    rw [t,card_insert_of_notMem (by simp [ha])]
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin m)))
      (fun x => s ≤ (x - i).val)
    rw [late_count,card_univ,Fintype.card_fin] at this
    omega
  have n : j ∉ top (cyclic m s i) a := by simp [t,h.symm,hj]
  simp [entry,n,c]

/-- What one ballot that omits j charges for electing j, summed over rivals. -/
theorem ballot_charge (hs : s < m) {i j : Fin m} (hj : s ≤ (j - i).val) :
    ((m : ℝ) - s - 1) / (s + 1) ≤ ∑ a, entry (cyclic m s i) a j := by
  let T := (univ.filter fun a : Fin m => s ≤ (a - i).val).erase j
  have c : (T.card : ℝ) = m - s - 1 := by
    rw [card_erase_of_mem (by simp [hj]),late_count]
    have : 1 ≤ m - s := by omega
    push_cast [this,hs.le]; ring
  calc
    _ = ∑ a ∈ T, entry (cyclic m s i) a j := by
      rw [sum_congr rfl fun a ha => unlisted_pair hs hj (by simpa using (mem_erase.mp ha).2)
        (mem_erase.mp ha).1,sum_const,nsmul_eq_mul,c]
      ring
    _ ≤ _ := sum_le_univ_sum_of_nonneg fun a => by unfold entry; split <;> positivity

theorem cyclic_loss (hs : s < m) :
    (1 - (2 * s + 1) / (m : ℝ)) / (s + 1) ≤ loss (cyclic m s) (equal m) := by
  have pos : 0 < m := by omega
  have hm : (0 : ℝ) < m := by exact_mod_cast pos
  have hv := equal_lottery pos
  rw [loss_value hv]
  refine le_value (q := equal m) hv fun j => ?_
  let T := univ.filter fun i : Fin m => s ≤ (j - i).val
  have c : (T.card : ℝ) = m - s := by
    have e : T = (univ.filter fun x : Fin m => s ≤ (x - j).val).image fun x => j - (x - j) := by
      ext i
      simp only [T,mem_filter,mem_univ,true_and,mem_image]
      refine ⟨fun h => ⟨j - i + j,by simpa using h,by abel⟩,?_⟩
      rintro ⟨x,hx,rfl⟩
      simpa using hx
    rw [e,card_image_of_injective _ (fun x y h => by simpa using h),late_count,
      Nat.cast_sub hs.le]
  have e : col (matrix (cyclic m s) (equal m)) (equal m) j =
      1 / m * (1 / m * ∑ i, ∑ a, entry (cyclic m s i) a j) := by
    simp only [col,matrix,equal,← mul_sum]
    rw [sum_comm]
  rw [e]
  have low : ((m : ℝ) - s) * ((m - s - 1) / (s + 1)) ≤ ∑ i, ∑ a, entry (cyclic m s i) a j := by
    refine le_trans (b := ∑ i ∈ T, ∑ a, entry (cyclic m s i) a j) ?_ ?_
    · rw [← c,← nsmul_eq_mul,← sum_const]
      exact sum_le_sum fun i hi => c ▸ ballot_charge hs (mem_filter.mp hi).2
    exact sum_le_univ_sum_of_nonneg fun i => sum_nonneg fun a _ => by
      unfold entry; split <;> positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left low
    (by positivity)) (by positivity))
  field_simp
  nlinarith [Nat.cast_nonneg (α := ℝ) s,mul_nonneg (Nat.cast_nonneg (α := ℝ) s)
    (Nat.cast_nonneg (α := ℝ) s)]

end

/-- No bound below 1/(s+1) holds for all fields when only s places are read. -/
theorem short_lower {b : ℝ} (h : ∀ m, 2 ≤ m → ∀ n, 0 < n → worst (m := m) (Prefix s) n ≤ b) :
    1 / ((s : ℝ) + 1) ≤ b := by
  by_contra! lt
  obtain ⟨k,hk⟩ := exists_nat_gt ((2 * s + 1) / ((s + 1) * (1 / ((s : ℝ) + 1) - b)))
  let m := k + s + 2
  have : NeZero m := ⟨by omega⟩
  have hs : s < m := by omega
  have up := (cyclic_loss hs).trans ((loss_le_worst (by omega)
    fun i => cyclic_prefix hs.le i).trans (h m (by omega) m (by omega)))
  have km : (k : ℝ) < m := by exact_mod_cast (by omega : k < m)
  have hm : (0 : ℝ) < m := (Nat.cast_nonneg k).trans_lt km
  have gap := sub_pos.mpr lt
  have key := (div_lt_iff₀ (by positivity)).mp (hk.trans km)
  have e : (1 - (2 * s + 1) / (m : ℝ)) / (s + 1) =
      1 / ((s : ℝ) + 1) - (2 * s + 1) / m / (s + 1) := by ring
  rw [e] at up
  have : (2 * (s : ℝ) + 1) / m / (s + 1) < 1 / ((s : ℝ) + 1) - b := by
    rw [div_div,div_lt_iff₀ (by positivity)]
    linarith
  linarith

#print axioms short_lower
end FourRanks
