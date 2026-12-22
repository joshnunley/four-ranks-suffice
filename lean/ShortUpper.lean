import PrefixForm
import ShortLower

/-! Ballots that report one or two names. For one name the rival lottery
itself is a good winner lottery. For two names each candidate receives
max (q/2) (2q - a), with a chosen so that the probabilities sum to one. -/
open Finset
noncomputable section
namespace FourRanks
open Core.Insert (Prefix)
variable {A : Type} [Fintype A] [DecidableEq A] {r : A → ℕ} {q p : A → ℝ}

theorem one_place (h : Prefix 1 r) (hm : 1 ≤ Fintype.card A) (hq : lottery q) :
    form (entry r) q q ≤ 1/2 := by
  obtain ⟨e,he⟩ := h.reports hm
  rw [he.form_eq hq]
  have nn : 0 ≤ ∑ x ∈ (univ.image e)ᶜ, q x ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have t : ∑ x ∈ (univ.image e)ᶜ, q x * ((rest e q - q x) / (((1:ℕ) : ℝ) + 1)) =
      (rest e q ^ 2 - ∑ x ∈ (univ.image e)ᶜ, q x ^ 2) / 2 := by
    rw [sub_div,sum_div,sq (rest e q)]
    nth_rw 2 [rest]
    rw [sum_mul,sum_div,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by push_cast; ring
  rw [t,rest_eq he.inj hq]
  generalize ∑ x ∈ (univ.image e)ᶜ, q x ^ 2 = N at nn
  simp
  nlinarith [sq_nonneg (q (e 0))]

/-- Unnormalized response for two places at the threshold a. -/
def two (q : A → ℝ) (a : ℝ) (x : A) : ℝ := max (q x / 2) (2 * q x - a)

omit [DecidableEq A] in
theorem two_exists (hq : lottery q) : ∃ a, lottery (two q a) := by
  let f (a : ℝ) := ∑ x, two q a x
  have c : Continuous f := continuous_finsetSum _ fun _ _ =>
    continuous_const.max (continuous_const.sub continuous_id)
  have h0 : 1 ≤ f 0 := by
    have : ∑ x, 2 * q x ≤ f 0 := sum_le_sum fun x _ => by simp [two]
    rw [← mul_sum,hq.2] at this
    linarith
  have h2 : f 2 ≤ 1 := by
    have : f 2 ≤ ∑ x, q x := sum_le_sum fun x _ => by
      have := single_le_sum (fun y _ => hq.1 y) (mem_univ x)
      rw [hq.2] at this
      exact max_le (by linarith [hq.1 x]) (by linarith)
    exact this.trans_eq hq.2
  obtain ⟨a,_,ha⟩ := intermediate_value_Icc' (show (0:ℝ) ≤ 2 by norm_num) c.continuousOn
    (show (1:ℝ) ∈ Set.Icc (f 2) (f 0) from ⟨h2,h0⟩)
  exact ⟨a,fun x => le_max_of_le_left (by linarith [hq.1 x]),ha⟩

omit [DecidableEq A] in
/-- The mean winning probability under the rival lottery is at least a. -/
theorem two_mean {a : ℝ} (hq : lottery q) (hp : lottery (two q a)) :
    a ≤ ∑ x, q x * two q a x := by
  have h : ∑ x, a * (2 * two q a x - q x) ≤ ∑ x, q x * two q a x := by
    refine sum_le_sum fun x _ => ?_
    unfold two
    rcases max_cases (q x / 2) (2 * q x - a) with ⟨e,_⟩|⟨e,_⟩ <;> rw [e]
    · nlinarith [sq_nonneg (q x)]
    · nlinarith [sq_nonneg (q x - a)]
  rw [← mul_sum,sum_sub_distrib,← mul_sum,hp.2,hq.2] at h
  linarith

theorem two_places (h : Prefix 2 r) (hm : 2 ≤ Fintype.card A) (hq : lottery q) {a : ℝ}
    (hp : lottery (two q a)) : form (entry r) q (two q a) ≤ 1/3 := by
  obtain ⟨e,he⟩ := h.reports hm
  have mean := two_mean hq hp
  rw [he.form_eq hp]
  have split := sum_add_sum_compl (univ.image e) fun x => q x * two q a x
  rw [sum_image he.inj.injOn,Fin.sum_univ_two] at split
  have t : ∑ x ∈ (univ.image e)ᶜ, q x * ((rest e (two q a) - two q a x) / (((2:ℕ) : ℝ) + 1)) =
      (rest e q * rest e (two q a) - ∑ x ∈ (univ.image e)ᶜ, q x * two q a x) / 3 := by
    rw [sub_div,sum_div]
    nth_rw 2 [rest]
    rw [sum_mul,sum_div,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by push_cast; ring
  rw [t,rest_eq he.inj hq,rest_eq he.inj hp]
  have f0 : (univ.filter fun j : Fin 2 => j ≤ 0) = {0} := by decide
  have f1 : (univ.filter fun j : Fin 2 => j ≤ 1) = univ := by decide
  simp only [Fin.sum_univ_two,f0,f1,sum_singleton]
  have total : q (e 0) + q (e 1) ≤ 1 := by
    have := sum_le_univ_sum_of_nonneg (s := univ.image e) hq.1
    rwa [sum_image he.inj.injOn,Fin.sum_univ_two,hq.2] at this
  have x0 := hq.1 (e 0)
  have y0 := hq.1 (e 1)
  have p1 : q (e 0) / 2 ≤ two q a (e 0) := le_max_left _ _
  have p2 : 2 * q (e 0) - a ≤ two q a (e 0) := le_max_right _ _
  have q1 : q (e 1) / 2 ≤ two q a (e 1) := le_max_left _ _
  have q2 : 2 * q (e 1) - a ≤ two q a (e 1) := le_max_right _ _
  have key : 0 ≤ (two q a (e 0) - 2 * q (e 0) + a) + (two q a (e 1) - q (e 1) / 2) +
      (q (e 0) + q (e 1) / 2) * (two q a (e 0) - two q a (e 1)) := by
    rcases le_total (q (e 1)) (q (e 0)) with le|le
    · have mono : two q a (e 1) ≤ two q a (e 0) := max_le_max (by linarith) (by linarith)
      have := mul_nonneg (show 0 ≤ q (e 0) + q (e 1) / 2 by linarith) (sub_nonneg.mpr mono)
      linarith
    · have lip : two q a (e 1) ≤ two q a (e 0) + 2 * (q (e 1) - q (e 0)) :=
        max_le (by linarith) (by linarith)
      nlinarith [mul_nonneg (show 0 ≤ q (e 0) + q (e 1) / 2 by linarith) (sub_nonneg.mpr lip),
        mul_nonneg (show 0 ≤ 3/4 - (q (e 0) + q (e 1) / 2) by linarith) (sub_nonneg.mpr le)]
  norm_num
  nlinarith

variable {n : ℕ} {b : ℝ}

theorem prefix_exists (m s : ℕ) : ∃ r : Fin m → ℕ, Prefix s r := by
  let f (x : Fin m) := min x.val s
  let D := univ.filter fun x : Fin m => x.val < s
  have mem (x : Fin m) : x ∈ D ↔ x.val < s := by simp [D]
  refine ⟨f,D,?_,?_,?_,?_⟩
  · have : D.image Fin.val = range (min s m) := by
      ext k
      simp only [mem_image,mem,mem_range,lt_min_iff]
      exact ⟨fun ⟨x,h,e⟩ => e ▸ ⟨h,x.isLt⟩,fun h => ⟨⟨k,h.2⟩,h.1,rfl⟩⟩
    rw [← card_image_of_injective D Fin.val_injective,this,card_range,Fintype.card_fin]
  · intro x hx y hy h
    have a := (mem x).mp hx
    have b := (mem y).mp hy
    simp only [f,min_eq_left a.le,min_eq_left b.le] at h
    exact Fin.ext h
  · intro x hx y hy
    have a := (mem x).mp hx
    have b := mt (mem y).mpr hy
    simp only [f]; omega
  · intro x hx y hy
    have a := mt (mem x).mpr hx
    have b := mt (mem y).mpr hy
    simp only [f]; omega

/-- With one reported place the sharp uniform loss is 1/2. -/
theorem sharp_one : (∀ m, 2 ≤ m → ∀ n, 0 < n → worst (m := m) (Prefix 1) n ≤ b) ↔ 1/2 ≤ b := by
  refine ⟨fun h => by simpa [one_add_one_eq_two] using short_lower h,fun h m hm n hn => ?_⟩
  have : Nonempty (Fin m) := ⟨⟨0,by omega⟩⟩
  refine worst_le hn (prefix_exists m 1) fun rank hr => (loss_le_of_response (equal_lottery hn)
    fun q hq => ⟨q,hq,fun i => one_place (hr i) (by simp; omega) hq⟩).trans h

/-- With two reported places the sharp uniform loss is 1/3. -/
theorem sharp_two : (∀ m, 2 ≤ m → ∀ n, 0 < n → worst (m := m) (Prefix 2) n ≤ b) ↔ 1/3 ≤ b := by
  refine ⟨fun h => ?_,fun h m hm n hn => ?_⟩
  · have := short_lower h
    norm_num at this ⊢
    exact this
  have : Nonempty (Fin m) := ⟨⟨0,by omega⟩⟩
  refine worst_le hn (prefix_exists m 2) fun rank hr => (loss_le_of_response (equal_lottery hn)
    fun q hq => ?_).trans h
  obtain ⟨a,ha⟩ := two_exists hq
  exact ⟨_,ha,fun i => two_places (hr i) (by simpa using hm) hq ha⟩

#print axioms sharp_one
#print axioms sharp_two
end FourRanks
