import ShortUpper

/-! Two remarks on the model. Voters may be required to give all candidates
different utilities, and reporting more places never increases the worst loss. -/
open Finset Filter Topology
noncomputable section
namespace FourRanks
open Core.Insert (Prefix Bounds)
variable {A V : Type} [Fintype A] [Fintype V] {rank rank' : V → A → ℕ} {v : V → ℝ} {p : A → ℝ} {b : ℝ}

/-! ### Different utilities -/

/-- Some utilities that sum to one, are all different and respect a ballot. -/
theorem distinct_utilities [Nonempty A] (r : A → ℕ) :
    ∃ w : A → ℝ, admissible r w ∧ ∑ x, w x = 1 ∧ Function.Injective w := by
  let t (x : A) : ℕ := r x * Fintype.card A + Fintype.equivFin A x
  have lt (x : A) := (Fintype.equivFin A x).isLt
  have t_lt {x y : A} (h : r x < r y) : t x < t y := by
    have := Nat.mul_le_mul_right (Fintype.card A) (Nat.succ_le_of_lt h)
    have := lt x
    simp only [t,Nat.succ_mul] at *; omega
  have t_inj {x y : A} (h : t x = t y) : x = y := by
    rcases lt_trichotomy (r x) (r y) with k|k|k
    · exact absurd h (t_lt k).ne
    · simp only [t,k] at h
      exact (Fintype.equivFin A).injective (Fin.ext (by omega))
    · exact absurd h (t_lt k).ne'
  let c (x : A) : ℝ := (univ.filter fun y => t x ≤ t y).card
  have c_lt {x y : A} (h : t x < t y) : c y < c x := by
    refine Nat.cast_lt.mpr (card_lt_card ⟨fun z hz => ?_,fun k => ?_⟩)
    · have := (mem_filter.mp hz).2
      exact mem_filter.mpr ⟨mem_univ z,by omega⟩
    · have := (mem_filter.mp (k (mem_filter.mpr ⟨mem_univ x,le_rfl⟩))).2
      omega
  have c0 (x) : 0 < c x := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ x,le_rfl⟩⟩)
  have total : 0 < ∑ x, c x := sum_pos (fun x _ => c0 x) univ_nonempty
  have one : ∑ x, c x / ∑ y, c y = 1 := by rw [← sum_div,div_self total.ne']
  refine ⟨fun x => c x / ∑ y, c y,⟨fun x => (div_pos (c0 x) total).le,one.le,fun x y h => ?_⟩,one,fun x y h => ?_⟩
  · exact div_le_div_of_nonneg_right (c_lt (t_lt h)).le total.le
  · have h : c x = c y := (div_left_inj' total.ne').mp h
    rcases lt_trichotomy (t x) (t y) with k|k|k
    · exact absurd h (c_lt k).ne'
    · exact t_inj k
    · exact absurd h (c_lt k).ne

/-- A lottery that keeps the loss at b when all utilities of a voter differ
does so for all utilities. -/
theorem bounds_distinct (exactSum : Bool) :
    (∀ a u, (∀ i, admissible (rank i) (u i) ∧ Function.Injective (u i)) →
      (exactSum = true → ∀ i, ∑ x, u i x = 1) → regret v p u a ≤ b) ↔ Bounds rank v p b exactSum := by
  refine ⟨fun h a u hu sum => ?_,fun h a u hu => h a u fun i => (hu i).1⟩
  have : Nonempty A := ⟨a⟩
  choose w ok one inj using fun i => distinct_utilities (rank i)
  let mix (ε : ℝ) (i : V) (x : A) : ℝ := (1-ε) * u i x + ε * w i x
  have linear (ε : ℝ) : regret v p (mix ε) a = (1-ε) * regret v p u a + ε * regret v p w a := by
    unfold regret
    rw [mul_sum,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have : ∑ j, p j * mix ε i j = (1-ε) * ∑ j, p j * u i j + ε * ∑ j, p j * w i j := by
      rw [mul_sum,mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun j _ => by ring
    unfold gain
    rw [this]; ring
  have limit : Tendsto (fun ε : ℝ => (1-ε) * regret v p u a + ε * regret v p w a) (𝓝[>] 0) (𝓝 (regret v p u a)) := by
    have : Continuous fun ε : ℝ => (1-ε) * regret v p u a + ε * regret v p w a := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have apart : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i x y, x ≠ y → mix ε i x ≠ mix ε i y := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun x => eventually_all.mpr fun y => ?_
    by_cases e : u i x = u i y
    · filter_upwards [self_mem_nhdsWithin] with ε hε ne h
      simp only [mix,e,add_right_inj] at h
      exact ne (inj i (mul_left_cancel₀ (ne_of_gt hε) h))
    · have c : Continuous fun ε : ℝ => mix ε i x - mix ε i y := by fun_prop
      have t := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      filter_upwards [t.eventually_ne (b₂ := 0) (by simpa [mix,sub_eq_zero] using e)] with ε h _
      exact sub_ne_zero.mp h
  refine le_of_tendsto limit ?_
  filter_upwards [apart,Ioc_mem_nhdsGT one_pos] with ε ne hε
  have e0 : 0 ≤ ε := hε.1.le
  have e1 : 0 ≤ 1 - ε := sub_nonneg.mpr hε.2
  have total (i) : ∑ x, mix ε i x = (1-ε) * ∑ x, u i x + ε := by
    simp only [mix]
    rw [sum_add_distrib,← mul_sum,← mul_sum,one,mul_one]
  rw [← linear]
  refine h a (mix ε) (fun i => ⟨⟨fun x => ?_,?_,fun x y k => ?_⟩,fun x y k => ?_⟩) fun s i => ?_
  · exact add_nonneg (mul_nonneg e1 ((hu i).1 x)) (mul_nonneg e0 ((ok i).1 x))
  · rw [total]
    have := mul_le_mul_of_nonneg_left (hu i).2.1 e1
    linarith
  · exact add_le_add (mul_le_mul_of_nonneg_left ((hu i).2.2 x y k) e1)
      (mul_le_mul_of_nonneg_left ((ok i).2.2 x y k) e0)
  · by_contra n; exact ne i x y n k
  · rw [total,sum s i]; ring

/-! ### Fewer reported places -/

variable [DecidableEq A] {s t : ℕ} {r : A → ℕ}

omit [Fintype V] in
/-- Reporting only the first s of t places. -/
theorem shorter (hs : s ≤ t) (h : Prefix t r) : ∃ f : A → ℕ, Prefix s f ∧ ∀ x y, f x < f y → r x < r y := by
  obtain ⟨S,size,inS,first,_⟩ := h
  let D := S.filter fun x => height r S x < s
  have mem (x) : x ∈ D ↔ x ∈ S ∧ height r S x < s := mem_filter
  have sub : D ⊆ S := filter_subset _ _
  have image : D.image (height r S) = range (min s (Fintype.card A)) := by
    ext k
    rw [mem_image,mem_range]
    have all : k ∈ S.image (height r S) ↔ k < min t (Fintype.card A) := by
      rw [height_image S inS,size,mem_range]
    rw [mem_image] at all
    constructor
    · rintro ⟨x,hx,rfl⟩
      have := all.mp ⟨x,sub hx,rfl⟩
      have := ((mem x).mp hx).2
      omega
    · intro hk
      obtain ⟨ks,km⟩ := lt_min_iff.mp hk
      obtain ⟨x,hx,rfl⟩ := all.mpr (lt_min (ks.trans_le hs) km)
      exact ⟨x,(mem x).mpr ⟨hx,ks⟩,rfl⟩
  let f := fun x => if x ∈ D then height r S x else s
  have onD {x} (hx : x ∈ D) : f x = height r S x := if_pos hx
  have offD {x} (hx : x ∉ D) : f x = s := if_neg hx
  have small {x} (hx : x ∈ D) : f x < s := onD hx ▸ ((mem x).mp hx).2
  refine ⟨f,⟨D,?_,fun x hx y hy k => ?_,fun x hx y hy => ?_,fun x hx y hy => ?_⟩,fun x y k => ?_⟩
  · rw [← card_image_of_injOn ((height_inj S inS).mono (show (D : Set A) ⊆ S from sub)),image,card_range]
  · rw [onD hx,onD hy] at k
    exact height_inj S inS (sub hx) (sub hy) k
  · rw [offD hy]; exact small hx
  · rw [offD hx,offD hy]
  · have hx : x ∈ D := by
      by_contra hx
      rw [offD hx] at k
      by_cases hy : y ∈ D
      · exact (small hy).not_gt k
      · exact k.ne (offD hy).symm
    by_cases hy : y ∈ S
    · refine (height_strict inS (sub hx) hy).mp ?_
      by_cases h' : y ∈ D
      · rwa [onD hx,onD h'] at k
      · have : ¬ height r S y < s := fun l => h' ((mem y).mpr ⟨hy,l⟩)
        have := ((mem x).mp hx).2
        omega
    · exact first x (sub hx) y hy

/-- Ballots that make fewer comparisons lose at least as much. -/
theorem loss_fewer [Nonempty A] (hv : lottery v) (h : ∀ i x y, rank' i x < rank' i y → rank i x < rank i y) :
    loss rank v ≤ loss rank' v := by
  obtain ⟨p,hp,all⟩ := (loss_iff hv false).mp (le_refl (loss rank' v))
  exact (loss_iff hv false).mpr ⟨p,hp,fun a u hu =>
    all a u fun i => ⟨(hu i).1,(hu i).2.1,fun x y k => (hu i).2.2 x y (h i x y k)⟩⟩

theorem worst_shorter {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hs : s ≤ t) :
    worst (m := m) (Prefix t) n ≤ worst (m := m) (Prefix s) n := by
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  refine worst_le hn (prefix_exists m t) fun rank hr => ?_
  choose f hf using fun i => shorter hs (hr i)
  exact (loss_fewer (equal_lottery hn) fun i => (hf i).2).trans (loss_le_worst hn fun i => (hf i).1)

/-- A prefix that is long enough is a full ranking. -/
theorem prefix_full {m : ℕ} (h : m ≤ s) : Prefix (A := Fin m) s = Function.Injective :=
  funext fun _ => propext (Core.Insert.full (by simpa using h))

theorem worst_full {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (s : ℕ) :
    worst (m := m) Function.Injective n ≤ worst (m := m) (Prefix s) n := by
  rw [← prefix_full (le_max_left m s)]
  exact worst_shorter hm hn (le_max_right m s)

#print axioms bounds_distinct
#print axioms worst_shorter
#print axioms worst_full
end FourRanks
