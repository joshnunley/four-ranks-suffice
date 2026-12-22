import FullBallot
import Average

/-! Bounds for the first response on one full ballot, used for four voters.
The response is `cut q t`, and its positive coordinates are the active names.
An inactive name in the first or second place lowers the payoff. -/
open Finset
noncomputable section
namespace FourRanks.Early
open Core.Insert (pos pos_one pos_lt pos_eq)

/-! ### Quadratic bounds
R j is the response mass from position j on, and d is the number of names kept. -/

variable {R : ℕ → ℝ}

theorem five_kept (h0 : R 0 = 1) (hz : R 5 = 0) : numFull R 5 ≤ 264/1000 * (1 + 5 * (3/25)) := by
  norm_num [numFull,sum_range_succ,h0,hz]
  linarith only [sq_nonneg (R 1 - 731/1045),sq_nonneg (R 2 - 2916/5225),sq_nonneg (R 3 - 93/209),
    sq_nonneg (R 4 - 1476/5225),sq_nonneg ((R 1 - 731/1045) - (R 2 - 2916/5225)),
    sq_nonneg ((R 2 - 2916/5225) - (R 3 - 93/209)),sq_nonneg ((R 3 - 93/209) - (R 4 - 1476/5225))]

/-- Five or more kept names. -/
theorem many_kept (h0 : R 0 = 1) {d : ℕ} (hd : 5 ≤ d) (hz : R d = 0) :
    numFull R d ≤ 264/1000 * (1 + d * (3/25)) := by
  obtain rfl|⟨n,rfl⟩ : d = 5 ∨ ∃ n, d = n + 6 := by
    rcases hd.eq_or_lt with h|h
    · exact Or.inl h.symm
    · exact Or.inr ⟨d - 6,by omega⟩
  · exact_mod_cast five_kept h0 hz
  · have h := tail_sum R h0 (n+3)
    rw [num_next,hz,mul_zero,zero_div,add_zero]
    have : 0 ≤ R (n+3+2)^2 / (2*(((n+3 : ℕ) : ℝ)+3)) := by positivity
    rw [show n + 3 + 2 = n + 5 from rfl] at h this
    push_cast at h this ⊢
    have := Nat.cast_nonneg (α := ℝ) n
    linarith

theorem four_kept (h0 : R 0 = 1) (hz : R 4 = 0) : numFull R 4 ≤ 17267/62900 * (1 + 4 * (3/25)) := by
  norm_num [numFull,sum_range_succ,h0,hz]
  linarith only [four_bound (R 1) (R 2) (R 3)]

theorem three_kept (h0 : R 0 = 1) (hz : R 3 = 0) : numFull R 3 ≤ 1661/5950 * (1 + 3 * (3/25)) := by
  norm_num [numFull,sum_range_succ,h0,hz]
  linarith only [sq_nonneg (R 1 - 23/35),sq_nonneg (R 2 - 68/175),
    sq_nonneg ((R 1 - 23/35) - (R 2 - 68/175))]

/-- The first kept name has weight zero. -/
theorem first_zero (h0 : R 0 = 1) (h1 : R 1 = 1) (n : ℕ) (hz : R (n+4) = 0) :
    numFull R (n+4) ≤ 1/4 * (1 + ((n+4 : ℕ) : ℝ) * (3/25)) := by
  have tail (n : ℕ) : numFull R (n+2) + (R (n+2))^2/(2*((n:ℝ)+3)) ≤ 3552/10000 + (n:ℝ)*(6/625) := by
    induction n with
    | zero =>
      norm_num [numFull,sum_range_succ,h0,h1]
      linarith only [sq_nonneg (R 2 - 84/100)]
    | succ n ih =>
      have h := tail_step (a:=(n:ℝ)+3) (by simp) (R (n+2)) (R (n+3))
      rw [Nat.succ_add,num_next]
      push_cast
      rw [show (n:ℝ)+2+1 = n+3 by ring,show (n:ℝ)+1+3 = n+3+1 by ring]
      linarith only [ih,h]
  have h := tail (n+1)
  rw [num_next,hz,mul_zero,zero_div,add_zero]
  have : 0 ≤ R (n+1+2)^2 / (2*(((n+1 : ℕ) : ℝ)+3)) := by positivity
  rw [show n + 1 + 2 = n + 3 from rfl] at h this
  push_cast at h this ⊢
  have := Nat.cast_nonneg (α := ℝ) n
  linarith

/-- The second of four kept names has weight zero. -/
theorem second_zero (h0 : R 0 = 1) (h2 : R 2 = R 1) (hz : R 4 = 0) :
    numFull R 4 ≤ 10833/40700 * (1 + 4 * (3/25)) := by
  norm_num [numFull,sum_range_succ,h0,h2,hz]
  linarith only [sq_nonneg (R 1 - 36/55),sq_nonneg (R 3 - 213/550),
    sq_nonneg ((R 1 - 36/55) - (R 3 - 213/550))]

/-- With three or four names, a zero weight keeps the payoff below 3/11. -/
theorem all_positive {d : ℕ} (h0 : R 0 = 1) (hz : R d = 0)
    (h : 3/11 * (1 + (d:ℝ)*(3/25)) < numFull R d) :
    (d = 3 ∨ d = 4) ∧ ∀ i < d, R i - R (i+1) ≠ 0 := by
  match d with
  | 0 => exact absurd (h0.symm.trans hz) one_ne_zero
  | 1 => norm_num [numFull,sum_range_succ,hz] at h
  | 2 =>
    norm_num [numFull,sum_range_succ,hz,h0] at h
    linarith only [h,sq_nonneg (R 1-14/25)]
  | 3 =>
    refine ⟨Or.inl rfl,fun i hi e => ?_⟩
    norm_num [numFull,sum_range_succ,hz,h0] at h
    interval_cases i
    · rw [show R 1 = 1 by linarith] at h
      linarith only [h,sq_nonneg (R 2 - 56/100)]
    · rw [show R 2 = R 1 by linarith] at h
      linarith only [h,sq_nonneg (R 1 - 59/100)]
    · rw [show R 2 = 0 by linarith] at h
      linarith only [h,sq_nonneg (R 1 - 56/100)]
  | 4 =>
    refine ⟨Or.inr rfl,fun i hi e => ?_⟩
    norm_num [numFull,sum_range_succ,hz,h0] at h
    interval_cases i
    · rw [show R 1 = 1 by linarith] at h
      linarith only [h,sq_nonneg (R 2 - 87/125),sq_nonneg (R 3 - 51/125),
        sq_nonneg ((R 2 - 87/125) - (R 3 - 51/125))]
    · rw [show R 2 = R 1 by linarith] at h
      linarith only [h,sq_nonneg (R 1 - 36/55),sq_nonneg (R 3 - 213/550),
        sq_nonneg ((R 1 - 36/55) - (R 3 - 213/550))]
    · rw [show R 3 = R 2 by linarith] at h
      linarith only [h,sq_nonneg (R 1 - 117/175),sq_nonneg (R 2 - 76/175),
        sq_nonneg ((R 1 - 117/175) - (R 2 - 76/175))]
    · rw [show R 3 = 0 by linarith] at h
      linarith only [h,sq_nonneg (R 1 - 23/35),sq_nonneg (R 2 - 68/175),
        sq_nonneg ((R 1 - 23/35) - (R 2 - 68/175))]
  | n+5 =>
    have := many_kept h0 (Nat.le_add_left 5 n) hz
    have := Nat.cast_nonneg (α := ℝ) n
    push_cast at *
    linarith

/-! ### One ballot -/

variable {A : Type} [Fintype A] [DecidableEq A] {r : A → ℕ} {q : A → ℝ} {t h : ℝ} {S : Finset A}

/-- What the endpoint argument provides for a set S of kept names. -/
structure Keeps (r : A → ℕ) (q : A → ℝ) (t h : ℝ) (S : Finset A) : Prop where
  sub : active q t ⊆ S
  low : h * (1 + (S.card:ℝ)*(3/25)) ≤ ∑ i ∈ S, (cut q t i + 3/25) * rowMean (entry r) (cut q t) i

theorem Keeps.bound (inj : Function.Injective r) (hp : lottery (cut q t)) (k : Keeps r q t h S) :
    h * (1 + (S.card:ℝ)*(3/25)) ≤ numFull (leftMass r S (cut q t)) S.card :=
  k.low.trans ((sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left (row_compress inj.injOn hp k.sub hi)
      (add_nonneg (hp.1 i) (by norm_num : (0:ℝ) ≤ 3/25))).trans_eq (collapse S inj.injOn (cut q t)))

/-- An inactive name is kept exactly when its row pays at least h. -/
theorem keep_or_drop (hq : lottery q) (ht : 0 < t) (hp : lottery (cut q t))
    (hh : h ≤ form (entry r) q (cut q t)) {x : A} (hx : cut q t x = 0) :
    ∃ S, Keeps r q t h S ∧ (h ≤ rowMean (entry r) (cut q t) x → x ∈ S) ∧
      (rowMean (entry r) (cut q t) x < h → x ∉ S) := by
  obtain ⟨S,sub,low⟩ := choose_kept hq ht hp hh
  have out : x ∉ active q t := fun m => (mem_filter.mp m).2.ne' hx
  by_cases c : h ≤ rowMean (entry r) (cut q t) x
  · by_cases m : x ∈ S
    · exact ⟨S,⟨sub,low⟩,fun _ => m,fun n => absurd c (not_le.mpr n)⟩
    · refine ⟨insert x S,⟨sub.trans (subset_insert _ _),?_⟩,fun _ => mem_insert_self _ _,
        fun n => absurd c (not_le.mpr n)⟩
      rw [sum_insert m,card_insert_of_notMem m,hx]
      push_cast; linarith
  · push Not at c
    by_cases m : x ∈ S
    · refine ⟨S.erase x,⟨fun y hy => mem_erase.mpr ⟨fun e => out (e ▸ hy),sub hy⟩,?_⟩,
        fun n => absurd c (not_lt.mpr n),fun _ => notMem_erase _ _⟩
      rw [← add_sum_erase _ _ m,hx] at low
      rw [← card_erase_add_one m] at low
      push_cast at low; linarith
    · exact ⟨S,⟨sub,low⟩,fun n => absurd c (not_lt.mpr n),fun _ => m⟩

/-- Upper bounds that depend only on the number of active names. -/
theorem any_ballot (inj : Function.Injective r) (hq : lottery q) (ht : 0 < t) (hp : lottery (cut q t))
    (three : 3 ≤ (active q t).card) : form (entry r) q (cut q t) ≤ 1661/5950 := by
  obtain ⟨S,sub,low⟩ := choose_kept hq ht hp le_rfl
  have b := Keeps.bound inj hp ⟨sub,low⟩
  have h0 := left_start hp sub r
  have hz := left_end r S (cut q t)
  have size := three.trans (card_le_card sub)
  have up : numFull (leftMass r S (cut q t)) S.card ≤ 1661/5950 * (1 + (S.card:ℝ)*(3/25)) := by
    obtain e|e|e : S.card = 3 ∨ S.card = 4 ∨ 5 ≤ S.card := by omega
    · rw [e] at hz ⊢; exact_mod_cast three_kept h0 hz
    · rw [e] at hz ⊢; have := four_kept h0 hz; push_cast; linarith
    · have := many_kept h0 e hz
      have := Nat.cast_nonneg (α := ℝ) S.card; linarith
  exact le_of_mul_le_mul_right (b.trans up) (by positivity)

theorem four_active (inj : Function.Injective r) (hq : lottery q) (ht : 0 < t) (hp : lottery (cut q t))
    (four : 4 ≤ (active q t).card) : form (entry r) q (cut q t) ≤ 17267/62900 := by
  obtain ⟨S,sub,low⟩ := choose_kept hq ht hp le_rfl
  have b := Keeps.bound inj hp ⟨sub,low⟩
  have h0 := left_start hp sub r
  have hz := left_end r S (cut q t)
  have size := four.trans (card_le_card sub)
  have up : numFull (leftMass r S (cut q t)) S.card ≤ 17267/62900 * (1 + (S.card:ℝ)*(3/25)) := by
    obtain e|e : S.card = 4 ∨ 5 ≤ S.card := by omega
    · rw [e] at hz ⊢; exact_mod_cast four_kept h0 hz
    · have := many_kept h0 e hz
      have := Nat.cast_nonneg (α := ℝ) S.card; linarith
  exact le_of_mul_le_mul_right (b.trans up) (by positivity)

/-- A payoff above 3/11 needs three or four active names. -/
theorem active_count (inj : Function.Injective r) (hq : lottery q) (ht : 0 < t) (hp : lottery (cut q t))
    (big : 3/11 < form (entry r) q (cut q t)) : (active q t).card = 3 ∨ (active q t).card = 4 := by
  obtain ⟨S,sub,low⟩ := choose_kept hq ht hp le_rfl
  have b := Keeps.bound inj hp ⟨sub,low⟩
  have pos : (0:ℝ) < 1 + (S.card:ℝ)*(3/25) := by positivity
  obtain ⟨size,all⟩ := all_positive (left_start hp sub r) (left_end r S (cut q t))
    ((mul_lt_mul_of_pos_right big pos).trans_le b)
  have : active q t = S := by
    refine Subset.antisymm sub fun i hi => mem_filter.mpr ⟨mem_univ _,?_⟩
    have := all _ (height_lt r S hi)
    rw [left_step inj.injOn _ hi] at this
    exact (hp.1 i).lt_of_ne' this
  rwa [this]

theorem entry_pos' (r : A → ℕ) (x y : A) : entry r x y ≤ 1 / ((top r x).card : ℝ) := by
  unfold entry; split
  · positivity
  · rfl

/-- Row of a name in first place. -/
theorem row_first {x : A} (hp : lottery (cut q t)) (hx : cut q t x = 0) (h1 : pos r x = 1) :
    rowMean (entry r) (cut q t) x = 1 := by
  rw [← hp.2,rowMean]
  refine sum_congr rfl fun y _ => ?_
  by_cases e : y = x
  · rw [e,hx,zero_mul]
  · have n : y ∉ top r x := fun m => e (by
      obtain ⟨z,hz⟩ := card_eq_one.mp h1
      have a := (mem_top r x x).mpr (Or.inl rfl)
      rw [hz,mem_singleton] at m a
      exact m.trans a.symm)
    have h1 : (top r x).card = 1 := h1
    rw [entry,if_neg n,h1]; norm_num

theorem height_first {x : A} (h1 : pos r x = 1) : height r S x = 0 := by
  refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun y _ l => ?_)
  have := pos_lt.mpr l; have := pos_one r y; omega

/-- An inactive name in first place. -/
theorem first_out (inj : Function.Injective r) (hq : lottery q) (ht : 0 < t) (hp : lottery (cut q t))
    (three : 3 ≤ (active q t).card) {x : A} (hx : cut q t x = 0) (h1 : pos r x = 1) :
    form (entry r) q (cut q t) ≤ 1/4 := by
  by_contra! big
  have small := any_ballot inj hq ht hp three
  obtain ⟨S,k,keep,_⟩ := keep_or_drop hq ht hp le_rfl hx
  have mem := keep (by rw [row_first hp hx h1]; linarith)
  have b := k.bound inj hp
  have h0 := left_start hp k.sub r
  have hz := left_end r S (cut q t)
  have size : 4 ≤ S.card := by
    have out : x ∉ active q t := fun m => (mem_filter.mp m).2.ne' hx
    have := card_le_card (insert_subset mem k.sub)
    rw [card_insert_of_notMem out] at this; omega
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le' size
  have step := left_step inj.injOn (cut q t) mem
  rw [height_first h1,h0,hx] at step
  rw [hn] at b hz
  have := b.trans (first_zero h0 (by linarith) n hz)
  exact absurd (le_of_mul_le_mul_right this (by positivity)) (not_le.mpr big)

/-- An inactive name in second place. -/
theorem second_out (inj : Function.Injective r) (hq : lottery q) (ht : 0 < t) (hp : lottery (cut q t))
    (three : 3 ≤ (active q t).card) {x y : A} (hx : cut q t x = 0) (h2 : pos r x = 2)
    (h1 : pos r y = 1) : form (entry r) q (cut q t) ≤ 10833/40700 := by
  by_cases hy : cut q t y = 0
  · exact (first_out inj hq ht hp three hy h1).trans (by norm_num)
  have act : y ∈ active q t := mem_filter.mpr ⟨mem_univ _,(hp.1 y).lt_of_ne' hy⟩
  obtain ⟨S,k,_,_⟩ := keep_or_drop hq ht hp le_rfl hx
  have b := k.bound inj hp
  have h0 := left_start hp k.sub r
  have hz := left_end r S (cut q t)
  have size := three.trans (card_le_card k.sub)
  have fin (up : numFull (leftMass r S (cut q t)) S.card ≤ 10833/40700 * (1 + (S.card:ℝ)*(3/25))) :
      form (entry r) q (cut q t) ≤ 10833/40700 := le_of_mul_le_mul_right (b.trans up) (by positivity)
  rcases le_or_gt 5 S.card with five|few
  · refine fin ((many_kept h0 five hz).trans ?_)
    have := Nat.cast_nonneg (α := ℝ) S.card; linarith
  have lt : r y < r x := pos_lt.mp (by omega)
  have ne : y ≠ x := fun e => by rw [e] at lt; exact lt_irrefl _ lt
  -- only y is above x
  have above (z : A) (l : r z < r x) : z = y := by
    have := pos_lt.mpr l
    have := pos_one r z
    exact inj (pos_eq.mp (by omega))
  by_cases mem : x ∈ S
  · have out : x ∉ active q t := fun m => (mem_filter.mp m).2.ne' hx
    have four : S.card = 4 := by
      have := card_le_card (insert_subset mem k.sub)
      rw [card_insert_of_notMem out] at this; omega
    have hh : height r S x = 1 := by
      refine card_eq_one.mpr ⟨y,?_⟩
      ext z; rw [mem_filter,mem_singleton]
      exact ⟨fun m => above z m.2,fun e => e ▸ ⟨k.sub act,lt⟩⟩
    have step := left_step inj.injOn (cut q t) mem
    rw [hh,hx] at step
    rw [four] at hz fin
    refine fin ?_
    exact_mod_cast second_zero h0 (by linarith) hz
  · -- x is not kept, so every later name has one more name above it
    set R := leftMass r S (cut q t) with hR
    let w (j : ℕ) : ℝ := if j = 0 then 1 else j + 2
    have wp (j) : 0 < w j := by unfold w; split <;> positivity
    have each (i) (hi : i ∈ S) : rowMean (entry r) (cut q t) i ≤ R (height r S i + 1) / w (height r S i) := by
      by_cases e : i = y
      · have := row_compress inj.injOn hp k.sub hi
        have z : height r S i = 0 := height_first (e ▸ h1)
        rw [z] at this ⊢
        simpa [w] using this
      · have xi : r x < r i := by
          rcases lt_trichotomy (r x) (r i) with l|l|l
          · exact l
          · exact absurd (inj l ▸ hi) mem
          · exact absurd (above i l) e
        have yi := lt.trans xi
        have hpos : 0 < height r S i := Finset.card_pos.mpr ⟨y,mem_filter.mpr ⟨k.sub act,yi⟩⟩
        have big : height r S i + 2 ≤ (top r i).card := by
          have sub : insert i (insert x (S.filter fun j => r j < r i)) ⊆ top r i := by
            intro z hz
            rw [mem_top]
            rcases mem_insert.mp hz with e|hz
            · exact Or.inl e
            rcases mem_insert.mp hz with e|hz
            · exact Or.inr (e ▸ xi)
            · exact Or.inr (mem_filter.mp hz).2
          have := card_le_card sub
          rw [card_insert_of_notMem,card_insert_of_notMem (fun m => mem (mem_filter.mp m).1)] at this
          · exact this
          · rw [mem_insert,not_or]
            exact ⟨fun e => by rw [e] at xi; exact lt_irrefl _ xi,
              fun m => lt_irrefl _ (mem_filter.mp m).2⟩
        have den : w (height r S i) = height r S i + 2 := if_neg hpos.ne'
        rw [den,rowMean,← sum_subset (subset_univ S) (f := fun j => cut q t j * entry r i j)
          (fun j _ hj => by rw [kept_support hp k.sub hj,zero_mul]),hR,leftMass,sum_div]
        refine sum_le_sum fun j hj => ?_
        have e : height r S i + 1 ≤ height r S j ↔ r i < r j := height_strict inj.injOn hi hj
        rw [ite_div,zero_div]
        by_cases l : r i < r j
        · rw [if_pos (e.mpr l),div_eq_mul_one_div]
          refine mul_le_mul_of_nonneg_left ((entry_pos' r i j).trans ?_) (hp.1 j)
          exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast big)
        · have : j ∈ top r i := by
            rw [mem_top]
            rcases (not_lt.mp l).eq_or_lt with a|a
            · exact Or.inl (inj a)
            · exact Or.inr a
          rw [if_neg (mt e.mp l),entry,if_pos this,mul_zero]
    have total : form (entry r) q (cut q t) * (1 + (S.card:ℝ)*(3/25)) ≤
        ∑ j ∈ range S.card, (R j - R (j+1) + 3/25) * R (j+1) / w j := by
      refine k.low.trans ((sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (each i hi)
        (add_nonneg (hp.1 i) (by norm_num : (0:ℝ) ≤ 3/25))).trans_eq ?_)
      rw [← height_image S inj.injOn,sum_image (height_inj S inj.injOn)]
      exact sum_congr rfl fun i hi => by rw [hR,left_step inj.injOn _ hi,mul_div_assoc]
    refine le_of_mul_le_mul_right (total.trans ?_) (show (0:ℝ) < 1 + (S.card:ℝ)*(3/25) by positivity)
    obtain e|e : S.card = 3 ∨ S.card = 4 := by omega
    · rw [e] at hz ⊢
      norm_num [sum_range_succ,h0,hz,w]
      linarith only [sq_nonneg (R 1 - 171/275),sq_nonneg (R 2 - 102/275),
        sq_nonneg ((R 1 - 171/275) - (R 2 - 102/275))]
    · rw [e] at hz ⊢
      norm_num [sum_range_succ,h0,hz,w]
      linarith only [sq_nonneg (R 1 - 9/14),sq_nonneg (R 2 - 87/175),
        sq_nonneg (R 3 - 54/175),sq_nonneg ((R 1 - 9/14) - (R 2 - 87/175)),
        sq_nonneg ((R 2 - 87/175) - (R 3 - 54/175))]

#print axioms active_count
#print axioms first_out
#print axioms second_out
end FourRanks.Early
