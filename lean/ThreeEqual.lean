import ThreeNear

/-! The profiles with three reported places that lose exactly 2/7. They have
four names A, B, C, D, every ballot is A D x, B D x or C D x with x outside the
four, and the three kinds are equally frequent. -/
open Finset
noncomputable section
namespace FourRanks.Three
open Core.Insert (Prefix)
variable {A V : Type} [Fintype A] [DecidableEq A] [Fintype V] {rank : V → A → ℕ} {v : V → ℝ}
  {g : Fin 4 → A} {r : A → ℕ}

theorem exact_word : ∀ k < 3, ∀ j < 3, j ≠ k → cost 4 bar (single j) k 3 4 = 36 := by decide +kernel

/-- Against the extremal lottery the other favorites lose 3/7. -/
theorem other_favorite (hg : Function.Injective g) {k j : Fin 3} (hk : Kind g k r) (h : j ≠ k) :
    form (entry r) (goal g) (reply g (single j)) = 3/7 := by
  obtain ⟨x,hx,he⟩ := hk
  have p := word_payoff (w := single j) hg (fun u hu => if_neg (by omega))
    (by fin_cases j <;> decide) he
  have sy (i : Fin 4) : sym 4 (names g) (g i) = i := by
    rw [← names_eq (g := g) i]; exact sym_f (names_inj hg) i.isLt
  have sx : sym 4 (names g) x = 4 := sym_other (mt (names_range x).mp hx)
  have s0 : sym 4 (names g) (![g k.castSucc,g 3,x] 0) = k := sy k.castSucc
  have s1 : sym 4 (names g) (![g k.castSucc,g 3,x] 1) = 3 := sy 3
  have s2 : sym 4 (names g) (![g k.castSucc,g 3,x] 2) = 4 := sx
  rw [s0,s1,s2,exact_word k k.isLt j j.isLt fun e => h (Fin.ext e),
    show ∑ u ∈ range 4, single j u = 1 by fin_cases j <;> decide] at p
  push_cast at p
  linarith

omit [Fintype A] in
/-- That response is the name itself. -/
theorem reply_single (hg : Function.Injective g) (j : Fin 3) :
    reply g (single j) = fun x => if x = g j.castSucc then 1 else 0 := by
  have s : ∑ u ∈ range 4, ((single j u : ℕ) : ℝ) = 1 := by
    rw [← Nat.cast_sum,show ∑ u ∈ range 4, single j u = 1 by fin_cases j <;> decide,Nat.cast_one]
  funext x
  rw [reply,answer,s,div_one]
  simp only [single]
  by_cases h : x ∈ Set.range g
  · obtain ⟨i,rfl⟩ := h
    rw [← names_eq (g := g) i,sym_f (names_inj hg) i.isLt,names_eq]
    simp [hg.eq_iff,Fin.ext_iff]
  · rw [sym_other (mt (names_range x).mp h),if_neg (by omega),if_neg fun e : x = _ => h (e ▸ Set.mem_range_self _),
      Nat.cast_zero]

/-- Every name except the first one on the ballot loses at least 2/7. -/
theorem not_first {k : Fin 3} (hk : Kind g k r) {j : A} (h : j ≠ g k.castSucc) :
    2/7 ≤ col (entry r) (goal g) j := by
  obtain ⟨x,_,he⟩ := hk
  have e : entry r (g k.castSucc) j = 1 := by
    have := he.entry_shown 0 j
    rw [show ![g k.castSucc,g 3,x] 0 = g k.castSucc from rfl] at this
    rw [this,if_neg]
    · norm_num
    · simpa [shown,show (univ.filter fun i : Fin 3 => i ≤ 0) = {0} by decide] using h.symm
  have pos (a) : 0 ≤ goal g a * entry r a j :=
    mul_nonneg ((goal_lottery g).1 a) (by unfold entry; split <;> positivity)
  refine le_trans ?_ (single_le_sum (fun a _ => pos a) (mem_univ (g k.castSucc)))
  rw [e,mul_one]
  have : (2 : ℝ)/7 = if g k.castSucc = g k.castSucc then (bar k.castSucc : ℝ) / 7 else 0 := by
    rw [if_pos rfl]; fin_cases k <;> norm_num [bar]
  rw [this]
  exact single_le_sum (f := fun i => if g i = g k.castSucc then (bar i : ℝ) / 7 else 0)
    (fun i _ => by split <;> positivity) (mem_univ k.castSucc)

/-- The extremal profiles lose at least 2/7. -/
theorem attained [Nonempty A] (hv : lottery v) (hg : Function.Injective g)
    (h : ∀ k, ∑ i, v i * hit g k (rank i) = 1/3) : 2/7 ≤ loss rank v := by
  classical
  rw [loss_value hv]
  refine le_value (goal_lottery g) fun j => ?_
  have total : ∑ i, v i * ∑ k, hit g k (rank i) = 1 := by
    simp only [mul_sum]
    rw [sum_comm,Fin.sum_univ_three,h,h,h]; norm_num
  have one (i k) (hk : Kind g k (rank i)) (l) : hit g l (rank i) = if l = k then 1 else 0 := by
    rw [hit_eq]; exact if_congr ⟨fun h => h.unique hg hk,fun h => h ▸ hk⟩ rfl rfl
  have none (i) (n : ¬ ∃ k, Kind g k (rank i)) (l) : hit g l (rank i) = 0 := by
    rw [hit_eq]; exact if_neg fun h => n ⟨l,h⟩
  have nn (i) : 0 ≤ col (entry (rank i)) (goal g) j := sum_nonneg fun a _ =>
    mul_nonneg ((goal_lottery g).1 a) (by unfold entry; split <;> positivity)
  rw [col_average]
  by_cases hj : ∃ l : Fin 3, j = g l.castSucc
  · obtain ⟨l,rfl⟩ := hj
    have term (i) : v i * (3/7 * (∑ k, hit g k (rank i) - hit g l (rank i))) ≤
        v i * col (entry (rank i)) (goal g) (g l.castSucc) := by
      refine mul_le_mul_of_nonneg_left ?_ (hv.1 i)
      by_cases hk : ∃ k, Kind g k (rank i)
      · obtain ⟨k,hk⟩ := hk
        simp only [one i k hk,sum_ite_eq',mem_univ,if_true]
        by_cases e : l = k
        · rw [if_pos e]; linarith [nn i]
        · have := other_favorite hg hk e
          rw [reply_single hg,by_cols] at this
          simp only [ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,if_true] at this
          rw [this,if_neg e]; norm_num
      · simp only [none i hk,sum_const_zero]; linarith [nn i]
    refine le_trans (le_of_eq ?_) (sum_le_sum fun i _ => term i)
    have : ∀ i, v i * (3/7 * (∑ k, hit g k (rank i) - hit g l (rank i))) =
        3/7 * (v i * ∑ k, hit g k (rank i)) - 3/7 * (v i * hit g l (rank i)) := fun i => by ring
    simp only [this,sum_sub_distrib,← mul_sum]
    rw [total,h]; norm_num
  · push Not at hj
    have term (i) : v i * (2/7 * ∑ k, hit g k (rank i)) ≤ v i * col (entry (rank i)) (goal g) j := by
      refine mul_le_mul_of_nonneg_left ?_ (hv.1 i)
      by_cases hk : ∃ k, Kind g k (rank i)
      · obtain ⟨k,hk⟩ := hk
        simp only [one i k hk,sum_ite_eq',mem_univ,if_true,mul_one]
        exact not_first hk (hj k)
      · simp only [none i hk,sum_const_zero,mul_zero]; exact nn i
    refine le_trans (le_of_eq ?_) (sum_le_sum fun i _ => term i)
    have : ∀ i, v i * (2/7 * ∑ k, hit g k (rank i)) = 2/7 * (v i * ∑ k, hit g k (rank i)) :=
      fun i => by ring
    simp only [this,← mul_sum]
    rw [total,mul_one]

theorem at_most [Nonempty A] (hv : lottery v) (hr : ∀ i, Prefix 3 (rank i)) : loss rank v ≤ 2/7 :=
  loss_le_of_response hv fun _ hq => by
    obtain ⟨p,hp,hb⟩ := three_places hq
    exact ⟨p,hp,fun i => hb _ (hr i)⟩

/-- The exact list of profiles that lose 2/7. Every voter has positive weight. -/
theorem maximizers [Nonempty A] (hv : lottery v) (pos : ∀ i, 0 < v i) (hr : ∀ i, Prefix 3 (rank i)) :
    loss rank v = 2/7 ↔ ∃ g : Fin 4 → A, Function.Injective g ∧ (∀ i, ∃ k, Kind g k (rank i)) ∧
      ∀ k, ∑ i, v i * hit g k (rank i) = 1/3 := by
  constructor
  · intro h
    obtain ⟨C,_,near⟩ := near_maximum
    obtain ⟨g,hg,f⟩ := near hv hr le_rfl (by norm_num) (by linarith)
    have f (k) : ∑ i, v i * hit g k (rank i) = 1/3 := by
      have := f k
      rw [Real.sqrt_zero,mul_zero] at this
      exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm this (abs_nonneg _)))
    refine ⟨g,hg,fun i => ?_,f⟩
    have big : 3 ≤ Fintype.card A := by
      have := Fintype.card_le_of_injective g hg
      rw [Fintype.card_fin] at this; omega
    have zero : ∑ i, v i * (1 - ∑ k, hit g k (rank i)) = 0 := by
      simp only [mul_sub,mul_one,sum_sub_distrib,mul_sum]
      rw [hv.2,sum_comm,Fin.sum_univ_three,f,f,f]; norm_num
    have each := (sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (hv.1 i)
      (sub_nonneg.mpr (table_ballot hg big (hr i)).1)).mp zero i (mem_univ i)
    by_contra! n
    classical
    have : ∑ k, hit g k (rank i) = 0 := sum_eq_zero fun k _ => by rw [hit_eq,if_neg (n k)]
    rw [this,sub_zero,mul_one] at each
    exact (pos i).ne' each
  · rintro ⟨g,hg,_,f⟩
    exact le_antisymm (at_most hv hr) (attained hv hg f)

#print axioms maximizers
end FourRanks.Three
