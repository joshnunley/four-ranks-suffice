import PlaceMixture
import PlaceBallot
import Average

/-! From a certified polytope to the payoff of a ballot. The loss is below 2/7
by a constant times the squared distance to the extremal rival lottery, which
has weights 2/7, 2/7, 2/7 and 1/7 on four names. The constant depends on the
polytope and not on the number of candidates. -/
open Finset
noncomputable section
namespace FourRanks.Three
variable {A : Type} [Fintype A] [DecidableEq A]

/-- Seven times the extremal rival weights. -/
def bar (u : ℕ) : ℕ := [2,2,2,1].getD u 0

theorem bar_zero {u : ℕ} (h : 4 ≤ u) : bar u = 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' h
  rfl

/-- The extremal rival lottery on the names e 0, e 1, e 2, e 3. -/
def goal (e : Fin 4 → A) (x : A) : ℝ := ∑ i, if e i = x then (bar i : ℝ) / 7 else 0

theorem goal_lottery (e : Fin 4 → A) : lottery (goal e) := by
  refine ⟨fun x => sum_nonneg fun i _ => by split <;> positivity,?_⟩
  simp only [goal]
  rw [sum_comm]
  simp only [sum_ite_eq,mem_univ,if_true]
  norm_num [Fin.sum_univ_succ,bar]

omit [DecidableEq A] in
/-- Comparing after a rescaling costs a factor of two. -/
theorem dist_scale {q q' : A → ℝ} (hq : lottery q) (hq' : lottery q') {σ S : ℝ} (hσ : 0 < σ) :
    σ * dist q q' ≤ 2 * ∑ x, |σ * q x - S * q' x| := by
  have a : |S - σ| ≤ ∑ x, |σ * q x - S * q' x| := by
    have : σ - S = ∑ x, (σ * q x - S * q' x) := by
      rw [sum_sub_distrib,← mul_sum,← mul_sum,hq.2,hq'.2]; ring
    rw [abs_sub_comm,this]
    exact abs_sum_le_sum_abs _ _
  have b : σ * dist q q' ≤ ∑ x, (|σ * q x - S * q' x| + |S - σ| * q' x) := by
    rw [dist,mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [← abs_of_pos hσ,← abs_mul,abs_of_pos hσ]
    have : σ * (q x - q' x) = (σ * q x - S * q' x) + (S - σ) * q' x := by ring
    rw [this]
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_mul (S - σ),abs_of_nonneg (hq'.1 x)]
  rw [sum_add_distrib,← mul_sum,hq'.2] at b
  linarith

/-- The vertices that are allowed equality are multiples of the extremal weights. -/
def Anchored (H : Hull) (extremal : Bool) : Prop :=
  4 ≤ H.names ∧ ∃ S : ℕ, ∀ i < H.size, off extremal i = 0 → ∀ u ≤ H.names, 7 * H.rival i u = S * bar u

variable {H : Hull} {extremal : Bool}

/-- The point is close to the extremal weights when its other vertices are light. -/
theorem near (S : ℕ) (anchor : ∀ i < H.size, off extremal i = 0 → ∀ u ≤ H.names,
      7 * H.rival i u = S * bar u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : Fin H.size → ℝ, (∀ i, 0 ≤ t i) → ∑ i, t i = 1 → ∀ u ≤ H.names,
      |rivals H t u - S * ((bar u : ℝ) / 7)| ≤ C * ∑ i, t i * (off extremal i : ℝ) := by
  let g (i : Fin H.size) (u : ℕ) : ℝ := |(H.rival i u : ℝ) - S * ((bar u : ℝ) / 7)|
  let C := ∑ i, ∑ u ∈ range (H.names + 1), g i u
  have gC (i) (u) (hu : u ≤ H.names) : g i u ≤ C :=
    (single_le_sum (f := g i) (fun _ _ => abs_nonneg _) (mem_range.mpr (Nat.lt_succ_of_le hu))).trans
      (single_le_sum (f := fun i => ∑ u ∈ range (H.names + 1), g i u)
        (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ i))
  refine ⟨C,sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _,fun t ht hs u hu => ?_⟩
  have e : rivals H t u - S * ((bar u : ℝ) / 7) =
      ∑ i, t i * ((H.rival i u : ℝ) - S * ((bar u : ℝ) / 7)) := by
    simp only [rivals,mul_sub,sum_sub_distrib,← sum_mul,hs,one_mul]
  rw [e,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul,abs_of_nonneg (ht i)]
  by_cases h : off extremal i = 0
  · have : (7 : ℝ) * H.rival i u = S * bar u := by exact_mod_cast anchor i i.isLt h u hu
    rw [show (H.rival i u : ℝ) - S * ((bar u : ℝ) / 7) = 0 by linarith,h]
    simp
  · have : off extremal i = 1 := by unfold off at *; split_ifs at * <;> simp_all
    rw [this,Nat.cast_one,mul_one,mul_comm C]
    exact mul_le_mul_of_nonneg_left (gC i u hu) (ht i)

/-- The arithmetic of the next proof. Here F is the payoff, W the total winner
weight, α the weight off the extremal vertex, z the weight of names that are
neither retained nor reported and δ the distance to the extremal lottery. -/
theorem squeeze {σ W W' M α z δ F : ℝ} (hσ : 0 < σ) (σ1 : 1 ≤ σ) (pos : 0 < W) (WW : W ≤ W')
    (z0 : 0 ≤ z) (zσ : z ≤ σ) (δ0 : 0 ≤ δ)
    (scale : σ * δ ≤ 2 * (M * α + z))
    (key : 84 * (σ * W) * F + α ^ 2 / 3 + 3 * z * W ≤ 24 * (σ * W)) :
    F ≤ 2/7 - 1 / (8 * (252 * W' * M ^ 2 + 28)) * δ ^ 2 := by
  have W0 : 0 ≤ W' := pos.le.trans WW
  have D0 : 0 < 252 * W' * M ^ 2 + 28 := by positivity
  have small : σ * δ ^ 2 ≤ 8 * (M ^ 2 * α ^ 2 + z) := by
    have h₂ : (σ * δ) ^ 2 ≤ (2 * (M * α + z)) ^ 2 := pow_le_pow_left₀ (by positivity) scale 2
    have h₃ : z * z ≤ σ * z := mul_le_mul_of_nonneg_right zσ z0
    have h₄ : M ^ 2 * α ^ 2 ≤ σ * (M ^ 2 * α ^ 2) := le_mul_of_one_le_left (by positivity) σ1
    have h₅ : σ * (σ * δ ^ 2) ≤ σ * (8 * (M ^ 2 * α ^ 2 + z)) := by
      linarith [sq_nonneg (M * α - z)]
    exact le_of_mul_le_mul_left h₅ hσ
  have pay : 1 / (8 * (252 * W' * M ^ 2 + 28)) * (σ * δ ^ 2) * (252 * W) ≤ α ^ 2 + 9 * z * W := by
    have h : 1 / (8 * (252 * W' * M ^ 2 + 28)) * (σ * δ ^ 2) ≤
        (M ^ 2 * α ^ 2 + z) / (252 * W' * M ^ 2 + 28) := by
      rw [div_mul_eq_mul_div,one_mul,div_le_div_iff₀ (by positivity) D0]
      linarith [mul_le_mul_of_nonneg_right small D0.le]
    refine (mul_le_mul_of_nonneg_right h (by positivity)).trans ?_
    rw [div_mul_eq_mul_div,div_le_iff₀ D0]
    have h₁ := mul_le_mul_of_nonneg_right WW (show 0 ≤ M ^ 2 * α ^ 2 by positivity)
    have h₂ : 0 ≤ z * W * (W' * M ^ 2) := by positivity
    linarith [sq_nonneg α]
  have fin : (σ * W) * F ≤ (σ * W) * (2/7 - 1 / (8 * (252 * W' * M ^ 2 + 28)) * δ ^ 2) := by
    linarith
  exact le_of_mul_le_mul_left fin (by positivity)

theorem gap (cert : Certified H extremal) (anchor : Anchored H extremal) :
    ∃ c : ℝ, 0 < c ∧ ∀ {A : Type} [Fintype A] [DecidableEq A] {q : A → ℝ} {f : ℕ → A} {σ : ℝ}
      {t : Fin H.size → ℝ}, lottery q → 0 < σ → (∀ i, 0 ≤ t i) → ∑ i, t i = 1 →
      Retained H.names f q (rivals H t) σ →
      ∃ p, lottery p ∧ ∀ (r : A → ℕ) (e : Fin 3 → A), Reports r e →
        form (entry r) q p ≤ 2/7 - c * dist q (goal fun i : Fin 4 => f i) ^ 2 := by
  obtain ⟨hn,S,hS⟩ := anchor
  obtain ⟨C,C0,hC⟩ := near S hS
  set n := H.names with hnd
  let W' : ℝ := ∑ j : Fin H.size, ∑ k : Fin H.size, ∑ u ∈ range n, (H.win j k u : ℝ)
  let M := (n + 3) * C
  have W0 : 0 ≤ W' := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => Nat.cast_nonneg _
  refine ⟨1 / (8 * (252 * W' * M ^ 2 + 28)),by positivity,?_⟩
  intro A _ _ q f σ t hq hσ ht hs ret
  set w := winners H t with hw
  set W := ∑ u ∈ range n, w u with hWd
  have pos : 0 < W := winners_pos cert ht hs
  have inside : ∀ u, n ≤ u → w u = 0 := fun u hu => winners_inside cert hu
  refine ⟨answer n f w,answer_lottery ret.inj (winners_nonneg ht) inside pos,fun r e hr => ?_⟩
  have key := ballot hr hq hσ ret (winners_nonneg ht) inside pos fun a b c h => mixture cert ht hs h
  set α := ∑ i, t i * (off extremal i : ℝ) with hα
  set z := ∑ x ∈ ((range n).image f ∪ univ.image e)ᶜ, σ * q x with hz
  set K := (range n).image f with hK
  have t1 (i) : t i ≤ 1 := hs ▸ single_le_sum (fun j _ => ht j) (mem_univ i)
  have α0 : 0 ≤ α := sum_nonneg fun i _ => mul_nonneg (ht i) (Nat.cast_nonneg _)
  have z0 : 0 ≤ z := sum_nonneg fun x _ => mul_nonneg hσ.le (hq.1 x)
  have total : ∑ x, σ * q x = σ := by rw [← mul_sum,hq.2,mul_one]
  have zσ : z ≤ σ := by
    rw [← total]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => mul_nonneg hσ.le (hq.1 x)
  have WW : W ≤ W' := by
    have h : W = ∑ j, t j * ∑ k, t k * ∑ u ∈ range n, (H.win j k u : ℝ) := by
      simp only [hWd,hw,winners,mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    rw [h]
    refine sum_le_sum fun j _ => ?_
    have nn : 0 ≤ ∑ k, t k * ∑ u ∈ range n, (H.win j k u : ℝ) :=
      sum_nonneg fun k _ => mul_nonneg (ht k) (sum_nonneg fun _ _ => Nat.cast_nonneg _)
    refine (mul_le_of_le_one_left nn (t1 j)).trans (sum_le_sum fun k _ => ?_)
    exact mul_le_of_le_one_left (sum_nonneg fun _ _ => Nat.cast_nonneg _) (t1 k)
  have σ1 : 1 ≤ σ := by
    have a : ∑ u ∈ range n, rivals H t u ≤ σ := by
      rw [← total,← sum_add_sum_compl K,hK,sum_image fun u hu v hv => ret.inj u (mem_range.mp hu) v
        (mem_range.mp hv),sum_congr rfl fun u hu => ret.weight u (mem_range.mp hu)]
      exact le_add_of_nonneg_right (sum_nonneg fun x _ => mul_nonneg hσ.le (hq.1 x))
    refine le_trans ?_ a
    simp only [rivals]
    rw [sum_comm,← hs]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_sum]
    refine le_mul_of_one_le_right (ht i) ?_
    exact_mod_cast cert.rival_pos i i.isLt
  -- distance to the extremal weights, before rescaling
  have goalf (u) (hu : u < n) : goal (fun i : Fin 4 => f i) (f u) = (bar u : ℝ) / 7 := by
    have same (i : Fin 4) : f i = f u ↔ (i : ℕ) = u :=
      ⟨fun h => ret.inj _ (by omega) _ hu h,fun h => h ▸ rfl⟩
    simp only [goal,same]
    by_cases h4 : u < 4
    · rw [sum_eq_single (⟨u,h4⟩ : Fin 4)]
      · simp
      · intro i _ hi; exact if_neg fun h => hi (Fin.ext h)
      · simp
    · rw [sum_eq_zero fun i _ => if_neg (by omega)]
      simp [bar_zero (not_lt.mp h4)]
  have goalo {x} (hx : x ∉ K) : goal (fun i : Fin 4 => f i) x = 0 :=
    sum_eq_zero fun i _ => if_neg fun h : f i = x =>
      hx (h ▸ mem_image_of_mem f (mem_range.mpr (by omega)))
  have yn : rivals H t n ≤ C * α := by
    have := hC t ht hs n le_rfl
    rw [bar_zero hn,Nat.cast_zero,zero_div,mul_zero,sub_zero] at this
    exact (le_abs_self _).trans this
  have E : ∑ x, |σ * q x - S * goal (fun i : Fin 4 => f i) x| ≤ M * α + z := by
    rw [← sum_add_sum_compl K,hK,sum_image fun u hu v hv => ret.inj u (mem_range.mp hu) v
      (mem_range.mp hv),← hK]
    have a : ∑ u ∈ range n, |σ * q (f u) - S * goal (fun i : Fin 4 => f i) (f u)| ≤ n * (C * α) := by
      rw [← nsmul_eq_mul,← card_range n,← sum_const,card_range]
      refine sum_le_sum fun u hu => ?_
      have hu := mem_range.mp hu
      rw [goalf u hu,← ret.weight u hu]
      exact hC t ht hs u hu.le
    have b : ∑ x ∈ Kᶜ, |σ * q x - S * goal (fun i : Fin 4 => f i) x| ≤ 3 * (C * α) + z := by
      have e₁ : ∑ x ∈ Kᶜ, |σ * q x - S * goal (fun i : Fin 4 => f i) x| = ∑ x ∈ Kᶜ, σ * q x :=
        sum_congr rfl fun x hx => by
          rw [goalo (mem_compl.mp hx),mul_zero,sub_zero,abs_of_nonneg (mul_nonneg hσ.le (hq.1 x))]
      have e₂ : Kᶜ ⊆ univ.image e \ K ∪ (K ∪ univ.image e)ᶜ := fun x hx => by
        simp only [mem_union,mem_sdiff,mem_compl] at *; tauto
      rw [e₁]
      refine (sum_le_sum_of_subset_of_nonneg e₂ fun x _ _ => mul_nonneg hσ.le (hq.1 x)).trans ?_
      rw [sum_union (disjoint_left.mpr fun x h h' => (mem_compl.mp h') (mem_union_right _ (mem_sdiff.mp h).1))]
      refine add_le_add_left ?_ z
      have card : (univ.image e \ K).card ≤ 3 :=
        (card_le_card sdiff_subset).trans (card_image_le.trans_eq (by simp))
      calc
        _ ≤ ∑ x ∈ univ.image e \ K, C * α :=
          sum_le_sum fun x hx => (ret.other x (mem_sdiff.mp hx).2).trans yn
        _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast card) (mul_nonneg C0 α0)
    linarith [show M * α = n * (C * α) + 3 * (C * α) by simp only [M]; ring]
  have scale := dist_scale (S := S) hq (goal_lottery fun i : Fin 4 => f i) hσ
  set δ := dist q (goal fun i : Fin 4 => f i) with hδ
  have δ0 : 0 ≤ δ := dist_nonneg _ _
  exact squeeze hσ σ1 pos WW z0 zσ δ0 (scale.trans (by linarith)) key

#print axioms gap
end FourRanks.Three
