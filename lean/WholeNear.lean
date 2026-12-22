import WholeUpper

/-! Whole voters with three reported places, fifth part: from a loss close to
2/7 to the exact shape of the profile. -/
open Finset
noncomputable section
namespace FourRanks.Three
open Core.Insert (Prefix pos pos_one)
variable {A : Type} [Fintype A] [DecidableEq A] {n : ℕ} {rank : Fin n → A → ℕ} {g : Fin 4 → A}
  {spot : Fin n → Fin 4 → Fin 4} {r : A → ℕ}

theorem pay_range : ∀ s i j, 0 ≤ pay s i j ∧ pay s i j ≤ 12 := by
  intro s i j
  unfold pay
  split
  · norm_num
  · generalize s i = a; revert a; decide

theorem mean_types (a b : Fin 4) :
    mean4 a b = ∑ k : Fin 3, (pay (types (k.castLE (by norm_num))) a b : ℝ) / 12 / 3 := by
  have t : ∀ k : Fin 3, ∀ a b, pay (types (k.castLE (by norm_num))) a b =
      ![![![0,12,12,12],![0,0,3,0],![0,3,0,0],![0,6,6,0]],![![0,0,3,0],![12,0,12,12],![3,0,0,0],![6,0,6,0]],
        ![![0,3,0,0],![3,0,0,0],![12,12,0,12],![6,6,0,0]]] k a b := by decide +kernel
  simp only [t]
  fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_succ,mean4] <;> norm_num

/-- With n voters and a loss within 1/n² of 2/7 the deviations are bounded. -/
theorem near_profile : ∃ K : ℝ, 1 ≤ K ∧ ∀ {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] {n : ℕ}
    {rank : Fin n → A → ℕ}, 15 ≤ n → (∀ i, Prefix 3 (rank i)) → 2/7 - 1 / (n:ℝ)^2 ≤ loss rank (equal n) →
    ∃ g spot, Near4 rank g spot K ∧ ∀ i, Proper (spot i) := by
  obtain ⟨C,hC,near⟩ := near_maximum
  refine ⟨6 * C + 1,by linarith,?_⟩
  intro A _ _ _ n rank hn hr h
  have n15 : (15:ℝ) ≤ n := by exact_mod_cast hn
  have np : (0:ℝ) < n := by linarith
  have hv := equal_lottery (n := n) (by omega)
  obtain ⟨g,hg,f⟩ := near hv hr (ε := 1 / (n:ℝ)^2) (by positivity)
    (one_div_le_one_div_of_le (by norm_num) (by nlinarith)) h
  have root : √(1 / (n:ℝ)^2) = 1 / n := by
    rw [Real.sqrt_div zero_le_one,Real.sqrt_one,Real.sqrt_sq np.le]
  rw [root] at f
  have card : 3 ≤ Fintype.card A := by
    have := Fintype.card_le_of_injective g hg
    rw [Fintype.card_fin] at this; omega
  choose spot hs hp using fun i => spots_exist hg card (hr i)
  set N : Fin 3 → ℝ := fun k => ∑ i, hit g k (rank i) with hN
  have dev (k) : |N k - n / 3| ≤ C := by
    have e : ∑ i, equal n i * hit g k (rank i) - 1/3 = (N k - n / 3) / n := by
      simp only [hN,equal,← mul_sum]; field_simp
    have := f k
    rw [e,abs_div,abs_of_pos np,div_le_iff₀ np] at this
    refine this.trans_eq ?_
    field_simp
  have others : ∑ i, (1 - ∑ k, hit g k (rank i)) = n - ∑ k, N k := by
    rw [sum_sub_distrib,sum_comm]; simp [hN]
  have few : ∑ i, (1 - ∑ k, hit g k (rank i)) ≤ 3 * C := by
    rw [others,Fin.sum_univ_three]
    linarith [(abs_le.mp (dev 0)).1,(abs_le.mp (dev 1)).1,(abs_le.mp (dev 2)).1]
  refine ⟨g,spot,⟨hg,hs,fun a b => ?_,by linarith⟩,hp⟩
  -- split each ballot into its main kind and a remainder
  set M : Fin 3 → ℝ := fun k => (pay (types (k.castLE (by norm_num))) a b : ℝ) / 12 with hM
  have unit (s) : 0 ≤ (pay s a b : ℝ) / 12 ∧ (pay s a b : ℝ) / 12 ≤ 1 := by
    have h₁ : (0:ℝ) ≤ pay s a b := by exact_mod_cast (pay_range s a b).1
    have h₂ : (pay s a b : ℝ) ≤ 12 := by exact_mod_cast (pay_range s a b).2
    constructor <;> linarith
  have each (i) : 0 ≤ (pay (spot i) a b : ℝ) / 12 - ∑ k, hit g k (rank i) * M k ∧
      (pay (spot i) a b : ℝ) / 12 - ∑ k, hit g k (rank i) * M k ≤ 1 - ∑ k, hit g k (rank i) := by
    classical
    by_cases some : ∃ k, Kind g k (rank i)
    · obtain ⟨k,hk⟩ := some
      have one (j) : hit g j (rank i) = if j = k then 1 else 0 := by
        rw [hit_eq]; exact if_congr ⟨fun h => h.unique hg hk,fun h => h ▸ hk⟩ rfl rfl
      have : spot i = types (k.castLE (by norm_num)) := (hs i).unique (hk.at hg)
      simp only [one,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,if_true,hM,this]
      norm_num
    · have none (k) : hit g k (rank i) = 0 := by rw [hit_eq]; exact if_neg fun h => some ⟨k,h⟩
      simp only [none,zero_mul,sum_const_zero,sub_zero]
      exact unit _
  have split : excess4 spot a b = ∑ k, (N k - n / 3) * M k +
      ∑ i, ((pay (spot i) a b : ℝ) / 12 - ∑ k, hit g k (rank i) * M k) := by
    have c : ∑ i, ∑ k, hit g k (rank i) * M k = ∑ k, N k * M k := by
      rw [sum_comm]; simp only [hN,sum_mul]
    rw [excess4,mean_types,Fintype.card_fin,sum_sub_distrib,c]
    simp only [sub_mul,sum_sub_distrib,mul_sum]
    have : ∀ k, (n:ℝ) / 3 * M k = n * (M k / 3) := fun k => by ring
    simp only [this]; ring
  have main : |∑ k, (N k - n / 3) * M k| ≤ 3 * C := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _ : Fin 3, C := sum_le_sum fun k _ => by
          rw [abs_mul,abs_of_nonneg (unit _).1]
          exact (mul_le_mul (dev k) (unit _).2 (unit _).1 hC.le).trans_eq (mul_one C)
      _ = 3 * C := by simp
  have rest := (sum_le_sum fun i (_ : i ∈ univ) => (each i).2).trans few
  have rest0 := sum_nonneg fun i (_ : i ∈ univ) => (each i).1
  rw [split]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg rest0]; linarith

/-! ### Shapes -/

/-- The ballot reports favorites i and j, then a name outside g. -/
def Turn (g : Fin 4 → A) (i j : Fin 3) (r : A → ℕ) : Prop :=
  ∃ x, x ∉ Set.range g ∧ Reports r ![g i.castSucc,g j.castSucc,x]

/-- Numbers of voters with a property. -/
def voters (P : Fin n → Prop) : ℕ := by classical exact (univ.filter P).card

/-- A ballot with a given pair of names in the first two places and nothing else of g. -/
theorem from_spots (hA : 3 ≤ Fintype.card A) (hr : Prefix 3 r) {s : Fin 4 → Fin 4} (h : At g r s) {a b : Fin 4}
    (ha : s a = 0) (hb : s b = 1) (rest : ∀ c, s c ≠ 2) : ∃ x, x ∉ Set.range g ∧ Reports r ![g a,g b,x] := by
  obtain ⟨e,he⟩ := hr.reports hA
  have pa : pos r (g a) = 1 := by rw [h a,ha]; rfl
  have pb : pos r (g b) = 2 := by rw [h b,hb]; rfl
  have find {x : A} (hx : pos r x ≤ 3) : ∃ k : Fin 3, e k = x := by
    by_contra n
    have := place_other he (x := x) n; omega
  obtain ⟨k,hk⟩ := find (x := g a) (by omega)
  obtain ⟨l,hl⟩ := find (x := g b) (by omega)
  have k0 : k = 0 := by have := place_shown he k; rw [hk] at this; exact Fin.ext (by change _ = 0; omega)
  have l1 : l = 1 := by have := place_shown he l; rw [hl] at this; exact Fin.ext (by change _ = 1; omega)
  subst k0; subst l1
  refine ⟨e 2,?_,?_⟩
  · rintro ⟨c,hc⟩
    have := place_shown he 2
    rw [← hc,h c] at this
    have : (s c).val = 2 := by change _ = 2 + 1 at this; omega
    exact rest c (Fin.ext this)
  · convert he using 1
    funext i; fin_cases i
    · exact hk.symm
    · exact hl.symm
    · rfl

/-- One main ballot more for the third favorite. -/
def ShapeOne (g : Fin 4 → A) (rank : Fin n → A → ℕ) (t : ℕ) : Prop :=
  (∀ i, ∃ k, Kind g k (rank i)) ∧ voters (fun i => Kind g 0 (rank i)) = t ∧
    voters (fun i => Kind g 1 (rank i)) = t ∧ voters (fun i => Kind g 2 (rank i)) = t + 1

/-- One main ballot more for the third favorite, and one ballot B A x. -/
def ShapeTwo (g : Fin 4 → A) (rank : Fin n → A → ℕ) (t : ℕ) : Prop :=
  (∀ i, Turn g 1 0 (rank i) ∨ ∃ k, Kind g k (rank i)) ∧ voters (fun i => Kind g 0 (rank i)) = t ∧
    voters (fun i => Kind g 1 (rank i)) = t ∧ voters (fun i => Kind g 2 (rank i)) = t + 1 ∧
    voters (fun i => Turn g 1 0 (rank i)) = 1

/-- The same names with the favorites in another order. -/
def relabel (g : Fin 4 → A) (σ : Fin 3 → Fin 3) : Fin 4 → A :=
  ![g (σ 0).castSucc,g (σ 1).castSucc,g (σ 2).castSucc,g 3]

omit [Fintype A] [DecidableEq A] in
theorem relabel_at (g : Fin 4 → A) (σ : Fin 3 → Fin 3) (k : Fin 3) :
    relabel g σ k.castSucc = g (σ k).castSucc := by fin_cases k <;> rfl

omit [Fintype A] [DecidableEq A] in
theorem relabel_range (g : Fin 4 → A) {σ : Fin 3 → Fin 3} (hσ : Function.Injective σ) :
    Set.range (relabel g σ) = Set.range g := by
  ext x; constructor
  · rintro ⟨i,rfl⟩; fin_cases i <;> exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    by_cases h : i = 3
    · exact ⟨3,by rw [h]; rfl⟩
    · obtain ⟨k,rfl⟩ : ∃ k : Fin 3, i = k.castSucc := ⟨⟨i,by omega⟩,rfl⟩
      obtain ⟨l,rfl⟩ := (Finite.injective_iff_surjective.mp hσ) k
      exact ⟨l.castSucc,relabel_at g σ l⟩

omit [Fintype A] [DecidableEq A] in
theorem relabel_inj (hg : Function.Injective g) {σ : Fin 3 → Fin 3} (hσ : Function.Injective σ) :
    Function.Injective (relabel g σ) := by
  intro i j h
  have split (i : Fin 4) : i = 3 ∨ ∃ k : Fin 3, i = k.castSucc := by
    by_cases h : i = 3
    · exact Or.inl h
    · exact Or.inr ⟨⟨i,by omega⟩,rfl⟩
  rcases split i with rfl|⟨k,rfl⟩ <;> rcases split j with rfl|⟨l,rfl⟩
  · rfl
  · rw [relabel_at] at h
    exact absurd (hg (show g 3 = _ from h)) (Fin.castSucc_lt_last _).ne'
  · rw [relabel_at] at h
    exact absurd (hg (show _ = g 3 from h)) (Fin.castSucc_lt_last _).ne
  · rw [relabel_at,relabel_at] at h
    rw [hσ (Fin.castSucc_injective _ (hg h))]

omit [Fintype A] [DecidableEq A] in
theorem kind_relabel {σ : Fin 3 → Fin 3} (hσ : Function.Injective σ) (k : Fin 3) :
    Kind (relabel g σ) k r ↔ Kind g (σ k) r := by
  unfold Kind; rw [relabel_range g hσ,relabel_at]; rfl

omit [Fintype A] [DecidableEq A] in
theorem turn_relabel {σ : Fin 3 → Fin 3} (hσ : Function.Injective σ) (i j : Fin 3) :
    Turn (relabel g σ) i j r ↔ Turn g (σ i) (σ j) r := by
  unfold Turn; rw [relabel_range g hσ,relabel_at,relabel_at]

#print axioms near_profile
#print axioms from_spots
end FourRanks.Three
