import NearMaximum
import SharpThree
import SmallElectorates
import Mathlib.Algebra.Order.Chebyshev

/-! Smaller statements from the paper: the displayed decimals of the extremal
lotteries, the first-choice bound for a fixed number of candidates, the
election with every ranking equally frequent, and the three-place lemma with
the rival weights in sorted order. -/
open Finset
noncomputable section
namespace FourRanks
open Core (Sharp)
open Core.Insert (Prefix)

/-! ### Decimals -/

theorem U_bounds {g : ℝ} (hg : Sharp g) : 80263939/10^10 ≤ Core.U g ∧ Core.U g ≤ 80263940/10^10 :=
  ⟨le_trans (by norm_num [Core.U]) (Core.U_mono (by norm_num) hg.low),
    (Core.U_mono (by linarith [hg.low]) hg.high).trans (by norm_num [Core.U])⟩

theorem V_bounds {g : ℝ} (hg : Sharp g) : 320259143/10^10 ≤ Core.V g ∧ Core.V g ≤ 320259145/10^10 := by
  obtain ⟨u₁,u₂⟩ := U_bounds hg
  have low := hg.low
  have high := hg.high
  unfold Core.V Core.linear
  set u := Core.U g
  have d : 0 < 2 * (7 - u) := by linarith
  rw [le_div_iff₀ d,div_le_iff₀ d]
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr u₁) (sub_nonneg.mpr u₂),
    mul_nonneg (sub_nonneg.mpr u₁) (sub_nonneg.mpr low),mul_nonneg (sub_nonneg.mpr u₂) (sub_nonneg.mpr high),
    mul_nonneg (sub_nonneg.mpr u₁) (sub_nonneg.mpr high),mul_nonneg (sub_nonneg.mpr u₂) (sub_nonneg.mpr low)]

/-- Agreement with a displayed number of five decimals. -/
def Shows (x d : ℝ) : Prop := |x - d| ≤ 5 / 10^6

theorem shows_div {N Z d : ℝ} (hZ : 0 < Z) (h₁ : (d - 5/10^6) * Z ≤ N) (h₂ : N ≤ (d + 5/10^6) * Z) :
    Shows (N / Z) d :=
  abs_le.mpr ⟨by linarith [(le_div_iff₀ hZ).mpr h₁],by linarith [(div_le_iff₀ hZ).mpr h₂]⟩

/-- The rival weights, the ballot frequencies and the winning probabilities at
the sharp constant, to five decimals. -/
theorem decimals {g : ℝ} (hg : Sharp g) :
    (Shows (topA g) 0.34936 ∧ Shows (topB g) 0.34133 ∧ Shows (topC g) 0.30931) ∧
    (Shows (limitShare g 0) 0.43260 ∧ Shows (limitShare g 1) 0.37256 ∧ Shows (limitShare g 2) 0.19484) ∧
    (Shows (Core.win (topA g) (topB g) (topC g) 0) 0.35668 ∧
      Shows (Core.win (topA g) (topB g) (topC g) 1) 0.34627 ∧
      Shows (Core.win (topA g) (topB g) (topC g) 2) 0.29705) := by
  obtain ⟨u₁,u₂⟩ := U_bounds hg
  obtain ⟨v₁,v₂⟩ := V_bounds hg
  have a₁ : 34935956/10^8 ≤ topA g := by unfold topA Core.X; linarith
  have a₂ : topA g ≤ 34935957/10^8 := by unfold topA Core.X; linarith
  have b₁ : 34133317/10^8 ≤ topB g := by unfold topB Core.Y; linarith
  have b₂ : topB g ≤ 34133318/10^8 := by unfold topB Core.Y; linarith
  have c₁ : 30930725/10^8 ≤ topC g := by unfold topC Core.W; linarith
  have c₂ : topC g ≤ 30930726/10^8 := by unfold topC Core.W; linarith
  have zp := Core.z_pos (top_triangle hg)
  rw [limit_share hg]
  set a := topA g
  set b := topB g
  set c := topC g
  have box {x y l₁ h₁ l₂ h₂ : ℝ} (p : 0 ≤ l₁) (q : 0 ≤ l₂) (x₁ : l₁ ≤ x) (x₂ : x ≤ h₁) (y₁ : l₂ ≤ y)
      (y₂ : y ≤ h₂) : l₁ * l₂ ≤ x * y ∧ x * y ≤ h₁ * h₂ :=
    ⟨mul_le_mul x₁ y₁ q (p.trans x₁),mul_le_mul x₂ y₂ (q.trans y₁) ((p.trans x₁).trans x₂)⟩
  obtain ⟨p₁,p₂⟩ := box (by norm_num) (by norm_num) a₁ a₂ a₁ a₂
  obtain ⟨p₃,p₄⟩ := box (by norm_num) (by norm_num) a₁ a₂ b₁ b₂
  obtain ⟨p₅,p₆⟩ := box (by norm_num) (by norm_num) a₁ a₂ c₁ c₂
  obtain ⟨p₇,p₈⟩ := box (by norm_num) (by norm_num) b₁ b₂ b₁ b₂
  obtain ⟨p₉,p₁₀⟩ := box (by norm_num) (by norm_num) b₁ b₂ c₁ c₂
  obtain ⟨p₁₁,p₁₂⟩ := box (by norm_num) (by norm_num) c₁ c₂ c₁ c₂
  norm_num at p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ p₉ p₁₀ p₁₁ p₁₂ a₁ a₂ b₁ b₂ c₁ c₂
  refine ⟨⟨abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩⟩,
    ⟨shows_div zp ?_ ?_,shows_div zp ?_ ?_,shows_div zp ?_ ?_⟩,
    ⟨shows_div zp ?_ ?_,shows_div zp ?_ ?_,shows_div zp ?_ ?_⟩⟩ <;>
    norm_num [Core.Z,Core.y₁,Core.y₂,Core.y₃,Core.x₁,Core.x₂,Core.x₃] <;> linarith

/-! ### First choices with a fixed number of candidates -/

/-- With first choices only, m candidates and any number of voters, the loss is
at most (1 - 1/m)/2. -/
theorem first_le {m n : ℕ} (hm : 1 ≤ m) (hn : 0 < n) :
    worst (m := m) (Prefix 1) n ≤ (1 - 1 / (m : ℝ)) / 2 := by
  have : Nonempty (Fin m) := ⟨⟨0,by omega⟩⟩
  have m0 : (0:ℝ) < m := by exact_mod_cast hm
  refine worst_le hn (prefix_exists m 1) fun rank hr => loss_le_of_response (equal_lottery hn)
    fun q hq => ⟨q,hq,fun i => ?_⟩
  obtain ⟨e,he⟩ := (hr i).reports (by simpa using hm)
  have squares : (m : ℝ)⁻¹ ≤ ∑ x, q x ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := univ) (f := q)
    rw [hq.2,card_univ,Fintype.card_fin,one_pow] at this
    rwa [← one_div,div_le_iff₀ m0,mul_comm]
  have parts : ∑ x, q x ^ 2 = q (e 0) ^ 2 + ∑ x ∈ (univ.image e)ᶜ, q x ^ 2 := by
    rw [← sum_add_sum_compl (univ.image e),sum_image fun _ _ _ _ h => he.inj h]; simp
  rw [he.form_eq hq]
  have t : ∑ x ∈ (univ.image e)ᶜ, q x * ((rest e q - q x) / (((1:ℕ) : ℝ) + 1)) =
      (rest e q ^ 2 - ∑ x ∈ (univ.image e)ᶜ, q x ^ 2) / 2 := by
    rw [sub_div,sum_div,sq (rest e q)]
    nth_rw 2 [rest]
    rw [sum_mul,sum_div,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by push_cast; ring
  rw [t,rest_eq he.inj hq]
  generalize ∑ x ∈ (univ.image e)ᶜ, q x ^ 2 = N at parts
  rw [parts] at squares
  simp
  nlinarith

/-- With m voters the bound is reached, by m different favorites. -/
theorem first_exact {m : ℕ} (hm : 2 ≤ m) : worst (m := m) (Prefix 1) m = (1 - 1 / (m : ℝ)) / 2 := by
  have : NeZero m := ⟨by omega⟩
  have pos : 0 < m := by omega
  have m0 : (0:ℝ) < m := by exact_mod_cast pos
  have hv := equal_lottery pos
  refine le_antisymm (first_le (by omega) pos) ((le_trans ?_ (le_of_eq (loss_value hv).symm)).trans
    (loss_le_worst pos fun i => cyclic_prefix (by omega) i))
  refine le_value (q := equal m) hv fun j => ?_
  have charge (i : Fin m) : (if i = j then 0 else (m:ℝ) / 2) ≤ ∑ a, entry (cyclic m 1 i) a j := by
    split
    · exact sum_nonneg fun a _ => entry_nonneg _ _ _
    · next ne =>
      have late {a : Fin m} (h : a ≠ i) : 1 ≤ (a - i).val := by
        rw [Nat.one_le_iff_ne_zero]
        exact fun e => h (sub_eq_zero.mp (Fin.val_injective e))
      have own : entry (cyclic m 1 i) i j = 1 := by
        have t : top (cyclic m 1 i) i = {i} := by
          ext x; simp [mem_top,cyclic]
        rw [entry,t,if_neg (by simpa using Ne.symm ne)]; simp
      rw [← add_sum_erase _ _ (mem_univ i),own]
      have other : ∀ a ∈ (univ.erase i).erase j, entry (cyclic m 1 i) a j = 1/2 := fun a ha => by
        obtain ⟨h₁,h₂⟩ := mem_erase.mp ha
        rw [unlisted_pair (by omega) (late (Ne.symm ne)) (late (mem_erase.mp h₂).1) h₁]; norm_num
      have card : (((univ.erase i).erase j).card : ℝ) = m - 2 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm ne,mem_univ j⟩),card_erase_of_mem (mem_univ i),card_univ,
          Fintype.card_fin,Nat.sub_sub,Nat.cast_sub hm]; norm_num
      have := sum_le_sum_of_subset_of_nonneg (erase_subset j (univ.erase i))
        fun a _ _ => entry_nonneg (cyclic m 1 i) a j
      rw [sum_congr rfl other,sum_const,nsmul_eq_mul,card] at this
      linarith
  have total := sum_le_sum fun i (_ : i ∈ univ) => charge i
  have e : ∑ i : Fin m, (if i = j then 0 else (m:ℝ) / 2) = (m - 1) * (m / 2) := by
    rw [← add_sum_erase _ _ (mem_univ j),if_pos rfl,zero_add,
      sum_congr rfl fun i hi => if_neg (mem_erase.mp hi).1,sum_const,card_erase_of_mem (mem_univ j),card_univ,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_sub (by omega)]
    norm_num
  have c : col (matrix (cyclic m 1) (equal m)) (equal m) j =
      1 / m * (1 / m * ∑ i, ∑ a, entry (cyclic m 1 i) a j) := by
    simp only [col,matrix,equal,← mul_sum]
    rw [sum_comm]
  rw [e] at total
  rw [c]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left total
    (by positivity)) (by positivity))
  field_simp

/-! ### All rankings equally frequent -/

/-- One voter for every ranking of m names. -/
def everyone (m : ℕ) (σ : Equiv.Perm (Fin m)) (x : Fin m) : ℕ := σ x

/-- With all rankings equally frequent, the only optimal lottery is uniform. -/
theorem everyone_uniform {m : ℕ} (hm : 2 ≤ m) {p : Fin m → ℝ} (hp : lottery p) :
    (∀ a, row (matrix (everyone m) fun _ => 1 / (Fintype.card (Equiv.Perm (Fin m)) : ℝ)) a p ≤
      loss (everyone m) fun _ => 1 / (Fintype.card (Equiv.Perm (Fin m)) : ℝ)) ↔ ∀ a, p a = 1 / m := by
  have : Nonempty (Fin m) := ⟨⟨0,by omega⟩⟩
  have m0 : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  set N : ℝ := ((Fintype.card (Equiv.Perm (Fin m)) : ℕ) : ℝ) with hN
  have N0 : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  have hv : lottery fun _ : Equiv.Perm (Fin m) => 1 / N :=
    ⟨fun _ => by positivity,by rw [sum_const,card_univ,nsmul_eq_mul]; field_simp; exact hN.symm⟩
  set M := matrix (everyone m) fun _ => 1 / N with hM
  -- moving the names of a ballot moves its entries
  have move (σ τ : Equiv.Perm (Fin m)) (a b : Fin m) : entry (everyone m (σ * τ)) a b = entry (everyone m σ) (τ a) (τ b) := by
    have t : top (everyone m σ) (τ a) = (top (everyone m (σ * τ)) a).map τ.toEmbedding := by
      ext x
      simp only [mem_top,mem_map_equiv,everyone,Equiv.Perm.mul_apply,Equiv.apply_symm_apply]
      rw [Equiv.symm_apply_eq]
    simp [entry,t]
  have same (τ : Equiv.Perm (Fin m)) (a b : Fin m) : M a b = M (τ a) (τ b) := by
    simp only [hM,matrix]
    rw [← Equiv.sum_comp (Equiv.mulRight τ)]
    exact sum_congr rfl fun σ _ => by rw [← move]; rfl
  have zero (a) : M a a = 0 := Solve.matrix_self _ _ a
  obtain ⟨x,y,ne⟩ : ∃ x y : Fin m, x ≠ y := ⟨⟨0,by omega⟩,⟨1,by omega⟩,by simp⟩
  have all {a b : Fin m} (h : a ≠ b) : M a b = M x y := by
    let τ := Equiv.swap a x
    have h' : τ b ≠ x := fun e => h (τ.injective (by rw [e]; exact Equiv.swap_apply_left a x))
    rw [same τ a b,same (Equiv.swap (τ b) y) (τ a) (τ b)]
    rw [show τ a = x from Equiv.swap_apply_left a x,Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne h'.symm ne]
  have pos : 0 < M x y := by
    have two : 0 < M x y + M y x := by
      simp only [hM,matrix]
      rw [← sum_add_distrib]
      refine sum_pos (fun σ _ => ?_) univ_nonempty
      rw [← mul_add]
      refine mul_pos (by positivity) ?_
      rcases lt_or_gt_of_ne (σ.injective.ne ne) with h|h
      · have : 0 < entry (everyone m σ) x y := by
          rw [entry,if_neg]
          · exact one_div_pos.mpr (card_pos _ _)
          · rw [mem_top,not_or]; exact ⟨ne.symm,not_lt.mpr h.le⟩
        linarith [entry_nonneg (everyone m σ) y x]
      · have : 0 < entry (everyone m σ) y x := by
          rw [entry,if_neg]
          · exact one_div_pos.mpr (card_pos _ _)
          · rw [mem_top,not_or]; exact ⟨ne,not_lt.mpr h.le⟩
        linarith [entry_nonneg (everyone m σ) x y]
    rw [all ne.symm] at two; linarith
  have rows {p : Fin m → ℝ} (hp : lottery p) (a) : row M a p = M x y * (1 - p a) := by
    have total := hp.2
    rw [← add_sum_erase _ _ (mem_univ a)] at total
    rw [row,← add_sum_erase _ _ (mem_univ a),zero,mul_zero,zero_add,
      sum_congr rfl fun b hb => by rw [all (mem_erase.mp hb).1.symm],← sum_mul,← total]; ring
  have uniform := equal_lottery (n := m) (by omega)
  have value : loss (everyone m) (fun _ => 1 / N) = M x y * (1 - 1 / m) := by
    rw [loss_value hv]
    refine le_antisymm (value_le uniform fun a => (rows uniform a).le) (le_value uniform fun b => le_of_eq ?_)
    have total := uniform.2
    rw [← add_sum_erase _ _ (mem_univ b)] at total
    change _ = col M (equal m) b
    rw [col,← add_sum_erase _ _ (mem_univ b),zero,mul_zero,zero_add,
      sum_congr rfl fun a ha => by rw [all (mem_erase.mp ha).1],← sum_mul]
    have e : equal m b = 1 / m := rfl
    rw [e] at total
    linear_combination (-(M x y)) * total
  constructor
  · intro h
    have low (a) : 1 / (m:ℝ) ≤ p a := by
      have := h a
      rw [rows hp,value] at this
      linarith [le_of_mul_le_mul_left this pos]
    intro a
    refine le_antisymm ?_ (low a)
    by_contra! big
    have := sum_lt_sum (fun a (_ : a ∈ univ) => low a) ⟨a,mem_univ a,big⟩
    rw [hp.2,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at this
    field_simp at this; exact lt_irrefl _ this
  · intro h a
    rw [rows hp,value,h]

/-! ### Sorted rival weights with three reported places -/

section Sorted
variable {A : Type} [Fintype A] [DecidableEq A] {q : A → ℝ}

omit [Fintype A] in
/-- Among sets of one size, the set of the smallest costs has the smallest sum. -/
theorem least_sum {S T : Finset A} (card : S.card = T.card) {f : A → ℝ} {c : ℝ} (low : ∀ x ∈ S, f x ≤ c)
    (high : ∀ x ∉ S, c ≤ f x) : ∑ x ∈ S, f x ≤ ∑ x ∈ T, f x := by
  have a := sum_le_card_nsmul (S \ T) f c fun x hx => low x (mem_sdiff.mp hx).1
  have b := card_nsmul_le_sum (T \ S) f c fun x hx => high x (mem_sdiff.mp hx).2
  have e : (S \ T).card = (T \ S).card := by
    have h₁ := card_sdiff_add_card_inter S T
    have h₂ := card_sdiff_add_card_inter T S
    rw [inter_comm] at h₂; omega
  rw [e] at a
  have p := sum_sdiff (f := f) (inter_subset_left : S ∩ T ⊆ S)
  have p' := sum_sdiff (f := f) (inter_subset_left : T ∩ S ⊆ T)
  rw [sdiff_inter_self_left] at p
  rw [sdiff_inter_self_left,inter_comm] at p'
  linarith

/-- The distance to an extremal lottery counts the missing weight twice. -/
theorem dist_goal (hq : lottery q) {g : Fin 4 → A} (hg : Function.Injective g) :
    dist q (Three.goal g) = 2 * ∑ i : Fin 4, max ((Three.bar i : ℝ) / 7 - q (g i)) 0 := by
  have at_name (i : Fin 4) : Three.goal g (g i) = (Three.bar i : ℝ) / 7 := by simp [Three.goal,hg.eq_iff]
  have away {x} (h : x ∉ univ.image g) : Three.goal g x = 0 :=
    sum_eq_zero fun i _ => if_neg fun e => h (mem_image.mpr ⟨i,mem_univ i,e⟩)
  have pointwise (x) : |q x - Three.goal g x| = (q x - Three.goal g x) + 2 * max (Three.goal g x - q x) 0 := by
    rcases le_total (q x) (Three.goal g x) with h|h
    · rw [abs_of_nonpos (by linarith),max_eq_left (by linarith)]; ring
    · rw [abs_of_nonneg (by linarith),max_eq_right (by linarith)]; ring
  have rest : ∑ x ∈ (univ.image g)ᶜ, max (Three.goal g x - q x) 0 = 0 := sum_eq_zero fun x hx => by
    rw [away (mem_compl.mp hx)]; exact max_eq_right (by linarith [hq.1 x])
  rw [dist,sum_congr rfl fun x _ => pointwise x,sum_add_distrib,sum_sub_distrib,hq.2,
    (Three.goal_lottery g).2,sub_self,zero_add,← mul_sum,← sum_add_sum_compl (univ.image g),
    sum_image hg.injOn,rest,add_zero]
  simp only [at_name]

/-- The nearest extremal lottery puts its weights on the four largest weights. -/
theorem sorted_nearest (hq : lottery q) {g g' : Fin 4 → A} (hg : Function.Injective g)
    (hg' : Function.Injective g') (sorted : ∀ i j, i ≤ j → q (g j) ≤ q (g i))
    (top : ∀ x ∉ Set.range g, q x ≤ q (g 3)) :
    dist q (Three.goal g) ≤ dist q (Three.goal g') := by
  rw [dist_goal hq hg,dist_goal hq hg']
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  -- all four names against weight 1/7, and the first three against the additional 1/7
  let f (x : A) := max (1/7 - q x) 0
  let d (x : A) := max (2/7 - q x) 0 - max (1/7 - q x) 0
  have anti {x y : A} (h : q y ≤ q x) : f x ≤ f y ∧ d x ≤ d y := by
    refine ⟨max_le_max (by linarith) le_rfl,?_⟩
    simp only [d]
    rcases max_cases (2/7 - q x) 0 with ⟨e₁,_⟩|⟨e₁,_⟩ <;> rcases max_cases (1/7 - q x) 0 with ⟨e₂,_⟩|⟨e₂,_⟩ <;>
      rcases max_cases (2/7 - q y) 0 with ⟨e₃,_⟩|⟨e₃,_⟩ <;> rcases max_cases (1/7 - q y) 0 with ⟨e₄,_⟩|⟨e₄,_⟩ <;>
      rw [e₁,e₂,e₃,e₄] <;> linarith
  have split (k : Fin 4 → A) (hk : Function.Injective k) :
      ∑ i : Fin 4, max ((Three.bar i : ℝ) / 7 - q (k i)) 0 =
        ∑ x ∈ univ.image k, f x + ∑ x ∈ univ.image (k ∘ Fin.castSucc : Fin 3 → A), d x := by
    rw [sum_image hk.injOn,sum_image (hk.comp (Fin.castSucc_injective 3)).injOn]
    rw [Fin.sum_univ_castSucc (n := 3),Fin.sum_univ_castSucc (n := 3)]
    have bar₂ (i : Fin 3) : (Three.bar (i.castSucc : Fin 4) : ℝ) = 2 := by fin_cases i <;> rfl
    have bar₁ : (Three.bar (Fin.last 3 : Fin 4) : ℝ) = 1 := by norm_num [Three.bar]
    simp only [bar₂,bar₁,Function.comp_apply,f,d,sum_sub_distrib]
    ring
  rw [split g hg,split g' hg']
  have below {x} (h : ∀ i : Fin 3, g i.castSucc ≠ x) : q x ≤ q (g 2) := by
    by_cases hx : x ∈ Set.range g
    · obtain ⟨i,rfl⟩ := hx
      refine sorted 2 i (not_lt.mp fun l => h ⟨i,by omega⟩ rfl)
    · exact (top x hx).trans (sorted 2 3 (by decide))
  refine add_le_add (least_sum ?_ (c := f (g 3)) (fun x hx => ?_) fun x hx => ?_)
    (least_sum ?_ (c := d (g 2)) (fun x hx => ?_) fun x hx => ?_)
  · rw [card_image_of_injective _ hg,card_image_of_injective _ hg']
  · obtain ⟨i,_,rfl⟩ := mem_image.mp hx; exact (anti (sorted i 3 (Fin.le_last i))).1
  · exact (anti (top x (by simpa using hx))).1
  · rw [card_image_of_injective _ (hg.comp (Fin.castSucc_injective 3)),
      card_image_of_injective _ (hg'.comp (Fin.castSucc_injective 3))]
  · obtain ⟨i,_,rfl⟩ := mem_image.mp hx; exact (anti (sorted i.castSucc 2 (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i)))).2
  · exact (anti (below fun i e => hx (mem_image.mpr ⟨i,mem_univ i,e⟩))).2

end Sorted

#print axioms sorted_nearest
#print axioms decimals
#print axioms first_exact
#print axioms everyone_uniform
end FourRanks
