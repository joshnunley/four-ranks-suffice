import FourVoters

/-! One voter, two voters, and two candidates. Together with the other sizes,
the number of candidates never matters once there are three. -/
open Finset
noncomputable section
namespace FourRanks
open Core.Insert (pos pos_one pos_lt pos_eq)
open Solve (place_exists entry_above entry_pos)
variable {A V : Type} [Fintype A] [DecidableEq A] [Fintype V] {m n : ℕ}

theorem loss_nonneg [Nonempty A] {rank : V → A → ℕ} {v : V → ℝ} (hv : lottery v) : 0 ≤ loss rank v := by
  obtain ⟨_,q,_,hq,_⟩ := saddle (matrix rank v)
  rw [loss_value hv]
  exact le_value hq fun b => sum_nonneg fun a _ => mul_nonneg (hq.1 a) (Solve.matrix_nonneg hv a b)

/-- A winner drawn from two names, each with probability 1/2. -/
theorem half_lottery (x y : A) :
    lottery (fun a => (if a = x then 1/2 else 0) + if a = y then (1/2 : ℝ) else 0) :=
  ⟨fun a => by dsimp only; split <;> split <;> norm_num,by simp [sum_add_distrib]; norm_num⟩

theorem half_row (x y a : A) (K : A → A → ℝ) :
    row K a (fun a => (if a = x then 1/2 else 0) + if a = y then (1/2 : ℝ) else 0) =
      1/2 * K a x + 1/2 * K a y := by
  simp [row,add_mul,sum_add_distrib]

/-- One voter loses nothing. -/
theorem one_voter (hm : 0 < m) : worst (m := m) Function.Injective 1 = 0 := by
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  apply le_antisymm
  · refine worst_le one_pos ⟨Fin.val,Fin.val_injective⟩ fun rank inj => ?_
    obtain ⟨x,hx⟩ := place_exists (inj 0) (k := 1) le_rfl hm
    rw [loss_value (equal_lottery one_pos)]
    refine value_le (half_lottery x x) fun a => le_of_eq ?_
    have top : entry (rank 0) a x = 0 := entry_above (by
      by_cases e : a = x
      · exact Or.inl e
      · have := pos_one (rank 0) a
        have : pos (rank 0) a ≠ 1 := fun k => e (inj 0 (pos_eq.mp (k.trans hx.symm)))
        exact Or.inr (by omega))
    rw [half_row,matrix,Fin.sum_univ_one,top]; ring
  · obtain ⟨⟨rank,_,e⟩,_⟩ := worst_attained (m := m) one_pos ⟨Fin.val,Fin.val_injective⟩
    exact e ▸ loss_nonneg (equal_lottery one_pos)

/-- Two voters lose at most 1/4, by electing each favorite with probability 1/2. -/
theorem two_voters_le (hm : 0 < m) : worst (m := m) Function.Injective 2 ≤ 1/4 := by
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  refine worst_le two_pos ⟨Fin.val,Fin.val_injective⟩ fun rank inj => ?_
  obtain ⟨x,hx⟩ := place_exists (inj 0) (k := 1) le_rfl hm
  obtain ⟨y,hy⟩ := place_exists (inj 1) (k := 1) le_rfl hm
  -- a rival of the favorite is lower down
  have fav (i) {z a} (hz : pos (rank i) z = 1) : entry (rank i) a z = 0 ∧
      (a = z ∨ ∀ b, entry (rank i) a b ≤ 1/2) := by
    by_cases e : a = z
    · exact ⟨entry_above (Or.inl e),Or.inl e⟩
    have := pos_one (rank i) a
    have : pos (rank i) a ≠ 1 := fun k => e (inj i (pos_eq.mp (k.trans hz.symm)))
    exact ⟨entry_above (Or.inr (by omega)),Or.inr fun b => (entry_pos _ a b).trans
      (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 2 ≤ pos (rank i) a)))⟩
  rw [loss_value (equal_lottery two_pos)]
  refine value_le (half_lottery x y) fun a => ?_
  rw [half_row]
  simp only [matrix,Fin.sum_univ_two,equal]
  obtain ⟨h₁,h₂⟩ := fav 0 (a := a) hx
  obtain ⟨h₃,h₄⟩ := fav 1 (a := a) hy
  rw [h₁,h₃]
  have b₁ := entry_le (rank 0) a y
  have b₂ := entry_le (rank 1) a x
  push_cast
  rcases h₂ with rfl|h₂
  · by_cases e : a = y
    · subst e; rw [h₁,h₃]; norm_num
    · have : entry (rank 1) a a = 0 := entry_above (Or.inl rfl)
      rw [this]; linarith
  · rcases h₄ with rfl|h₄
    · have : entry (rank 0) a a = 0 := entry_above (Or.inl rfl)
      rw [this]; linarith
    · linarith [h₂ y,h₄ x]

/-! ### Two candidates -/

/-- The two orders of two candidates. -/
def orders2 (i : Fin 2) (a : Fin 2) : ℕ := if a = i then 1 else 2

/-- With k voters for one candidate and n - k for the other, the loss is the product of the shares. -/
theorem two_loss {rank : Fin n → Fin 2 → ℕ} (hn : 0 < n) (inj : ∀ i, Function.Injective (rank i)) :
    loss rank (equal n) =
      ((univ.filter fun i => rank i 0 < rank i 1).card : ℝ) / n *
        (1 - ((univ.filter fun i => rank i 0 < rank i 1).card : ℝ) / n) := by
  have np : (0:ℝ) < n := by exact_mod_cast hn
  set k := (univ.filter fun i => rank i 0 < rank i 1).card with hk
  have le : (k : ℝ) / n ≤ 1 := by
    rw [div_le_one np]
    have := card_le_univ (univ.filter fun i => rank i 0 < rank i 1)
    rw [Fintype.card_fin] at this; exact_mod_cast this
  have first (i : Fin n) (a b : Fin 2) (ne : a ≠ b) :
      entry (rank i) a b = if rank i a < rank i b then 1 else 0 := by
    split
    · next h =>
      have one : pos (rank i) a = 1 := by
        refine le_antisymm ?_ (pos_one _ _)
        have := card_le_univ (top (rank i) b); rw [Fintype.card_fin] at this
        have := pos_lt.mpr h
        unfold pos at *; omega
      rw [Solve.entry_below ne (pos_lt.mpr h).le,one]; norm_num
    · next h => exact entry_above (Or.inr (pos_lt.mpr
        (lt_of_le_of_ne (not_lt.mp h) fun k => ne (inj i k).symm)))
  have m01 : matrix rank (equal n) 0 1 = k / n := by
    simp only [matrix,first _ 0 1 (by decide),equal,mul_ite,mul_one,mul_zero]
    rw [← sum_filter,sum_const,nsmul_eq_mul,hk]; ring
  have m10 : matrix rank (equal n) 1 0 = 1 - k / n := by
    have : ∀ i, equal n i * entry (rank i) 1 0 = equal n i - equal n i * entry (rank i) 0 1 := fun i => by
      rw [first _ 1 0 (by decide),first _ 0 1 (by decide)]
      rcases lt_trichotomy (rank i 0) (rank i 1) with l|l|l
      · rw [if_neg l.asymm,if_pos l]; ring
      · exact absurd (inj i l) (by decide)
      · rw [if_pos l,if_neg l.asymm]; ring
    rw [matrix,sum_congr rfl fun i _ => this i,sum_sub_distrib,(equal_lottery hn).2]
    exact congrArg (1 - ·) m01
  have self (a) := Solve.matrix_self rank (equal n) a
  have nn : 0 ≤ (k:ℝ) / n := by positivity
  rw [loss_value (equal_lottery hn)]
  apply le_antisymm
  · refine value_le (p := fun a => if a = 0 then (k:ℝ) / n else 1 - k / n)
      ⟨fun a => by dsimp only; split <;> linarith,by simp [Fin.sum_univ_two]⟩ fun a => le_of_eq ?_
    fin_cases a
    · simp [row,Fin.sum_univ_two,self,m01]; ring
    · simp [row,Fin.sum_univ_two,self,m10]
  · refine le_value (q := fun a => if a = 0 then 1 - (k:ℝ) / n else k / n)
      ⟨fun a => by dsimp only; split <;> linarith,by simp [Fin.sum_univ_two]⟩ fun a => le_of_eq ?_
    fin_cases a
    · simp [col,Fin.sum_univ_two,self,m10]
    · simp [col,Fin.sum_univ_two,self,m01]; ring

/-- With two candidates the worst loss is ⌊n²/4⌋ / n². -/
theorem two_candidates (hn : 0 < n) :
    worst (m := 2) Function.Injective n = ((n^2 / 4 : ℕ) : ℝ) / (n:ℝ)^2 := by
  have np : (0:ℝ) < n := by exact_mod_cast hn
  have product (k : ℕ) (hk : k ≤ n) : (k:ℝ) / n * (1 - k / n) = ((k * (n - k) : ℕ) : ℝ) / (n:ℝ)^2 := by
    push_cast [Nat.cast_sub hk]; field_simp
  apply le_antisymm
  · refine worst_le hn ⟨Fin.val,Fin.val_injective⟩ fun rank inj => ?_
    have size := card_le_univ (univ.filter fun i => rank i 0 < rank i 1)
    rw [Fintype.card_fin] at size
    rw [two_loss hn inj,product _ size]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have : ∀ k ≤ n, k * (n - k) ≤ n^2 / 4 := fun k hk => by
      obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [Nat.add_sub_cancel_left,Nat.le_div_iff_mul_le (by norm_num)]
      nlinarith [sq_nonneg ((k:ℤ) - l),mul_self_nonneg ((k:ℤ) - l),
        Nat.mul_self_le_mul_self_iff.mpr (le_refl k),two_mul_le_add_sq k l]
    exact_mod_cast this _ size
  · let rank (i : Fin n) : Fin 2 → ℕ := orders2 (if i.val < n / 2 then 0 else 1)
    have inj (i) : Function.Injective (rank i) := by
      intro a b h
      revert h; simp only [rank,orders2]
      split <;> fin_cases a <;> fin_cases b <;> simp
    have count : (univ.filter fun i => rank i 0 < rank i 1).card = n / 2 := by
      have : (univ.filter fun i => rank i 0 < rank i 1) = univ.filter fun i : Fin n => i.val < n / 2 := by
        ext i; simp only [mem_filter,mem_univ,true_and,rank,orders2]
        by_cases h : i.val < n / 2 <;> simp [h]
      rw [this,Fin.card_filter_val_lt]; omega
    have := loss_le_worst (kind := Function.Injective) hn inj
    rw [two_loss hn inj,count,product _ (Nat.div_le_self n 2)] at this
    refine le_trans (le_of_eq ?_) this
    congr 2
    obtain ⟨k,rfl|rfl⟩ := n.even_or_odd'
    · rw [show 2 * k / 2 = k by omega,show 2 * k - k = k by omega,show (2*k)^2 = 4 * (k*k) by ring]
      omega
    · rw [show (2 * k + 1) / 2 = k by omega,show 2 * k + 1 - k = k + 1 by omega,
        show (2*k+1)^2 = 4 * (k*(k+1)) + 1 by ring]
      omega

/-! ### All electorates -/

theorem two_voters (hm : 2 ≤ m) : worst (m := m) Function.Injective 2 = 1/4 := by
  refine le_antisymm (two_voters_le (by omega)) ?_
  have := worst_mono (n := 2) (by norm_num) hm two_pos
  rw [two_candidates two_pos] at this
  norm_num at this ⊢; linarith

/-- With full rankings the worst loss is the same for every field of three or more. -/
theorem any_field (hm : 3 ≤ m) (hn : 0 < n) :
    worst (m := m) Function.Injective n = worst (m := 3) Function.Injective n := by
  obtain rfl|rfl|rfl|h : n = 1 ∨ n = 2 ∨ n = 4 ∨ (n = 3 ∨ 5 ≤ n) := by omega
  · rw [one_voter (by omega),one_voter (by norm_num)]
  · rw [two_voters (by omega),two_voters (by norm_num)]
  · rw [FourVoters.four_voters hm,FourVoters.four_voters le_rfl]
  · exact same_worst hm h

/-- The worst loss approaches the sharp constant at rate 1/n², in every field. -/
theorem rate {g : ℝ} (hg : Core.Sharp g) (hm : 3 ≤ m) (hn : 0 < n) :
    0 ≤ g - worst (m := m) Function.Injective n ∧
      g - worst (m := m) Function.Injective n ≤ 1 / (n:ℝ)^2 := by
  have : Nonempty (Fin m) := ⟨⟨0,by omega⟩⟩
  constructor
  · have : worst (m := m) Function.Injective n ≤ g := worst_le hn ⟨Fin.val,Fin.val_injective⟩ fun rank inj =>
      loss_le_of_response (equal_lottery hn) (Core.Insert.common rank hg fun i => Or.inl (inj i))
    linarith
  · rw [any_field hm hn]; linarith [rounding hg hn]

#print axioms two_candidates
#print axioms any_field
#print axioms rate
end FourRanks
