import Restrict
import Voters

/-! Three candidates and n voters. A profile is given by the numbers of ballots
of the six orders. The counts refer to ACB, BCA, CBA, ABC, BAC and CAB, which is
the order used by the published file Orders.lean. -/
open Finset
noncomputable section
namespace FourRanks
open Core (orders)
open Core.Insert (pos pos_one pos_lt pos_eq)

/-- Twice the regret matrix times the number of voters. -/
def tally (c : Fin 6 → ℕ) (a b : Fin 3) : ℕ :=
  match a.val, b.val with
  | 0, 1 => 2 * (c 0 + c 3) + c 5
  | 0, 2 => 2 * (c 0 + c 3) + c 4
  | 1, 0 => 2 * (c 1 + c 4) + c 2
  | 1, 2 => 2 * (c 1 + c 4) + c 3
  | 2, 0 => 2 * (c 2 + c 5) + c 1
  | 2, 1 => 2 * (c 2 + c 5) + c 0
  | _, _ => 0

/-- Number of voters. -/
def voters3 (c : Fin 6 → ℕ) : ℕ := ∑ j, c j

theorem volume_eq (c : Fin 6 → ℕ) : volume c = voters3 c := by simp [volume,voters3]

theorem tally_matrix (c : Fin 6 → ℕ) (a b : Fin 3) :
    matrix orders (shares c) a b = tally c a b / (2 * voters3 c) := by
  have e (i : Fin 6) (a b : Fin 3) : entry (orders i) a b =
      if orders i b ≤ orders i a then 0 else 1 / (orders i a : ℝ) := by
    simp only [entry,Core.at_or_above,Core.top_counts]
  simp only [matrix,e,shares,volume_eq]
  fin_cases a <;> fin_cases b <;>
    simp [Fin.sum_univ_succ,orders,Core.vec,Core.vec6,tally] <;> ring

/-- A rival lottery bounds the loss from below. The weights need not be normalized. -/
theorem counts_lower {c : Fin 6 → ℕ} (hn : 0 < voters3 c) {y : Fin 3 → ℝ} (hy : ∀ a, 0 ≤ y a)
    (pos : 0 < ∑ a, y a) {L : ℝ} (h : ∀ b, L * (2 * voters3 c * ∑ a, y a) ≤ ∑ a, y a * tally c a b) :
    L ≤ loss orders (shares c) := by
  have hv : 0 < volume c := by rw [volume_eq]; exact_mod_cast hn
  have n0 : (0 : ℝ) < voters3 c := by exact_mod_cast hn
  rw [loss_value (whole_lottery c hv)]
  refine le_value (q := fun a => y a / ∑ a, y a) ⟨fun a => div_nonneg (hy a) pos.le,by
    rw [← sum_div,div_self pos.ne']⟩ fun b => ?_
  have : col (matrix orders (shares c)) (fun a => y a / ∑ a, y a) b =
      (∑ a, y a * tally c a b) / (2 * voters3 c * ∑ a, y a) := by
    rw [col,sum_div]
    refine sum_congr rfl fun a _ => ?_
    rw [tally_matrix]; field_simp
  rw [this,le_div_iff₀ (by positivity)]
  exact h b

/-- A winner lottery bounds the loss from above. -/
theorem counts_upper {c : Fin 6 → ℕ} (hn : 0 < voters3 c) {y : Fin 3 → ℝ} (hy : ∀ a, 0 ≤ y a)
    (pos : 0 < ∑ a, y a) {L : ℝ} (h : ∀ a, ∑ b, y b * tally c a b ≤ L * (2 * voters3 c * ∑ a, y a)) :
    loss orders (shares c) ≤ L := by
  have hv : 0 < volume c := by rw [volume_eq]; exact_mod_cast hn
  have n0 : (0 : ℝ) < voters3 c := by exact_mod_cast hn
  rw [loss_value (whole_lottery c hv)]
  refine value_le (p := fun a => y a / ∑ a, y a) ⟨fun a => div_nonneg (hy a) pos.le,by
    rw [← sum_div,div_self pos.ne']⟩ fun a => ?_
  have : row (matrix orders (shares c)) a (fun a => y a / ∑ a, y a) =
      (∑ b, y b * tally c a b) / (2 * voters3 c * ∑ a, y a) := by
    rw [row,sum_div]
    refine sum_congr rfl fun b _ => ?_
    rw [tally_matrix]; field_simp
  rw [this,div_le_iff₀ (by positivity)]
  exact h a

/-- Every strict ballot on three names is one of the six orders. -/
theorem order_of {r : Fin 3 → ℕ} (hr : Function.Injective r) :
    ∃ j, ∀ a b, r a < r b ↔ orders j a < orders j b := by
  obtain ⟨j,hj⟩ := Core.complete_orders (pos r) (fun i => ⟨pos_one r i,by
    have := card_le_univ (top r i); rwa [Fintype.card_fin] at this⟩) fun a b h => hr (pos_eq.mp h)
  exact ⟨j,fun a b => by rw [← hj]; exact pos_lt.symm⟩

/-- Every electorate of n voters is described by counts. -/
theorem counts_exist {n : ℕ} (hn : 0 < n) {rank : Fin n → Fin 3 → ℕ} (h : ∀ i, Function.Injective (rank i)) :
    ∃ c : Fin 6 → ℕ, voters3 c = n ∧ loss rank (equal n) = loss orders (shares c) := by
  choose kind hk using fun i => order_of (h i)
  let c (j : Fin 6) : ℕ := (univ.filter fun i => kind i = j).card
  have total : voters3 c = n := by
    have := card_eq_sum_card_fiberwise (f := kind) (s := univ) (t := univ) fun _ _ => mem_univ _
    rw [card_univ,Fintype.card_fin] at this
    exact this.symm
  refine ⟨c,total,?_⟩
  have hv : 0 < volume c := by rw [volume_eq,total]; exact_mod_cast hn
  rw [loss_congr (s := fun i => orders (kind i)) (equal_lottery hn) hk,loss_value (equal_lottery hn),
    loss_value (whole_lottery c hv)]
  congr 1; funext a b
  simp only [matrix,equal,shares,volume_eq,total]
  rw [← sum_fiberwise univ kind]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2],sum_const,nsmul_eq_mul]
  ring

/-- Every count vector comes from an electorate. -/
theorem counts_real (c : Fin 6 → ℕ) (hn : 0 < voters3 c) :
    ∃ rank : Fin (voters3 c) → Fin 3 → ℕ, (∀ i, Function.Injective (rank i)) ∧
      loss rank (equal (voters3 c)) = loss orders (shares c) := by
  have hc : Fintype.card (Core.Insert.Copies c) = voters3 c := by
    simp [Core.Insert.Copies,voters3,Fintype.card_sigma]
  have hv : 0 < volume c := by rw [volume_eq]; exact_mod_cast hn
  rw [← hc] at hn ⊢
  refine ⟨orders ∘ Core.Insert.label c,fun i a b k => (Core.strict_orders _).2 a b k,?_⟩
  rw [loss_value (equal_lottery hn),loss_value (whole_lottery c hv)]
  congr 1; funext a b
  exact Core.Insert.copies_sum c fun j => entry (orders j) a b

/-- The worst loss with three candidates is a maximum over count vectors. -/
theorem worst_counts {n : ℕ} (hn : 0 < n) :
    IsGreatest {x | ∃ c : Fin 6 → ℕ, voters3 c = n ∧ loss orders (shares c) = x}
      (worst (m := 3) Function.Injective n) := by
  obtain ⟨⟨rank,inj,e⟩,le⟩ := worst_attained (m := 3) hn ⟨Fin.val,Fin.val_injective⟩
  refine ⟨?_,?_⟩
  · obtain ⟨c,hc,h⟩ := counts_exist hn inj
    exact ⟨c,hc,h ▸ e⟩
  · rintro _ ⟨c,rfl,rfl⟩
    obtain ⟨rank,inj,e⟩ := counts_real c hn
    exact le ⟨rank,inj,e⟩

/-- The paper's three families show a loss of at least 18/65. -/
theorem three_large {n : ℕ} (hn : n = 3 ∨ 5 ≤ n) : 18/65 ≤ worst (m := 3) Function.Injective n := by
  have key (c : Fin 6 → ℕ) (hc : voters3 c = n) (y : Fin 3 → ℝ) (hy : ∀ a, 0 < y a)
      (h : ∀ b, 18/65 * (2 * voters3 c * ∑ a, y a) ≤ ∑ a, y a * tally c a b) :
      18/65 ≤ worst (m := 3) Function.Injective n :=
    (counts_lower (by omega) (fun a => (hy a).le) (sum_pos (fun a _ => hy a) univ_nonempty) h).trans
      ((worst_counts (by omega)).2 ⟨c,hc,rfl⟩)
  obtain ⟨t,rfl|rfl|rfl⟩ : ∃ t, n = 3 * (t + 1) ∨ n = 5 + 3 * t ∨ n = 7 + 3 * t := by
    rcases (by omega : n % 3 = 0 ∨ n % 3 = 2 ∨ n % 3 = 1) with h|h|h
    · exact ⟨n / 3 - 1,by omega⟩
    · exact ⟨(n - 5) / 3,by omega⟩
    · exact ⟨(n - 7) / 3,by omega⟩
  · refine key (Core.vec6 0 (t+1) 0 (t+1) 0 (t+1)) (by simp [voters3,Fin.sum_univ_succ,Core.vec6]; ring)
      (fun _ => 1) (fun _ => one_pos) fun b => ?_
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    fin_cases b <;> simp [voters3,Fin.sum_univ_succ,Core.vec6,tally] <;> linarith
  · have t0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    refine key (Core.vec6 0 t 2 (2+t) 1 t) (by simp [voters3,Fin.sum_univ_succ,Core.vec6]; ring)
      (Core.vec (7*t^2+20*t+16) (7*t^2+19*t+16) (7*t^2+22*t+20))
      (fun a => by fin_cases a <;> simp [Core.vec] <;> positivity) fun b => ?_
    have t1 := mul_nonneg t0 t0
    have t2 := mul_nonneg t1 t0
    fin_cases b <;> simp [voters3,Fin.sum_univ_succ,Core.vec6,Core.vec,tally] <;> nlinarith
  · have t0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    refine key (Core.vec6 1 (2+t) 2 (2+t) 0 t) (by simp [voters3,Fin.sum_univ_succ,Core.vec6]; ring)
      (Core.vec (7*t^2+31*t+36) (7*t^2+28*t+30) (7*t^2+30*t+36))
      (fun a => by fin_cases a <;> simp [Core.vec] <;> positivity) fun b => ?_
    have t1 := mul_nonneg t0 t0
    have t2 := mul_nonneg t1 t0
    fin_cases b <;> simp [voters3,Fin.sum_univ_succ,Core.vec6,Core.vec,tally] <;> nlinarith

/-- For three voters and for five or more, the number of candidates does not matter. -/
theorem same_worst {m n : ℕ} (hm : 3 ≤ m) (hn : n = 3 ∨ 5 ≤ n) :
    worst (m := m) Function.Injective n = worst (m := 3) Function.Injective n :=
  worst_three hm (by omega) (three_large hn)

#print axioms worst_counts
#print axioms same_worst
end FourRanks
