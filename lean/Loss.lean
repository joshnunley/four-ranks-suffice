import FrontThree
import LongBallots

/-! The optimal loss of one observed profile, defined from utilities, and
the largest optimal loss at a fixed number of voters. The first is the value
of the regret matrix. The second is attained by an actual electorate. -/
open Finset
noncomputable section
namespace FourRanks
open Core.Insert (Bounds bounds_iff)

section Game
variable {A : Type} [Fintype A] {K : A → A → ℝ} {p q : A → ℝ} {b : ℝ}

/-- Payoff of the rival lottery q when candidate j wins. -/
def col (K : A → A → ℝ) (q : A → ℝ) (j : A) : ℝ := ∑ a, q a * K a j

theorem by_cols (K : A → A → ℝ) (q p : A → ℝ) : form K q p = ∑ j, p j * col K q j := by
  simp only [form,col,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem form_le (hq : lottery q) (h : ∀ a, row K a p ≤ b) : form K q p ≤ b := by
  rw [by_rows]
  calc
    _ ≤ ∑ a, q a * b := sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (hq.1 a)
    _ = b := by rw [← sum_mul,hq.2,one_mul]

theorem le_form (hp : lottery p) (h : ∀ j, b ≤ col K q j) : b ≤ form K q p := by
  rw [by_cols]
  calc
    b = ∑ j, p j * b := by rw [← sum_mul,hp.2,one_mul]
    _ ≤ _ := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (hp.1 j)

/-- The value of a finite matrix game for the player who picks columns. -/
def gameValue (K : A → A → ℝ) : ℝ := sInf {b | ∃ p, lottery p ∧ ∀ a, row K a p ≤ b}

theorem saddle [Nonempty A] (K : A → A → ℝ) : ∃ p q, lottery p ∧ lottery q ∧
    (∀ a, row K a p ≤ gameValue K) ∧ ∀ j, gameValue K ≤ col K q j := by
  classical
  obtain ⟨p,q,hp,hq,h₁,h₂⟩ := finite_game K
  have hr (a) : row K a p ≤ form K q p := by rw [← pure_row]; exact h₁ _ (point_ok a)
  have hc (j) : form K q p ≤ col K q j := by
    refine (h₂ _ (point_ok j)).trans_eq ?_
    simp [by_cols]
  have e : gameValue K = form K q p :=
    IsLeast.csInf_eq ⟨⟨p,hp,hr⟩,fun b ⟨p',hp',h⟩ => (h₂ p' hp').trans (form_le hq h)⟩
  exact ⟨p,q,hp,hq,fun a => (hr a).trans_eq e.symm,fun j => e.trans_le (hc j)⟩

theorem le_value [Nonempty A] (hq : lottery q) (h : ∀ j, b ≤ col K q j) : b ≤ gameValue K := by
  obtain ⟨p,_,hp,_,hr,_⟩ := saddle K
  exact (le_form hp h).trans (form_le hq hr)

theorem value_le [Nonempty A] (hp : lottery p) (h : ∀ a, row K a p ≤ b) : gameValue K ≤ b := by
  obtain ⟨_,q,_,hq,_,hc⟩ := saddle K
  exact (le_form hp hc).trans (form_le hq h)

theorem value_iff [Nonempty A] : gameValue K ≤ b ↔ ∃ p, lottery p ∧ ∀ a, row K a p ≤ b := by
  refine ⟨fun h => ?_,fun ⟨_,hp,h⟩ => value_le hp h⟩
  obtain ⟨p,_,hp,_,hr,_⟩ := saddle K
  exact ⟨p,hp,fun a => (hr a).trans h⟩

end Game

section Profile
variable {A V : Type} [Fintype A] [DecidableEq A] [Fintype V]
  {rank : V → A → ℕ} {v : V → ℝ} {b : ℝ}

/-- Smallest loss a winner lottery can guarantee on the observed ballots.
Utilities are nonnegative, sum to at most one and respect each ballot. -/
def loss (rank : V → A → ℕ) (v : V → ℝ) : ℝ :=
  sInf {b | ∃ p, lottery p ∧ Bounds rank v p b false}

/-- The same quantity when every voter's utilities must sum to one. -/
def exactLoss (rank : V → A → ℕ) (v : V → ℝ) : ℝ :=
  sInf {b | ∃ p, lottery p ∧ Bounds rank v p b true}

theorem loss_value (hv : lottery v) : loss rank v = gameValue (matrix rank v) := by
  unfold loss gameValue
  congr 1; ext b
  exact exists_congr fun p => and_congr_right fun hp => bounds_iff rank v p b false hv hp

theorem exactLoss_eq (hv : lottery v) : exactLoss rank v = loss rank v := by
  unfold loss exactLoss
  congr 1; ext b
  exact exists_congr fun p => and_congr_right fun hp =>
    (bounds_iff rank v p b true hv hp).trans (bounds_iff rank v p b false hv hp).symm

theorem loss_iff [Nonempty A] (hv : lottery v) (exactSum : Bool) :
    loss rank v ≤ b ↔ ∃ p, lottery p ∧ Bounds rank v p b exactSum := by
  rw [loss_value hv,value_iff]
  exact exists_congr fun p => and_congr_right fun hp => (bounds_iff rank v p b exactSum hv hp).symm

theorem entry_congr {r s : A → ℕ} (h : ∀ i j, r i < r j ↔ s i < s j) : entry r = entry s := by
  funext i j
  have e : top r i = top s i := by ext k; simp only [mem_top,h]
  simp only [entry,e]

theorem loss_congr {r s : V → A → ℕ} (hv : lottery v)
    (h : ∀ i a b, r i a < r i b ↔ s i a < s i b) : loss r v = loss s v := by
  rw [loss_value hv,loss_value hv]
  congr 1; funext a b
  simp only [matrix,entry_congr (h _)]

end Profile

/-- Every one of the n voters has the same weight. -/
def equal (n : ℕ) (_ : Fin n) : ℝ := 1 / (n : ℝ)

theorem equal_lottery {n : ℕ} (h : 0 < n) : lottery (equal n) := by
  refine ⟨fun _ => by unfold equal; positivity,?_⟩
  have : (n : ℝ) ≠ 0 := by positivity
  simp [equal,this]

/-- Optimal losses of the electorates with n equally weighted voters. -/
def losses {m : ℕ} (kind : (Fin m → ℕ) → Prop) (n : ℕ) : Set ℝ :=
  {x | ∃ rank : Fin n → Fin m → ℕ, (∀ i, kind (rank i)) ∧ loss rank (equal n) = x}

/-- The paper's R(n,m). Take kind to be Function.Injective for full rankings
and Prefix s for ballots that report s places. -/
def worst {m : ℕ} (kind : (Fin m → ℕ) → Prop) (n : ℕ) : ℝ := sSup (losses kind n)

variable {m n : ℕ} {kind : (Fin m → ℕ) → Prop} {b : ℝ}

theorem losses_finite (hn : 0 < n) : (losses kind n).Finite := by
  classical
  let sig (r : Fin n → Fin m → ℕ) : Fin n → Fin m → Fin m → Bool := fun i a b => r i a < r i b
  refine (Set.finite_range fun s => if h : ∃ r, sig r = s then
    loss h.choose (equal n) else 0).subset ?_
  rintro _ ⟨r,_,rfl⟩
  refine ⟨sig r,?_⟩
  have h : ∃ r', sig r' = sig r := ⟨r,rfl⟩
  dsimp only
  rw [dif_pos h]
  refine loss_congr (equal_lottery hn) fun i a b => ?_
  simpa [sig] using congrFun (congrFun (congrFun h.choose_spec i) a) b

/-- The largest loss is attained, so the supremum is a maximum. -/
theorem worst_attained (hn : 0 < n) (hk : ∃ r, kind r) : IsGreatest (losses kind n) (worst kind n) := by
  obtain ⟨r,hr⟩ := hk
  have ne : (losses kind n).Nonempty := ⟨_,fun _ => r,fun _ => hr,rfl⟩
  exact ⟨ne.csSup_mem (losses_finite hn),fun _ hx => le_csSup (losses_finite hn).bddAbove hx⟩

theorem loss_le_worst (hn : 0 < n) {rank : Fin n → Fin m → ℕ} (h : ∀ i, kind (rank i)) :
    loss rank (equal n) ≤ worst kind n :=
  le_csSup (losses_finite hn).bddAbove ⟨rank,h,rfl⟩

theorem worst_le (hn : 0 < n) (hk : ∃ r, kind r)
    (h : ∀ rank : Fin n → Fin m → ℕ, (∀ i, kind (rank i)) → loss rank (equal n) ≤ b) :
    worst kind n ≤ b := by
  obtain ⟨⟨rank,hr,e⟩,_⟩ := worst_attained hn hk
  exact e ▸ h rank hr

#print axioms saddle
#print axioms loss_iff
#print axioms exactLoss_eq
#print axioms worst_attained
end FourRanks
