import FourGuarantee
import ThreeNames

/-! Extra candidates can be appended without improving the attainable
guarantee. This direction preserves every integer count and also applies
under exact unit sums. -/
noncomputable section
namespace FourRanks.Core.Insert
open Finset

variable {A V : Type} [Fintype A] [DecidableEq A]

def collect (f : A → Fin 3) (p : A → ℝ) (j : Fin 3) :=
  ∑ x, if f x = j then p x else 0

omit [DecidableEq A] in
theorem collect_sum (f : A → Fin 3) (p : A → ℝ) (z : Fin 3 → ℝ) :
    ∑ j, collect f p j * z j = ∑ x, p x * z (f x) := by
  simp only [collect,sum_mul]
  rw [sum_comm]
  simp [ite_mul]

omit [DecidableEq A] in
theorem collect_ok (f : A → Fin 3) {p : A → ℝ} (hp : lottery p) : lottery (collect f p) := by
  refine ⟨fun j => sum_nonneg (fun x _ => ?_), ?_⟩
  · split
    · exact hp.1 x
    · exact le_rfl
  · simpa only [mul_one,hp.2] using collect_sum f p (fun _ => 1)

structure Front (e : Fin 3 ↪ A) (r : A → ℕ) (i : Fin 6) : Prop where
  on : ∀ j, r (e j) = orders i j
  off : ∀ x, (∀ j, e j ≠ x) → 3 < r x

variable {e : Fin 3 ↪ A} {r : A → ℕ} {i : Fin 6}

omit [Fintype A] [DecidableEq A] in
theorem Front.earlier (h : Front e r i) (a : Fin 3) {x : A} (hx : ∀ j, e j ≠ x) :
    r (e a) < r x := by
  rw [h.on]
  exact lt_of_le_of_lt ((strict_orders i).1 a).2 (h.off x hx)

theorem Front.same (h : Front e r i) (a j : Fin 3) :
    e j ∈ top r (e a) ↔ j ∈ top (orders i) a := by
  simp only [mem_top,e.injective.eq_iff,h.on]

theorem Front.map (h : Front e r i) (a : Fin 3) :
    top r (e a) = (top (orders i) a).map e := by
  ext x
  by_cases hx : ∃ j, e j = x
  · obtain ⟨j,rfl⟩ := hx
    rw [h.same,mem_map']
  · rw [not_exists] at hx
    have hh := h.earlier a hx
    simp only [mem_top,mem_map]
    exact iff_of_false (fun t => t.elim (hx a ∘ Eq.symm) (not_lt_of_ge hh.le))
      (fun ⟨j,_,hj⟩ => hx j hj)

theorem Front.price (h : Front e r i) (a : Fin 3) (x : A) :
    entry (orders i) a (Function.invFun e x) ≤ entry r (e a) x := by
  unfold entry
  have ht : (top r (e a)).card = (top (orders i) a).card := by rw [h.map,card_map]
  rw [ht]
  by_cases hx : ∃ j, e j = x
  · obtain ⟨j,rfl⟩ := hx
    simp only [Function.leftInverse_invFun e.injective j,h.same,le_refl]
  · rw [not_exists] at hx
    have hn : x ∉ top r (e a) := fun t =>
      ((mem_top _ _ _).mp t).elim (hx a ∘ Eq.symm) (not_lt_of_ge (h.earlier a hx).le)
    simp only [hn, ↓reduceIte]
    split
    · positivity
    · exact le_rfl

theorem Front.row (h : Front e r i) (a : Fin 3) {p : A → ℝ} (hp : lottery p) :
    FourRanks.row (entry (orders i)) a (collect (Function.invFun e) p) ≤
      FourRanks.row (entry r) (e a) p := by
  unfold FourRanks.row
  rw [collect_sum]
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h.price a x) (hp.1 x)

variable [Fintype V] (rank : V → A → ℕ) (v : V → ℝ) (p : A → ℝ) (b : ℝ)

/-- Restrict the adversary to exact unit sums when exactSum is true. -/
def Bounds (exactSum : Bool) : Prop :=
  ∀ a u, (∀ i, admissible (rank i) (u i)) →
    (exactSum = true → ∀ i, ∑ x, u i x = 1) → regret v p u a ≤ b

theorem level_unit (r : A → ℕ) (a : A) : ∑ x, level r a x = 1 := by
  unfold level
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one_div,
    div_self (FourRanks.card_pos r a).ne']

theorem bounds_iff (exactSum : Bool) (hv : lottery v) (hp : lottery p) :
    Bounds rank v p b exactSum ↔ ∀ a, row (matrix rank v) a p ≤ b := by
  constructor
  · intro h a
    rw [← regret_eq rank v hp]
    exact h a _ (fun i => level_ok (rank i) a) (fun _ i => level_unit (rank i) a)
  · intro h a u hu _
    exact (regret_le rank v hp hv u hu a).trans (h a)

theorem transfer {rank : Fin 6 → A → ℕ} (he : ∀ i, Front e (rank i) i)
    {v : Fin 6 → ℝ} (hv : lottery v) {p : A → ℝ} (hp : lottery p) (a : Fin 3) :
    row (matrix orders v) a (collect (Function.invFun e) p) ≤
      row (matrix rank v) (e a) p := by
  rw [row_average,row_average]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ((he i).row a hp) (hv.1 i)

theorem same_counts {rank : Fin 6 → A → ℕ} (he : ∀ i, Front e (rank i) i)
    (exactSum : Bool) (k : Fin 6 → ℕ) (hk : 0 < volume k) {p : A → ℝ} (hp : lottery p)
    (h : Bounds rank (shares k) p b exactSum) :
    ∃ p', lottery p' ∧ ∀ a u, (∀ i, admissible (orders i) (u i)) →
      regret (shares k) p' u a ≤ b := by
  have hv := whole_lottery k hk
  refine ⟨_,collect_ok (Function.invFun e) hp,fun a u hu => ?_⟩
  exact (regret_le orders _ (collect_ok _ hp) hv u hu a).trans
    ((transfer he hv hp a).trans ((bounds_iff _ _ _ _ _ hv hp).mp h (e a)))

#print axioms Front.price
#print axioms bounds_iff
#print axioms same_counts
end FourRanks.Core.Insert
