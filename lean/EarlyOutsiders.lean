import Average
import FourGuarantee

/-! Ballots that begin with two of three given names, and what they imply for
the payoffs of all other names. A ballot is allowed if it is a full ranking or
reports four places. -/
open Finset
noncomputable section
namespace FourRanks.Solve
open Core.Insert (pos pos_one pos_lt pos_eq Late List3 arrange Ready limit Permitted)
variable {A : Type} [Fintype A] [DecidableEq A] {S : Finset A} {r : A → ℕ} {p q : A → ℝ}

/-- The first name is in S. -/
def Lead (S : Finset A) (r : A → ℕ) : Prop := ∃ i ∈ S, pos r i = 1

/-- The first two names are in S. -/
def Clean (S : Finset A) (r : A → ℕ) : Prop := ∃ i ∈ S, ∃ j ∈ S, pos r i = 1 ∧ pos r j = 2

/-- One for a ballot that starts with an outsider. -/
def outer (S : Finset A) (r : A → ℕ) : ℝ := by classical exact if Lead S r then 0 else 1

/-- One for a ballot with an outsider in the first two places. -/
def early (S : Finset A) (r : A → ℕ) : ℝ := by classical exact if Clean S r then 0 else 1

theorem Clean.lead (h : Clean S r) : Lead S r := by
  obtain ⟨i,hi,_,_,h,_⟩ := h; exact ⟨i,hi,h⟩

theorem early_clean (h : Clean S r) : early S r = 0 := by unfold early; exact if_pos h
theorem early_other (h : ¬ Clean S r) : early S r = 1 := by unfold early; exact if_neg h
theorem outer_lead (h : Lead S r) : outer S r = 0 := by unfold outer; exact if_pos h
theorem outer_other (h : ¬ Lead S r) : outer S r = 1 := by unfold outer; exact if_neg h

theorem outer_range (S : Finset A) (r : A → ℕ) : 0 ≤ outer S r ∧ outer S r ≤ early S r ∧ early S r ≤ 1 := by
  by_cases h : Clean S r
  · rw [early_clean h,outer_lead h.lead]; norm_num
  · rw [early_other h]
    by_cases k : Lead S r
    · rw [outer_lead k]; norm_num
    · rw [outer_other k]; norm_num

/-- Early places are not shared. -/
theorem apart (hr : Late r) {x y : A} (h : pos r x ≤ 4) (e : pos r x = pos r y) : x = y := by
  by_contra n; have := hr x y n e; omega

/-- A clean ballot lists S as i, j, k with i first and j second. -/
theorem Clean.sorted (h : Clean S r) (hr : Late r) (hS : S.card = 3) :
    ∃ i j k, List3 S i j k ∧ pos r i = 1 ∧ pos r j = 2 ∧ 3 ≤ pos r k := by
  obtain ⟨x,hx,y,hy,h₁,h₂⟩ := h
  obtain ⟨i,j,k,l,a,b⟩ := arrange hS (pos r)
  have mem {z} (hz : z ∈ S) : z = i ∨ z = j ∨ z = k := by simpa [l.names] using hz
  have hi : pos r i = 1 := by
    have := pos_one r i
    rcases mem hx with rfl|rfl|rfl <;> omega
  have xi := apart hr (by omega) (h₁.trans hi.symm)
  subst xi
  have ne : y ≠ x := fun e => by rw [e] at h₂; omega
  have hij : pos r x ≠ pos r j := fun e => l.ij (apart hr (by omega) e)
  have hj : pos r j = 2 := by
    rcases mem hy with rfl|rfl|rfl
    · exact absurd rfl ne
    · exact h₂
    · omega
  exact ⟨x,j,k,l,hi,hj,by
    have : pos r j ≠ pos r k := fun e => l.jk (apart hr (by omega) e)
    omega⟩

theorem outside_pos (hr : Late r) {i j x : A} (hx : x ∉ S) (mi : i ∈ S) (mj : j ∈ S)
    (hi : pos r i = 1) (hj : pos r j = 2) : 3 ≤ pos r x := by
  have x1 := pos_one r x
  have xi : pos r x ≠ 1 := fun e => hx (apart hr (by omega) (e.trans hi.symm) ▸ mi)
  have xj : pos r x ≠ 2 := fun e => hx (apart hr (by omega) (e.trans hj.symm) ▸ mj)
  omega

theorem entry_above {x y : A} (h : x = y ∨ pos r y < pos r x) : entry r x y = 0 := by
  unfold entry
  exact if_pos ((mem_top r x y).mpr (h.imp Eq.symm pos_lt.mp))

theorem entry_below {x y : A} (ne : x ≠ y) (h : pos r x ≤ pos r y) :
    entry r x y = 1 / (pos r x : ℝ) := by
  unfold entry
  rw [if_neg]; rfl
  rw [mem_top,not_or]
  exact ⟨ne.symm,not_lt.mpr (not_lt.mp (mt pos_lt.mpr (not_lt.mpr h)))⟩

theorem entry_pos (r : A → ℕ) (x y : A) : entry r x y ≤ 1 / (pos r x : ℝ) := by
  unfold entry; split
  · positivity
  · rfl

/-- Row payoff when the winner is one of three names. -/
theorem row_three {i j k : A} (l : List3 S i j k) (support : ∀ x ∉ S, p x = 0) (K : A → A → ℝ) (x : A) :
    row K x p = p i * K x i + p j * K x j + p k * K x k := by
  rw [row,← sum_subset (subset_univ S) fun y _ hy => by rw [support y hy,zero_mul]]
  exact l.sum fun y => p y * K x y

theorem col_three {i j k : A} (l : List3 S i j k) (support : ∀ x ∉ S, q x = 0) (K : A → A → ℝ) (x : A) :
    col K q x = q i * K i x + q j * K j x + q k * K k x := by
  rw [col,← sum_subset (subset_univ S) fun y _ hy => by rw [support y hy,zero_mul]]
  exact l.sum fun y => q y * K y x

/-- An outside rival gains little, except on ballots with an early outsider. -/
theorem outside_row (hr : Late r) (hS : S.card = 3) (hp : lottery p) (support : ∀ x ∉ S, p x = 0)
    (cap : ∀ x, p x ≤ 73/100) {x : A} (hx : x ∉ S) :
    row (entry r) x p ≤ 73/300 + (1/2 - 73/300) * early S r + 1/2 * outer S r := by
  have most : row (entry r) x p ≤ 1 / (pos r x : ℝ) := by
    refine (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (entry_pos r x y) (hp.1 y)).trans_eq ?_
    rw [← sum_mul,hp.2,one_mul]
  by_cases h : Clean S r
  · obtain ⟨i,j,k,l,hi,hj,_⟩ := h.sorted hr hS
    have far := outside_pos hr hx l.mem.1 l.mem.2.1 hi hj
    rw [early_clean h,outer_lead h.lead,row_three l support,entry_above (Or.inr (by omega)),
      entry_above (Or.inr (by omega))]
    have : (1 : ℝ) / pos r x ≤ 1/3 := by
      apply one_div_le_one_div_of_le (by norm_num)
      exact_mod_cast far
    nlinarith [entry_pos r x k,hp.1 k,cap k,entry_nonneg r x k]
  · rw [early_other h]
    by_cases k : Lead S r
    · obtain ⟨i,hi,hp1⟩ := k
      have x1 := pos_one r x
      have xi : pos r x ≠ 1 := fun e => hx (apart hr (by omega) (e.trans hp1.symm) ▸ hi)
      have : (1 : ℝ) / pos r x ≤ 1/2 := by
        apply one_div_le_one_div_of_le (by norm_num)
        exact_mod_cast (by omega : 2 ≤ pos r x)
      rw [outer_lead ⟨i,hi,hp1⟩]; linarith
    · have : (1 : ℝ) / pos r x ≤ 1 := by
        rw [div_le_one (by exact_mod_cast pos_one r x)]; exact_mod_cast pos_one r x
      rw [outer_other k]; linarith

/-- An outside winner loses much against three rivals of comparable weight. -/
theorem outside_col (hr : Late r) (hS : S.card = 3) (hq : ∀ x, 0 ≤ q x) (support : ∀ x ∉ S, q x = 0)
    (low : ∀ x ∈ S, 11/50 ≤ q x) {x : A} (hx : x ∉ S) :
    33/100 * (1 - early S r) ≤ col (entry r) q x := by
  by_cases h : Clean S r
  · obtain ⟨i,j,k,l,hi,hj,_⟩ := h.sorted hr hS
    have far := outside_pos hr hx l.mem.1 l.mem.2.1 hi hj
    rw [early_clean h,col_three l support,entry_below (x := i) (y := x) (fun e => hx (e ▸ l.mem.1)) (by omega),
      entry_below (x := j) (y := x) (fun e => hx (e ▸ l.mem.2.1)) (by omega),hi,hj]
    have := mul_nonneg (hq k) (entry_nonneg r k x)
    push_cast
    linarith [low i l.mem.1,low j l.mem.2.1]
  · rw [early_other h]
    have : 0 ≤ col (entry r) q x := sum_nonneg fun y _ => mul_nonneg (hq y) (entry_nonneg r y x)
    linarith

/-- A name in S that is not among the first two of a clean ballot pays nothing. -/
theorem third_row (hr : Late r) (hS : S.card = 3) (hp : lottery p) (support : ∀ x ∉ S, p x = 0)
    {x : A} (hx : x ∈ S) :
    row (entry r) x p ≤ (if pos r x ≤ 2 then 1 else 0) + early S r := by
  have most : row (entry r) x p ≤ 1 :=
    (sum_le_sum fun y _ => mul_le_of_le_one_right (hp.1 y) (entry_le r x y)).trans_eq hp.2
  have e0 := (outer_range S r).1.trans (outer_range S r).2.1
  split
  · linarith
  · next far =>
    by_cases h : Clean S r
    · obtain ⟨i,j,k,l,hi,hj,_⟩ := h.sorted hr hS
      have : x = k := by
        have : x = i ∨ x = j ∨ x = k := by simpa [l.names] using hx
        rcases this with rfl|rfl|rfl
        · omega
        · omega
        · rfl
      subst this
      rw [row_three l support,entry_above (Or.inr (by omega)),entry_above (Or.inr (by omega)),
        entry_above (Or.inl rfl),early_clean h]
      linarith
    · rw [early_other h]; linarith

/-- An outsider among the first two places makes the ballot count as early. -/
theorem outside_early (hr : Late r) (hS : S.card = 3) {x : A} (hx : x ∉ S) :
    (if pos r x ≤ 2 then (1 : ℝ) else 0) ≤ early S r := by
  split
  · next near =>
    have n : ¬ Clean S r := fun h => by
      obtain ⟨i,j,_,l,hi,hj,_⟩ := h.sorted hr hS
      have := outside_pos hr hx l.mem.1 l.mem.2.1 hi hj
      omega
    rw [early_other n]
  · exact (outer_range S r).1.trans (outer_range S r).2.1

variable {g : ℝ}

/-- The second response saves a fixed amount on every ballot with an early outsider. -/
theorem saving (hg : Core.Sharp g) (hS : S.card = 3)
    (h : ∀ i j k, List3 S i j k → pos r i ≤ pos r j → pos r j ≤ pos r k →
      form (entry r) q p ≤ limit (pos r i) (pos r j) (pos r k) g) :
    form (entry r) q p ≤ g - (g - 274/1000) * early S r := by
  obtain ⟨i,j,k,l,a,b⟩ := arrange hS (pos r)
  have key := h i j k l a b
  have hg := hg.low
  by_cases c : Clean S r
  · rw [early_clean c]
    refine key.trans ((Core.Insert.limit_le _ _ _ ‹_›).trans (by linarith))
  · rw [early_other c]
    refine key.trans ?_
    unfold limit
    rw [if_neg fun e => c ⟨i,l.mem.1,j,l.mem.2.1,e⟩]
    split_ifs <;> linarith

/-- For full rankings the saving is larger. -/
theorem saving_full (inj : Function.Injective r) (hg : Core.Sharp g) (hS : S.card = 3)
    (h : ∀ i j k, List3 S i j k → pos r i ≤ pos r j → pos r j ≤ pos r k →
      form (entry r) q p ≤ limit (pos r i) (pos r j) (pos r k) g) :
    form (entry r) q p ≤ g - (g - 267/1000) * early S r - 23/1000 * outer S r := by
  obtain ⟨i,j,k,l,a,b⟩ := arrange hS (pos r)
  have key := h i j k l a b
  have low := hg.low
  by_cases c : Clean S r
  · rw [early_clean c,outer_lead c.lead]
    refine key.trans ((Core.Insert.limit_le _ _ _ hg).trans (by linarith))
  · rw [early_other c]
    refine key.trans ?_
    unfold limit
    rw [if_neg fun e => c ⟨i,l.mem.1,j,l.mem.2.1,e⟩,if_neg]
    · split
      · next e => rw [outer_lead ⟨i,l.mem.1,e⟩]; linarith
      · next e =>
        have := (outer_range S r).2.1.trans (outer_range S r).2.2
        linarith
    · rintro (e|e)
      · exact l.ij (inj (pos_eq.mp e))
      · exact l.jk (inj (pos_eq.mp e))

/-- A strict ballot on m names uses the places 1 to m. -/
theorem places {m : ℕ} {r : Fin m → ℕ} (inj : Function.Injective r) : univ.image (pos r) = Icc 1 m := by
  refine eq_of_subset_of_card_le (fun k hk => ?_) ?_
  · obtain ⟨x,_,rfl⟩ := mem_image.mp hk
    have := card_le_univ (top r x)
    rw [Fintype.card_fin] at this
    exact mem_Icc.mpr ⟨pos_one r x,this⟩
  · rw [card_image_of_injective _ fun a b h => inj (pos_eq.mp h)]; simp

theorem place_exists {m k : ℕ} {r : Fin m → ℕ} (inj : Function.Injective r) (h₁ : 1 ≤ k) (h₂ : k ≤ m) :
    ∃ x, pos r x = k := by
  obtain ⟨x,_,h⟩ := mem_image.mp (places inj ▸ mem_Icc.mpr ⟨h₁,h₂⟩ : k ∈ univ.image (pos r))
  exact ⟨x,h⟩

#print axioms outside_row
#print axioms saving_full
end FourRanks.Solve
