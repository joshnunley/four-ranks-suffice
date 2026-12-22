import SmallRounding

/-! Ballots that start with two of three given names. The first two places
determine all entries among the three names. -/
open Finset
noncomputable section
namespace FourRanks.Solve
open Core.Insert (pos pos_one pos_lt pos_eq Late List3 arrange Permitted Prefix)
variable {A V : Type} [Fintype A] [DecidableEq A] [Fintype V] {rank rank' : V → A → ℕ} {v : V → ℝ}
  {S : Finset A} {r r' : A → ℕ} {e : Fin 3 ↪ A} {h g : ℝ}

theorem pos_congr (h : ∀ a b, r a < r b ↔ r' a < r' b) (x : A) : pos r x = pos r' x := by
  unfold pos; congr 1; ext y; simp only [mem_top,h]

/-- The entries among the three names, when a ballot starts with two of them. -/
theorem Clean.entries (hr : Late r) (hS : S.card = 3) {i j : A} (hi : i ∈ S) (hj : j ∈ S)
    (h₁ : pos r i = 1) (h₂ : pos r j = 2) {x y : A} (hx : x ∈ S) (hy : y ∈ S) :
    entry r x y = if x = y then 0 else if x = i then 1 else if x = j then (if y = i then 0 else 1/2) else 0 := by
  have at1 {z} : pos r z = 1 ↔ z = i :=
    ⟨fun e => apart hr (by omega) (e.trans h₁.symm),fun e => e ▸ h₁⟩
  have at2 {z} : pos r z = 2 ↔ z = j :=
    ⟨fun e => apart hr (by omega) (e.trans h₂.symm),fun e => e ▸ h₂⟩
  have low (z) := pos_one r z
  by_cases xy : x = y
  · rw [if_pos xy,entry_above (Or.inl xy)]
  rw [if_neg xy]
  by_cases xi : x = i
  · rw [if_pos xi,entry_below xy (by rw [xi,h₁]; exact low y),xi,h₁]; norm_num
  rw [if_neg xi]
  by_cases xj : x = j
  · rw [if_pos xj]
    by_cases yi : y = i
    · rw [if_pos yi,entry_above (Or.inr (by rw [yi,xj,h₁,h₂]; norm_num))]
    · rw [if_neg yi,entry_below xy ?_,xj,h₂]; · norm_num
      have := low y; have := mt at1.mp yi
      rw [xj,h₂]; omega
  rw [if_neg xj]
  -- x is the third name, and y is one of the two before it
  have yp : pos r y ≤ 2 := by
    by_contra! far
    have ji : j ≠ i := fun e => by rw [e] at h₂; omega
    have yi : y ≠ i := fun e => by rw [e] at far; omega
    have yj : y ≠ j := fun e => by rw [e] at far; omega
    have four : ({x,y,i,j} : Finset A).card = 4 := by
      rw [card_insert_of_notMem (by simp [xy,xi,xj]),card_insert_of_notMem (by simp [yi,yj]),
        card_pair ji.symm]
    have := card_le_card (show ({x,y,i,j} : Finset A) ⊆ S by
      intro z hz; simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl|rfl|rfl <;> assumption)
    omega
  have := low x; have := mt at1.mp xi; have := mt at2.mp xj
  exact entry_above (Or.inr (by omega))

/-- Two ballots that start with the same two of the three names have the same entries. -/
theorem Clean.same (hr : Late r) (hr' : Late r') (c : Clean (univ.map e) r)
    (k : ∀ x, pos r x ≤ 2 → pos r' x = pos r x) (a b : Fin 3) :
    entry r (e a) (e b) = entry r' (e a) (e b) := by
  obtain ⟨i,hi,j,hj,h₁,h₂⟩ := c
  have size : (univ.map e).card = 3 := by simp
  have m (a) := mem_map_of_mem e (mem_univ a)
  rw [Clean.entries hr size hi hj h₁ h₂ (m a) (m b),
    Clean.entries hr' size hi hj ((k i (by omega)).trans h₁) ((k j (by omega)).trans h₂) (m a) (m b)]

/-- Closing the gaps left by the other names does not move the first two places. -/
theorem Clean.project (hr : Late r) (c : Clean (univ.map e) r) :
    Clean univ (r ∘ e) ∧ ∀ a b, entry r (e a) (e b) = entry (r ∘ e) a b := by
  obtain ⟨i,hi,j,hj,h₁,h₂⟩ := c
  obtain ⟨a₁,_,rfl⟩ := mem_map.mp hi
  obtain ⟨a₂,_,rfl⟩ := mem_map.mp hj
  have le (a) : pos (r ∘ e) a ≤ pos r (e a) := by
    unfold pos; rw [← card_map e]; exact card_le_card (top_restrict e r a)
  have one : pos (r ∘ e) a₁ = 1 := le_antisymm ((le a₁).trans h₁.le) (pos_one _ _)
  have lt : pos (r ∘ e) a₁ < pos (r ∘ e) a₂ := pos_lt.mpr (pos_lt.mp (by omega) : r (e a₁) < r (e a₂))
  have two : pos (r ∘ e) a₂ = 2 := by have := le a₂; omega
  -- the third name comes later than both
  have third (a) (n₁ : a ≠ a₁) (n₂ : a ≠ a₂) : r (e a₂) < r (e a) := by
    apply pos_lt.mp
    have := pos_one r (e a)
    have : pos r (e a) ≠ 1 := fun k => n₁ (e.injective (apart hr (by omega) (k.trans h₁.symm)))
    have : pos r (e a) ≠ 2 := fun k => n₂ (e.injective (apart hr (by omega) (k.trans h₂.symm)))
    omega
  have ne : a₁ ≠ a₂ := fun k => by rw [k] at lt; exact lt_irrefl _ lt
  have late : Late (r ∘ e) := fun a b nab k => by
    exfalso
    have k : r (e a) = r (e b) := (pos_eq (r := r ∘ e)).mp k
    have l := pos_lt.mp lt
    have l : r (e a₁) < r (e a₂) := l
    by_cases p : a = a₁
    · by_cases q : b = a₂
      · rw [p,q] at k; omega
      · have := third b (fun z => nab (p.trans z.symm)) q; rw [p] at k; omega
    · by_cases q : a = a₂
      · by_cases z : b = a₁
        · rw [q,z] at k; omega
        · have := third b z fun z => nab (q.trans z.symm); rw [q] at k; omega
      · have x := third a p q
        by_cases z : b = a₁
        · rw [z] at k; omega
        · by_cases z' : b = a₂
          · rw [z'] at k; omega
          · revert nab ne p q z z'; clear * -; decide +revert
  refine ⟨⟨a₁,mem_univ _,a₂,mem_univ _,one,two⟩,fun a b => ?_⟩
  have m (a) := mem_map_of_mem e (mem_univ a)
  rw [Clean.entries hr (by simp) hi hj h₁ h₂ (m a) (m b),
    Clean.entries late (by simp) (mem_univ a₁) (mem_univ a₂) one two (mem_univ a) (mem_univ b)]
  simp only [e.injective.eq_iff]

#print axioms Clean.same
#print axioms Clean.project
end FourRanks.Solve
