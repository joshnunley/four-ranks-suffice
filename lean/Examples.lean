import SmallElectorates

/-! The worked examples of the paper. Each value is certified by a winning
lottery and a rival lottery with whole-number weights, and the comparisons are
evaluated by the Lean kernel in exact rational arithmetic. -/
open Finset
noncomputable section
namespace FourRanks.Examples
open Core (vec vec6)
open Core.Insert (Prefix)
variable {m k : ℕ}

/-- The regret entry as a rational number. -/
def entryQ (r : Fin m → ℕ) (a b : Fin m) : ℚ :=
  if b = a ∨ r b < r a then 0 else 1 / (top r a).card

theorem entryQ_cast (r : Fin m → ℕ) (a b : Fin m) : ((entryQ r a b : ℚ) : ℝ) = entry r a b := by
  simp only [entryQ,entry,mem_top]; split <;> simp

/-- The regret matrix of ballots with whole-number counts, times the number of voters. -/
def regretQ (rank : Fin k → Fin m → ℕ) (c : Fin k → ℕ) (a b : Fin m) : ℚ :=
  ∑ i, c i * entryQ (rank i) a b

/-- Winning weights p and rival weights q certify the loss L. -/
def Certifies (rank : Fin k → Fin m → ℕ) (c : Fin k → ℕ) (p q : Fin m → ℕ) (L : ℚ) : Prop :=
  0 < ∑ i, c i ∧ 0 < ∑ a, p a ∧ 0 < ∑ a, q a ∧
    (∀ a, ∑ b, p b * regretQ rank c a b ≤ L * ((∑ i, c i : ℕ) * (∑ b, p b : ℕ))) ∧
    ∀ b, L * ((∑ i, c i : ℕ) * (∑ a, q a : ℕ)) ≤ ∑ a, q a * regretQ rank c a b

instance (rank : Fin k → Fin m → ℕ) (c : Fin k → ℕ) (p q : Fin m → ℕ) (L : ℚ) :
    Decidable (Certifies rank c p q L) := by unfold Certifies; infer_instance

theorem Certifies.loss {rank : Fin k → Fin m → ℕ} {c : Fin k → ℕ} {p q : Fin m → ℕ} {L : ℚ}
    (h : Certifies rank c p q L) : loss rank (shares c) = L := by
  obtain ⟨hc,hp,hq,rows,cols⟩ := h
  have : Nonempty (Fin m) := by
    by_contra e
    rw [not_nonempty_iff] at e
    simp at hp
  have vol : volume c = ((∑ i, c i : ℕ) : ℝ) := by simp [volume]
  have hv := whole_lottery c (by rw [vol]; exact_mod_cast hc)
  have cp : (0:ℝ) < (∑ i, c i : ℕ) := by exact_mod_cast hc
  have pp : (0:ℝ) < (∑ a, p a : ℕ) := by exact_mod_cast hp
  have qp : (0:ℝ) < (∑ a, q a : ℕ) := by exact_mod_cast hq
  have lot {w : Fin m → ℕ} (hw : (0:ℝ) < (∑ a, w a : ℕ)) :
      lottery fun a => (w a : ℝ) / (∑ a, w a : ℕ) :=
    ⟨fun a => by positivity,by rw [← sum_div]; push_cast at hw ⊢; exact div_self hw.ne'⟩
  have ent (a b) : matrix rank (shares c) a b = (regretQ rank c a b : ℝ) / (∑ i, c i : ℕ) := by
    simp only [matrix,shares,vol,regretQ]
    push_cast [entryQ_cast]
    rw [sum_div]; exact sum_congr rfl fun i _ => by ring
  rw [loss_value hv]
  apply le_antisymm
  · refine value_le (lot pp) fun a => ?_
    have h : ((∑ b, p b * regretQ rank c a b : ℚ) : ℝ) ≤ ((L * ((∑ i, c i : ℕ) * (∑ b, p b : ℕ)) : ℚ) : ℝ) := by
      exact_mod_cast rows a
    have e : row (matrix rank (shares c)) a (fun a => (p a : ℝ) / (∑ a, p a : ℕ)) =
        ((∑ b, p b * regretQ rank c a b : ℚ) : ℝ) / ((∑ i, c i : ℕ) * (∑ b, p b : ℕ)) := by
      rw [row,Rat.cast_sum,sum_div]
      refine sum_congr rfl fun b _ => ?_
      rw [ent]; push_cast; field_simp
    rw [e,div_le_iff₀ (by positivity)]
    push_cast at h ⊢; exact h
  · refine le_value (lot qp) fun b => ?_
    have h : ((L * ((∑ i, c i : ℕ) * (∑ a, q a : ℕ)) : ℚ) : ℝ) ≤ ((∑ a, q a * regretQ rank c a b : ℚ) : ℝ) := by
      exact_mod_cast cols b
    have e : col (matrix rank (shares c)) (fun a => (q a : ℝ) / (∑ a, q a : ℕ)) b =
        ((∑ a, q a * regretQ rank c a b : ℚ) : ℝ) / ((∑ i, c i : ℕ) * (∑ a, q a : ℕ)) := by
      rw [col,Rat.cast_sum,sum_div]
      refine sum_congr rfl fun a _ => ?_
      rw [ent]; push_cast; field_simp
    rw [e,le_div_iff₀ (by positivity)]
    push_cast at h ⊢; exact h

/-- Ten voters: 4 ACB, 4 BCA, 1 CBA and 1 CAB lose 32/115. -/
theorem ten_voters : loss Core.orders (shares (vec6 4 4 1 0 0 1)) = 32/115 := by
  have h : Certifies Core.orders (vec6 4 4 1 0 0 1) (vec 8 8 7) (vec 8 8 7) (32/115) := by decide +kernel
  rw [h.loss]; norm_num

/-- One hundred voters: 43 ACB, 37 BCA and 20 CBA lose 1161/4172. -/
theorem hundred_voters : loss Core.orders (shares (vec6 43 37 20 0 0 0)) = 1161/4172 := by
  have h : Certifies Core.orders (vec6 43 37 20 0 0 0) (vec 368 358 317) (vec 3679 3569 3182)
    (1161/4172) := by decide +kernel
  rw [h.loss]; norm_num

/-- The four ballots ABEF, BCEF, CDEF and DAEF on six candidates A to F. -/
def cycle : Fin 4 → Fin 6 → ℕ :=
  ![![1,2,5,5,3,4],![5,1,2,5,3,4],![5,5,1,2,3,4],![2,5,5,1,3,4]]

theorem cycle_ballots (i : Fin 4) : Prefix 4 (cycle i) := by
  have h : ∀ i, ∃ S : Finset (Fin 6), S.card = 4 ∧ (∀ a ∈ S, ∀ b ∈ S, cycle i a = cycle i b → a = b) ∧
      (∀ a ∈ S, ∀ b ∉ S, cycle i a < cycle i b) ∧ ∀ a ∉ S, ∀ b ∉ S, cycle i a = cycle i b := by
    decide +kernel
  obtain ⟨S,c,u,b,t⟩ := h i
  exact ⟨S,by simpa using c,fun a ha b hb e => u a ha b hb e,b,t⟩

/-- With four voters and six candidates, four reported places can lose 11/40. -/
theorem cycle_loss : loss cycle (equal 4) = 11/40 := by
  have h : Certifies cycle (fun _ => 1) (vec6 1 1 1 1 0 0) (vec6 1 1 1 1 0 0) (11/40) := by decide +kernel
  have e : shares (fun _ : Fin 4 => 1) = equal 4 := by funext i; simp [shares,volume,equal]
  rw [← e,h.loss]; norm_num

/-- So the restriction to large electorates is needed for four places. -/
theorem four_places_gap : worst (m := 6) Function.Injective 4 < worst (m := 6) (Prefix 4) 4 := by
  rw [FourVoters.four_voters (by norm_num)]
  refine lt_of_lt_of_le (by norm_num) (cycle_loss ▸ loss_le_worst (by norm_num) cycle_ballots)

#print axioms ten_voters
#print axioms hundred_voters
#print axioms cycle_loss
#print axioms four_places_gap
end FourRanks.Examples
