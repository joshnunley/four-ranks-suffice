import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-! The finite check for four voters. Four names fill the first two places of
every ballot. After relabeling, the first ballot is 0, 1, 2, 3. For the other
three ballots, in every combination, one of the lotteries below keeps all rows
at 3/11 or less. The Lean kernel tries the lotteries in order. -/
namespace FourRanks.FourVoters

/-- A function on four names from its values. -/
def four {α : Type} (x y z t : α) (i : Fin 4) : α :=
  match i.val with
  | 0 => x
  | 1 => y
  | 2 => z
  | _ => t

/-- All orders of four names, listed from first to last. -/
def orders4 : List (Fin 4 → Fin 4) := [
  four 0 1 2 3, four 0 1 3 2, four 0 2 1 3, four 0 2 3 1,
  four 0 3 1 2, four 0 3 2 1, four 1 0 2 3, four 1 0 3 2,
  four 1 2 0 3, four 1 2 3 0, four 1 3 0 2, four 1 3 2 0,
  four 2 0 1 3, four 2 0 3 1, four 2 1 0 3, four 2 1 3 0,
  four 2 3 0 1, four 2 3 1 0, four 3 0 1 2, four 3 0 2 1,
  four 3 1 0 2, four 3 1 2 0, four 3 2 0 1, four 3 2 1 0]

theorem orders4_complete : ∀ o : Fin 4 → Fin 4, Function.Injective o → o ∈ orders4 := by
  decide +kernel

/-- Six times the row of name a on a ballot with order o, for winning weights w. -/
def gain (o : Fin 4 → Fin 4) (w : Fin 4 → ℕ) (a : Fin 4) : ℕ :=
  if a = o 0 then 6 * (w (o 1) + w (o 2) + w (o 3))
  else if a = o 1 then 3 * (w (o 2) + w (o 3))
  else if a = o 2 then 2 * w (o 3)
  else 0

/-- Six times the largest possible row of a name outside the four. -/
def miss (o : Fin 4 → Fin 4) (w : Fin 4 → ℕ) : ℕ := 2 * (w (o 2) + w (o 3))

def total (w : Fin 4 → ℕ) : ℕ := w 0 + w 1 + w 2 + w 3

/-- The lottery proportional to w pays at most 3/11 in every row. -/
def Fits (o₁ o₂ o₃ : Fin 4 → Fin 4) (w : Fin 4 → ℕ) : Prop :=
  (∀ a, 11 * (gain id w a + gain o₁ w a + gain o₂ w a + gain o₃ w a) ≤ 72 * total w) ∧
    11 * (miss id w + miss o₁ w + miss o₂ w + miss o₃ w) ≤ 72 * total w ∧ 0 < total w

instance (o₁ o₂ o₃ : Fin 4 → Fin 4) (w : Fin 4 → ℕ) : Decidable (Fits o₁ o₂ o₃ w) := by
  unfold Fits; infer_instance

/-- Winning weights that cover all cases. -/
def lotteries4 : List (Fin 4 → ℕ) := [
  four 1 0 0 0, four 5 6 0 0, four 0 1 0 0, four 5 0 6 0, four 1 0 0 1,
  four 3 0 10 2, four 3 0 5 14, four 1 2 3 0, four 6 3 2 0, four 6 3 0 2,
  four 12 0 6 5, four 1 2 0 3, four 3 6 2 0, four 3 6 0 2, four 3 3 5 0,
  four 2 0 3 6, four 5 3 3 0, four 4 0 3 6, four 9 2 1 5, four 3 0 6 2,
  four 3 3 0 5, four 5 3 0 3, four 3 0 2 1, four 3 1 2 0, four 5 3 0 9,
  four 5 3 9 0, four 10 9 0 3, four 3 2 1 0, four 5 0 3 3, four 1 9 6 7,
  four 7 0 1 7, four 2 1 0 3, four 2 1 3 0, four 1 4 4 2, four 0 0 0 1,
  four 3 4 1 3, four 3 0 1 2, four 3 4 3 1, four 1 5 2 7, four 3 5 2 3,
  four 7 9 3 3, four 5 3 2 3, four 1 1 1 1, four 2 2 1 3, four 2 4 3 2,
  four 4 3 3 1, four 3 5 10 1, four 2 1 2 1, four 3 1 0 2, four 1 3 3 4,
  four 2 4 1 4, four 3 9 6 5, four 6 6 7 4, four 1 2 2 1, four 2 2 2 5,
  four 4 3 1 3, four 5 2 2 2, four 2 3 5 3, four 5 7 4 3, four 7 4 6 6,
  four 3 2 1 2, four 3 2 2 1, four 2 3 2 4, four 2 4 2 3, four 3 2 2 4,
  four 4 2 2 3, four 4 3 2 2, four 2 3 3 4, four 2 4 3 3, four 4 7 5 6,
  four 5 6 7 4, four 6 4 7 5, four 7 5 6 4, four 4 6 7 6, four 6 7 6 4,
  four 5 5 8 6, four 5 6 8 5, four 6 8 5 5, four 8 5 6 5]

/-- The check, with the three other ballots in list order. -/
theorem sorted_check : ∀ i j k : Fin orders4.length, i ≤ j → j ≤ k →
    ∃ w ∈ lotteries4, Fits orders4[i] orders4[j] orders4[k] w := by
  decide +kernel

theorem Fits.swap₁ {o₁ o₂ o₃ : Fin 4 → Fin 4} {w : Fin 4 → ℕ} (h : Fits o₁ o₂ o₃ w) : Fits o₂ o₁ o₃ w :=
  ⟨fun a => by have := h.1 a; omega,by have := h.2.1; omega,h.2.2⟩

theorem Fits.swap₂ {o₁ o₂ o₃ : Fin 4 → Fin 4} {w : Fin 4 → ℕ} (h : Fits o₁ o₂ o₃ w) : Fits o₁ o₃ o₂ w :=
  ⟨fun a => by have := h.1 a; omega,by have := h.2.1; omega,h.2.2⟩

/-- Some lottery works for every choice of the three other ballots. -/
theorem all_checked {o₁ o₂ o₃ : Fin 4 → Fin 4} (h₁ : Function.Injective o₁) (h₂ : Function.Injective o₂)
    (h₃ : Function.Injective o₃) : ∃ w, Fits o₁ o₂ o₃ w := by
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem (orders4_complete o₁ h₁)
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem (orders4_complete o₂ h₂)
  obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem (orders4_complete o₃ h₃)
  have use (i j k : Fin orders4.length) (a : i ≤ j) (b : j ≤ k) :
      ∃ w, Fits orders4[i] orders4[j] orders4[k] w :=
    (sorted_check i j k a b).imp fun _ h => h.2
  rcases le_total i j with a|a <;> rcases le_total j k with b|b <;> rcases le_total i k with c|c
  · exact use ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩ a b
  · exact use ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩ a b
  · exact (use ⟨i,hi⟩ ⟨k,hk⟩ ⟨j,hj⟩ c b).imp fun _ h => h.swap₂
  · exact (use ⟨k,hk⟩ ⟨i,hi⟩ ⟨j,hj⟩ c a).imp fun _ h => h.swap₁.swap₂
  · exact (use ⟨j,hj⟩ ⟨i,hi⟩ ⟨k,hk⟩ a c).imp fun _ h => h.swap₁
  · exact (use ⟨j,hj⟩ ⟨k,hk⟩ ⟨i,hi⟩ b c).imp fun _ h => h.swap₂.swap₁
  · exact (use ⟨k,hk⟩ ⟨j,hj⟩ ⟨i,hi⟩ b a).imp fun _ h => h.swap₁.swap₂.swap₁
  · exact (use ⟨k,hk⟩ ⟨j,hj⟩ ⟨i,hi⟩ b a).imp fun _ h => h.swap₁.swap₂.swap₁

#print axioms sorted_check
#print axioms all_checked
end FourRanks.FourVoters
