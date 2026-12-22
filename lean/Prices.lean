import Ballots
import Execute

/-! The one-ballot price formula in the executable checker, in twelfths. -/
open Finset
namespace FourRanks

def twelfths {A : Type} [DecidableEq A] (rank : A → ℕ) (i j : A) : ℕ :=
  if i = j then 0 else
  if rank i < rank j then 12 / rank i else
  if rank i = 4 ∧ rank j = 4 then 3 else 0

variable {A : Type} [Fintype A] [DecidableEq A]

/-- Every rank other than four has exactly one occupant. Unreported
candidates all have rank four. Include zero-weight blanks if needed. -/
def valid (rank : A → ℕ) : Prop :=
  (∀ a, 1 ≤ rank a ∧ rank a ≤ 4 ∧ (top rank a).card = rank a) ∧
  ∀ a b, rank a = rank b → rank a < 4 → a = b

def validTest (rank : A → ℕ) : Bool :=
  decide ((∀ a, 1 ≤ rank a ∧ rank a ≤ 4 ∧ (top rank a).card = rank a) ∧
    ∀ a b, rank a = rank b → rank a < 4 → a = b)

theorem price_entry (rank : A → ℕ) (h : validTest rank = true) (i j : A) :
    (twelfths rank i j : ℝ) / 12 = entry rank i j := by
  have hv : valid rank := by
    unfold validTest at h
    rw [decide_eq_true_eq] at h
    exact h
  obtain ⟨h₁,h₂,hcard⟩ := hv.1 i
  have hj := (hv.1 j).2.1
  unfold twelfths entry
  simp only [mem_top, hcard]
  by_cases hij : i = j
  · subst j
    simp
  rw [if_neg hij]
  by_cases hlt : rank i < rank j
  · rw [if_pos hlt, if_neg (not_or.mpr ⟨Ne.symm hij, not_lt.mpr hlt.le⟩)]
    have : rank i = 1 ∨ rank i = 2 ∨ rank i = 3 := by omega
    rcases this with h | h | h <;> rw [h] <;> norm_num
  rw [if_neg hlt]
  by_cases hback : rank j < rank i
  · have hn : ¬(rank i = 4 ∧ rank j = 4) := by omega
    rw [if_neg hn, if_pos (Or.inr hback)]
    simp
  have he : rank i = rank j := by omega
  have hn : ¬rank i < 4 := fun hi => hij (hv.2 i j he hi)
  have hf : rank i = 4 := by omega
  rw [if_pos ⟨hf, he.symm.trans hf⟩, if_neg (not_or.mpr ⟨Ne.symm hij, hback⟩), hf]
  norm_num

#print axioms price_entry
end FourRanks
