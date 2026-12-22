import Voters
import ProgramRule
import EarlyGaps

/-! The sharp uniform bound as an exact decision about every proposed
real number b, without restricting the size of the electorate or field. -/
noncomputable section
namespace FourRanks.Core.Insert
variable {w b : ℝ} {exactSum : Bool} {s : ℕ}

theorem every_prefix (hw : Sharp w) (hs : 4 ≤ s) :
    (∀ m : ℕ, 2 ≤ m → Electorates m (Prefix s) exactSum b) ↔ w ≤ b := by
  constructor
  · intro h
    exact (sharp_prefix hw (by decide : 3 ≤ 3) hs).mp ((voters _ _ _).mp (h 3 (by decide)))
  · intro h m hm
    have : Nonempty (Fin m) := ⟨⟨0,by omega⟩⟩
    rw [voters]
    intro V _ rank valid k hk
    obtain ⟨p,hp,hp'⟩ := (longer rank hw hs valid).2 k hk
    exact ⟨p,hp,fun i u hu _ => (hp' i u hu).trans h⟩

theorem every_full (hw : Sharp w) :
    (∀ m : ℕ, 2 ≤ m → Electorates m Function.Injective exactSum b) ↔ w ≤ b := by
  constructor
  · intro h
    exact (sharp_full hw (by decide : 3 ≤ 3)).mp ((voters _ _ _).mp (h 3 (by decide)))
  · intro h m hm
    have eq : Prefix (max 4 m) = (Function.Injective : (Fin m → ℕ) → Prop) := by
      funext r
      exact propext (full (by rw [Fintype.card_fin];exact le_max_right _ _))
    rw [← eq]
    exact (every_prefix hw (le_max_left _ _)).mpr h m hm

/-- Section 2, the universal guarantees and strict separation only. -/
theorem uniform_thresholds :
    ∃ w : ℝ, Sharp w ∧ (∀ y, 0 < y → g y = 0 → y = w) ∧
      ∀ exactSum : Bool,
        (¬ Electorates 5 (Prefix 3) exactSum w) ∧
        ∀ b : ℝ,
          ((∀ m : ℕ, 2 ≤ m → Electorates m Function.Injective exactSum b) ↔ w ≤ b) ∧
          ∀ s : ℕ, 4 ≤ s → ((∀ m : ℕ, 2 ≤ m → Electorates m (Prefix s) exactSum b) ↔ w ≤ b) := by
  obtain ⟨w,hw,he⟩ := sharp_electorates
  exact ⟨w,hw,fun _ hy heq => unique_root hy (by linarith [hw.low]) heq hw.zero,
    fun z => ⟨(he z).1,fun _ => ⟨every_full hw,fun _ hs => every_prefix hw hs⟩⟩⟩

#print axioms uniform_thresholds
end FourRanks.Core.Insert
