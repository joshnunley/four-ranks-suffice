import ThreeGap

/-! Expand counts to labelled voters. Each voter receives a separate
utility vector, including voters who sent the same ballot. -/
noncomputable section
namespace FourRanks.Core.Insert
open Finset
variable {m : ℕ} {V : Type} [Fintype V]

def Electorates (m : ℕ) (kind : (Fin m → ℕ) → Prop) (exactSum : Bool) (b : ℝ) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (rank : Fin n → Fin m → ℕ), (∀ i, kind (rank i)) →
    ∃ p, lottery p ∧ Bounds rank (fun _ => 1 / (n : ℝ)) p b exactSum

abbrev Copies (k : V → ℕ) := Σ i, Fin (k i)

theorem copies_card (k : V → ℕ) : (Fintype.card (Copies k) : ℝ) = volume k := by
  simp [Copies,volume,Fintype.card_sigma]

def label (k : V → ℕ) (i : Fin (Fintype.card (Copies k))) : V :=
  ((Fintype.equivFin (Copies k)).symm i).1

theorem copies_sum (k : V → ℕ) (f : V → ℝ) :
    (∑ i, 1 / (Fintype.card (Copies k) : ℝ) * f (label k i)) =
      ∑ v, shares k v * f v := by
  have e := Equiv.sum_comp (Fintype.equivFin (Copies k)).symm
    (fun i => 1 / (Fintype.card (Copies k) : ℝ) * f i.1)
  rw [show (∑ i, 1 / (Fintype.card (Copies k) : ℝ) * f (label k i)) = _ from e]
  rw [copies_card,Fintype.sum_sigma]
  refine sum_congr rfl fun v _ => ?_
  change (∑ _ : Fin (k v), 1 / volume k * f v) = _
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,shares]
  ring

theorem voters (kind : (Fin m → ℕ) → Prop) (exactSum : Bool) (b : ℝ) :
    Electorates m kind exactSum b ↔ Covers m kind exactSum b := by
  constructor
  · intro h V _ rank valid k hk
    have hn : 0 < Fintype.card (Copies k) := Nat.cast_pos.mp ((copies_card k).symm ▸ hk)
    obtain ⟨p,hp,bp⟩ := h _ hn (rank ∘ label k) (fun i => valid _)
    refine ⟨p,hp,fun a u hu hunit => ?_⟩
    have t := bp a (u ∘ label k) (fun _ => hu _) (fun he _ => hunit he _)
    exact (copies_sum k (fun v => gain p (u v) a)).symm.le.trans t
  · intro h n hn rank valid
    have e : volume (fun _ : Fin n => 1) = (n : ℝ) := by simp [volume]
    have l : 0 < volume (fun _ : Fin n => 1) := by rw [e];exact Nat.cast_pos.mpr hn
    have eq : shares (fun _ : Fin n => 1) = fun _ => 1 / (n : ℝ) := by
      funext i; simp [shares,e]
    simpa only [eq] using h (Fin n) rank valid _ l

theorem sharp_electorates : ∃ w, Sharp w ∧ ∀ (exactSum : Bool),
    (¬ Electorates 5 (Prefix 3) exactSum w) ∧
    ∀ (m : ℕ), 3 ≤ m → ∀ (b : ℝ),
      (Electorates m Function.Injective exactSum b ↔ w ≤ b) ∧
      ∀ s : ℕ, 4 ≤ s → (Electorates m (Prefix s) exactSum b ↔ w ≤ b) := by
  obtain ⟨w,hw,he⟩ := sharp_formats
  refine ⟨w,hw,fun z => ⟨?_,fun m hm b => ?_⟩⟩
  · rw [voters]
    exact (Gap.separation hw z).2
  · simp only [voters]
    exact he m hm z b

#print axioms copies_sum
#print axioms voters
#print axioms sharp_electorates
end FourRanks.Core.Insert
