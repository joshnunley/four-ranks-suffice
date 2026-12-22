import FourGuarantee

/-! The strict losses from an early outsider in the paper, stated with
the original weights and the actual outsider's place. -/
noncomputable section
namespace FourRanks.Core.Insert
open Finset
variable {A : Type} [Fintype A] [DecidableEq A] {r : A → ℕ}
  {S : Finset A} {q p : A → ℝ} {g t : ℝ} {i j k x : A}

def Early (S : Finset A) (q p : A → ℝ) : Prop :=
  (∀ r, Function.Injective r → ∀ x ∉ S,
    (pos r x = 1 → form (entry r) q p ≤ 244/1000) ∧
    (pos r x = 2 → form (entry r) q p ≤ 267/1000)) ∧
  ∀ r, Late r → ∀ x ∉ S, pos r x ≤ 2 → form (entry r) q p ≤ 274/1000

theorem absent (hr : Late r) (l : List3 S i j k) (hx : x ∉ S) (lo : pos r x ≤ 2) :
    pos r x ≠ pos r i ∧ pos r x ≠ pos r j := by
  constructor
  · intro e; exact hr.apart l hx (by omega) e
  · intro e; exact hr.apart l.turn hx (by omega) e

theorem early (h : S.card = 3)
    (hh : ∀ r, Late r → ∀ i j k, List3 S i j k →
      pos r i ≤ pos r j → pos r j ≤ pos r k →
      form (entry r) q p ≤ limit (pos r i) (pos r j) (pos r k) g) :
    Early S q p := by
  constructor
  · intro r inj x hx
    obtain ⟨i,j,k,l,a,b⟩ := arrange h (pos r)
    have f := hh _ (strict_late inj) _ _ _ l a b
    have u : pos r i ≠ pos r j := fun e => l.ij (inj (pos_eq.mp e))
    have v : pos r j ≠ pos r k := fun e => l.jk (inj (pos_eq.mp e))
    apply And.intro <;> intro e
    all_goals
      obtain ⟨d,c⟩ := absent (strict_late inj) l hx (by omega)
      apply le_trans f
      unfold limit
      split_ifs <;> first | omega | norm_num
  · intro r hr x hx lo
    obtain ⟨i,j,k,l,a,b⟩ := arrange h (pos r)
    obtain ⟨d,c⟩ := absent hr l hx lo
    have := pos_one r x
    apply le_trans (hh _ hr _ _ _ l a b)
    unfold limit
    split_ifs <;> first | omega | norm_num

theorem insertion_lemma (hg : Sharp g) (hq : lottery q) (ht : 0 < t)
    (hp : lottery (cut q t)) (h : Localized q t) :
    ∃ p, lottery p ∧ (∀ x ∉ active q t, p x = 0) ∧
      (∀ r, Late r → form (entry r) q p ≤ g) ∧ Early (active q t) q p := by
  obtain ⟨p,s,hall,e⟩ := second hg hq ht hp h
  exact ⟨p,s.play,s.support,hall,early h.1 e⟩

#print axioms insertion_lemma
end FourRanks.Core.Insert
