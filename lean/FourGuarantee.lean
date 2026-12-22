import Insertion
import FullBallot
import Whole

/-! Restore the original rival weights. The lottery is chosen once, before
the ballot, even when the finite menu mixes the two allowed formats. -/
noncomputable section
namespace FourRanks.Core.Insert
open Finset
variable {A V : Type} [Fintype A] [DecidableEq A] {r : A → ℕ} {q p : A → ℝ} {g t : ℝ}

theorem restore (hq : lottery q) {M : ℝ} (m : 0 < M)
    (h : form (entry r) (fun i => q i / M) p ≤ g * ∑ i, q i / M) :
    form (entry r) q p ≤ g := by
  have e : form (entry r) (fun i => q i / M) p = form (entry r) q p / M := by
    simp only [form, sum_div]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  rw [e, ← sum_div, hq.2, ← mul_div_assoc, mul_one] at h
  exact (div_le_div_iff_of_pos_right m).mp h

def Localized (q : A → ℝ) (t : ℝ) : Prop :=
  (active q t).card = 3 ∧ ∀ i,
    (i ∈ active q t → 11/50 < q i / (∑ j ∈ active q t, q j) ∧
      q i / (∑ j ∈ active q t, q j) < 11/25) ∧
    (i ∉ active q t → q i / (∑ j ∈ active q t, q j) ≤ 3/34)

theorem second (hg : Sharp g) (hq : lottery q) (ht : 0 < t)
    (hp : lottery (cut q t)) (h : Localized q t) :
    ∃ p, Ready (active q t) (fun i => q i / (∑ j ∈ active q t, q j)) p g ∧
      (∀ r, Late r → form (entry r) q p ≤ g) ∧
      ∀ r, Late r → ∀ i j k, List3 (active q t) i j k →
        pos r i ≤ pos r j → pos r j ≤ pos r k →
        form (entry r) q p ≤ limit (pos r i) (pos r j) (pos r k) g := by
  have hm : 0 < ∑ j ∈ active q t, q j := by
    apply pos_of_mul_pos_right _ ht.le
    rw [active_mass hq ht hp]
    positivity
  obtain ⟨p,s⟩ := prepare (q := fun i => q i / (∑ j ∈ active q t, q j)) h.1 hg
    (fun x => div_nonneg (hq.1 x) hm.le) (by rw [← sum_div, div_self hm.ne'])
    (fun i hi => ⟨((h.2 i).1 hi).1.le, ((h.2 i).1 hi).2.le⟩) (fun i => (h.2 i).2)
  exact ⟨p,s,fun _ hr => restore hq hm (s.all hr hg),
    fun _ hr _ _ _ l a b => restore hq hm (s.insertion l hr hg a b)⟩

def Permitted (r : A → ℕ) : Prop := Function.Injective r ∨ ∃ D, Report r D

theorem Permitted.late (h : Permitted r) : Late r :=
  h.elim strict_late (fun ⟨_,hr⟩ => report_late hr)

theorem answer (hg : Sharp g) (hq : lottery q) :
    ∃ p, lottery p ∧ ∀ r, Permitted r → form (entry r) q p ≤ g := by
  obtain ⟨t,⟨ht,hp⟩,_⟩ := scale_exists hq
  by_cases h : ∀ r, Permitted r → form (entry r) q (cut q t) ≤ g
  · exact ⟨_,hp,h⟩
  simp only [not_forall, not_le] at h
  obtain ⟨r,hr,he⟩ := h
  have loc : Localized q t := by
    rcases hr with inj|⟨_,rep⟩
    · exact localize_full inj hq ht hp (le_trans (by linarith [hg.low]) he.le)
    · exact localize_four rep hq ht hp (le_trans (by linarith [hg.low]) he.le)
  obtain ⟨p,s,hall,_⟩ := second hg hq ht hp loc
  exact ⟨p,s.play,fun r hr => hall r hr.late⟩

variable (rank : V → A → ℕ)

theorem common (hg : Sharp g) (h : ∀ i, Permitted (rank i)) : response rank g := by
  intro q hq
  obtain ⟨p,hp,hall⟩ := answer hg hq
  exact ⟨p,hp,fun i => hall _ (h i)⟩

theorem guarantee [Nonempty A] [Fintype V] (hg : Sharp g) (h : ∀ i, Permitted (rank i)) :
    universal rank g ∧ finiteGuarantee rank g := by
  have u := universal_of_response rank (common rank hg h)
  exact ⟨u,fun k hk => u _ (whole_lottery k hk)⟩

#print axioms second
#print axioms answer
#print axioms guarantee
end FourRanks.Core.Insert
