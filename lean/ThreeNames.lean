import OffTriangle
import Whole
import Mathlib.Data.Fin.Tuple.Sort

/-! Complete sharp result for three named candidates and integer counts
of all six possible strict orders. No external arithmetic hypothesis. -/
open Finset
noncomputable section
namespace FourRanks.Core

theorem permute_entry {A : Type} [Fintype A] [DecidableEq A] (r : A → ℕ)
    (e : Equiv.Perm A) (a j : A) :
    entry (r ∘ e) a j = entry r (e a) (e j) := by
  have he (k : A) : k ∈ top (r ∘ e) a ↔ e k ∈ top r (e a) := by
    simp only [mem_top,Function.comp_apply,e.injective.eq_iff]
  have ht : (top (r ∘ e) a).card = (top r (e a)).card := by
    apply card_bij (fun i _ => e i)
    · exact fun i hi => (he i).mp hi
    · exact fun i _ j _ hj => e.injective hj
    · intro j hj
      exact ⟨e.symm j,(he _).mpr (by simpa using hj),e.apply_symm_apply j⟩
  unfold entry
  simp only [he,ht]

theorem permute_form {A : Type} [Fintype A] [DecidableEq A] (r : A → ℕ)
    (e : Equiv.Perm A) (q p : A → ℝ) :
    form (entry r) q (p ∘ e.symm) = form (entry (r ∘ e)) (q ∘ e) p := by
  unfold form
  rw [← Equiv.sum_comp e (fun i => ∑ j, q i * (p ∘ e.symm) j * entry r i j)]
  refine sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp e (fun j => q (e i) * (p ∘ e.symm) j * entry r (e i) j)]
  simp only [Function.comp_apply,e.symm_apply_apply,permute_entry]

theorem strict_orders : ∀ i, (∀ j, 1 ≤ orders i j ∧ orders i j ≤ 3) ∧
    ∀ j k, orders i j = orders i k → j = k := by decide

theorem upper_three {w : ℝ} (hw : Sharp w) : response orders w := by
  intro q hq
  let e := Tuple.sort (fun i => -q i)
  have hd : Antitone (q ∘ e) := by
    intro i j hij
    exact neg_le_neg_iff.mp (Tuple.monotone_sort (fun k => -q k) hij)
  have hs : q (e 0) + q (e 1) + q (e 2) = 1 := by
    have h := (Equiv.sum_comp e q).trans hq.2
    simpa [Fin.sum_univ_succ,add_assoc] using h
  have hq' : q ∘ e = vec (q (e 0)) (q (e 1)) (q (e 2)) := by
    funext i; fin_cases i <;> rfl
  obtain ⟨p,hp,h⟩ := sorted hs (hd (show (0:Fin 3) ≤ 1 by decide))
    (hd (show (1:Fin 3) ≤ 2 by decide)) (hq.1 _) hw
  refine ⟨p ∘ e.symm, ⟨fun i => hp.1 _,(Equiv.sum_comp e.symm p).trans hp.2⟩,fun i => ?_⟩
  obtain ⟨j,hj⟩ := complete_orders (orders i ∘ e) (fun k => (strict_orders i).1 _)
    (fun _ _ h' => e.injective ((strict_orders i).2 _ _ h'))
  rw [permute_form,hj,hq']
  exact h j

/-- For every nonnegative threshold b, every integer count vector permits
a lottery with regret at most b iff b is at least the quintic root. -/
theorem three_names :
    ∃ w, Sharp w ∧ ∀ b, 0 ≤ b → (finiteGuarantee orders b ↔ w ≤ b) := by
  obtain ⟨w,hw,v,hv,hv'⟩ := sharp_witness
  refine ⟨w,hw,fun b hb => ⟨fun h => ?_,fun he => ?_⟩⟩
  · obtain ⟨p,hp,hu⟩ := real_of_whole orders hb h v hv
    obtain ⟨i,u,h,hh⟩ := hv' p hp
    exact hh.trans (hu i u h)
  · apply (integer_ballots orders hb).mpr
    intro q hq
    obtain ⟨p,hp,h⟩ := upper_three hw q hq
    exact ⟨p,hp,fun i => (h i).trans he⟩

#print axioms permute_entry
#print axioms strict_orders
#print axioms upper_three
#print axioms three_names
end FourRanks.Core
