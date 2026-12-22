import PlacePad
import ShortUpper
import Thresholds

/-! Three reported places: the sharp uniform loss is 2/7. The main lemma also
bounds the loss of every rival lottery away from the extremal one. -/
open Finset
noncomputable section
namespace FourRanks.Three
open Core.Insert (Prefix Permitted)

theorem dist_le_two {A : Type} [Fintype A] {q q' : A → ℝ} (hq : lottery q) (hq' : lottery q') :
    dist q q' ≤ 2 := by
  have : dist q q' ≤ ∑ x, (q x + q' x) := sum_le_sum fun x _ => by
    rw [abs_le]; constructor <;> linarith [hq.1 x,hq'.1 x]
  rw [sum_add_distrib,hq.2,hq'.2] at this
  linarith

/-- The paper's lemma for three reported places. The constant does not depend
on the number of candidates. -/
theorem one_ballot : ∃ c : ℝ, 0 < c ∧ ∀ {A : Type} [Fintype A] [DecidableEq A] {q : A → ℝ},
    4 ≤ Fintype.card A → lottery q → ∃ p, lottery p ∧ ∃ g : Fin 4 → A, Function.Injective g ∧
      ∀ r : A → ℕ, Prefix 3 r → form (entry r) q p ≤ 2/7 - c * dist q (goal g) ^ 2 := by
  obtain ⟨c,hc,hulls_gap⟩ := common_gap
  refine ⟨min c (1/56000),lt_min hc (by norm_num),fun {A} _ _ q hA hq => ?_⟩
  have hq' := padded_lottery hq
  obtain ⟨t,ht,hp⟩ := trim_exists hq'
  -- a response on the enlarged set of names
  obtain ⟨p,hp,g,hg,h⟩ : ∃ p, lottery p ∧ ∃ g : Fin 4 → A, Function.Injective g ∧
      ∀ (r : Option A → ℕ) (e : Fin 3 → Option A), Reports r e →
        form (entry r) (padded q) p ≤
          2/7 - min c (1/56000) * dist (padded q) (goal fun i => some (g i)) ^ 2 := by
    by_cases k : active (padded q) t < 4 ∨ 8 < active (padded q) t
    · obtain ⟨g⟩ : Nonempty (Fin 4 ↪ A) := Function.Embedding.nonempty_of_card_le (by simpa using hA)
      refine ⟨_,hp,g,g.injective,fun r e hr => (trim_far hr hq' ht hp k).trans ?_⟩
      have d := pow_le_pow_left₀ (dist_nonneg _ _)
        (dist_le_two hq' (goal_lottery fun i => some (g i))) 2
      linarith [mul_le_mul_of_nonneg_right (min_le_right c (1/56000)) (sq_nonneg
        (dist (padded q) (goal fun i => some (g i))))]
    · obtain ⟨h,hh,f,s,σ,hσ,hs,one,ret,pos⟩ := covered hq' ht hp ⟨none,rfl⟩ (by omega) (by omega)
      obtain ⟨p,hp,hb⟩ := hulls_gap h hh hq' hσ hs one ret
      have real (i : Fin 4) : ∃ a, some a = f i := by
        have := pos i i.isLt
        cases e : f i with
        | none => rw [e] at this; exact absurd this (lt_irrefl _)
        | some a => exact ⟨a,rfl⟩
      choose g hg using real
      refine ⟨p,hp,g,fun i j hij => ?_,fun r e hr => (hb r e hr).trans ?_⟩
      · have n4 : 4 ≤ h.1.names := (anchored h hh).1
        exact Fin.ext (ret.inj i (by omega) j (by omega) (by rw [← hg i,← hg j,hij]))
      · simp only [hg]
        linarith [mul_le_mul_of_nonneg_right (min_le_left c (1/56000)) (sq_nonneg
          (dist (padded q) (goal fun i : Fin 4 => f i)))]
  -- back to the original names
  have same : dist (padded q) (goal fun i => some (g i)) = dist q (goal g) := by
    unfold dist
    rw [Fintype.sum_option]
    simp [padded,goal]
  obtain ⟨a⟩ : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  refine ⟨unpad a p,unpad_lottery a hp,g,hg,fun r hr => ?_⟩
  obtain ⟨e,he⟩ := hr.reports (by omega)
  obtain ⟨R,hR,hr'⟩ := Reports.pad he
  exact (unpad_le hR hq a hp).trans (same ▸ h _ _ hr')

/-- One response that works for all ballots with three reported places. -/
theorem three_places {A : Type} [Fintype A] [DecidableEq A] {q : A → ℝ} (hq : lottery q) :
    ∃ p, lottery p ∧ ∀ r : A → ℕ, Prefix 3 r → form (entry r) q p ≤ 2/7 := by
  by_cases hA : 4 ≤ Fintype.card A
  · obtain ⟨c,hc,h⟩ := one_ballot
    obtain ⟨p,hp,g,_,hb⟩ := h hA hq
    exact ⟨p,hp,fun r hr => (hb r hr).trans (by linarith [mul_nonneg hc.le (sq_nonneg (dist q (goal g)))])⟩
  · obtain ⟨w,hw⟩ := Core.sharp_exists
    obtain ⟨p,hp,hb⟩ := Core.Insert.answer hw hq
    refine ⟨p,hp,fun r hr => (hb r (Or.inl ((Core.Insert.full (by omega)).mp hr))).trans ?_⟩
    linarith [hw.high]

/-- The three-voter example loses 2/7. -/
theorem example_loss : loss Core.Insert.Gap.ballot (equal 3) = 2/7 := by
  have e : shares Core.Insert.Gap.count = equal 3 := by
    funext i; simp [shares,Core.Insert.Gap.one_each,Core.Insert.Gap.count,equal]
  have h (b : ℝ) : loss Core.Insert.Gap.ballot (equal 3) ≤ b ↔ 2/7 ≤ b := by
    rw [loss_iff (equal_lottery (by norm_num)) false,← e]
    exact Core.Insert.Gap.value false b
  exact le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)

/-- With three reported places the sharp uniform loss is 2/7. -/
theorem sharp_three {b : ℝ} :
    (∀ m, 2 ≤ m → ∀ n, 0 < n → worst (m := m) (Prefix 3) n ≤ b) ↔ 2/7 ≤ b := by
  refine ⟨fun h => ?_,fun h m hm n hn => ?_⟩
  · rw [← example_loss]
    exact (loss_le_worst (by norm_num) Core.Insert.Gap.legal).trans (h 5 (by norm_num) 3 (by norm_num))
  · have : Nonempty (Fin m) := ⟨⟨0,by omega⟩⟩
    refine worst_le hn (prefix_exists m 3) fun rank hr => (loss_le_of_response (equal_lottery hn)
      fun q hq => ?_).trans h
    obtain ⟨p,hp,hb⟩ := three_places hq
    exact ⟨p,hp,fun i => hb _ (hr i)⟩

#print axioms one_ballot
#print axioms sharp_three
end FourRanks.Three
