import ReportedRows

/-! Localization for a four-place ballot. At the high threshold,
at most one retained name can lie in the tied suffix, so compression
of a strict order on the retained set finishes the proof. -/
noncomputable section
namespace FourRanks
open Finset
variable {A : Type} [Fintype A] [DecidableEq A] {r : A → ℕ}
  {D S : Finset A} {p q : A → ℝ} {t : ℝ}

theorem prefix_and_tail (hr : Report r D) (hp : lottery p) (hz : ∀ j ∉ S, p j = 0)
    (hk : 2 ≤ (S \ D).card) :
    (∑ i ∈ S, (p i + 3/25) * rowMean (entry r) p i) <
      27821/100000*(1+(S.card:ℝ)*(3/25)) := by
  let G := S ∩ D
  let U := S \ D
  let P := ∑ i ∈ U, p i
  let R := suffix r G p P
  have hin : Set.InjOn r ↑G :=
    fun _ h1 _ h2 => hr.unique (mem_inter.mp h1).2 (mem_inter.mp h2).2
  have hg : G.card ≤ 4 := (card_le_card (show G ⊆ D from inter_subset_right)).trans_eq hr.count
  have h0 : R 0 = 1 := by
    have hv : ∑ j ∈ S, p j = 1 := (sum_subset (subset_univ _) (fun j _ hj => hz j hj)).trans hp.2
    simp only [R,suffix,leftMass,Nat.zero_le,if_true,G,P,U,sum_inter_add_sum_sdiff,hv]
  have hm : Antitone R := suffix_antitone r G hp.1 P
  have he : R G.card = P := by simp only [R,suffix,left_end,zero_add]
  have hx : 0 ≤ R G.card := he.symm ▸ (show 0 ≤ P from sum_nonneg fun j _ => hp.1 j)
  have hw := exclude_omitted R h0 (hm (by decide : 3 ≤ 4)) hg hk hx
    ((hm (Nat.zero_le _)).trans_eq h0)
  have hf : (∑ i ∈ G, (p i+3/25)*rowMean (entry r) p i) ≤ numFull R G.card := by
    rw [show numFull R G.card = _ from (suffix_collapse hin p P).symm]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hr.front hz hp.1 hi)
      (add_nonneg (hp.1 i) (by norm_num))
  have hb : (∑ i ∈ U, (p i+3/25)*rowMean (entry r) p i) ≤ omitted U.card P := by
    apply le_trans _ (omitted_sum U p (by unfold U; omega) rfl)
    apply sum_le_sum
    intro i hi
    rw [hr.back hz hi]
  have he' : required G.card U.card = 27821/100000*(1+(S.card:ℝ)*(3/25)) := by
    unfold required G U
    rw [← Nat.cast_add,card_inter_add_card_sdiff]
  rw [he] at hw
  rw [← sum_inter_add_sum_sdiff S D,← he']
  exact (add_le_add hf hb).trans_lt hw

theorem localize_four (hr : Report r D) (hq : lottery q) (ht : 0 < t)
    (hp : lottery (cut q t)) (hh : 27821/100000 ≤ form (entry r) q (cut q t)) :
    (active q t).card = 3 ∧ ∀ i,
      (i ∈ active q t → 11/50 < q i / (∑ j ∈ active q t, q j) ∧
        q i / (∑ j ∈ active q t, q j) < 11/25) ∧
      (i ∉ active q t → q i / (∑ j ∈ active q t, q j) ≤ 3/34) := by
  obtain ⟨S,hs,h⟩ := choose_kept hq ht hp hh
  have hk : (S \ D).card ≤ 1 := by
    by_contra! hk'
    exact (not_lt.mpr h) (prefix_and_tail hr hp (fun _ hi => kept_support hp hs hi) hk')
  have hu := hr.single hk
  have hd : 18/65 * (1 + (S.card:ℝ)*(3/25)) ≤
      27821/100000 * (1 + (S.card:ℝ)*(3/25)) :=
    mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hb := (hd.trans h).trans ((sum_le_sum (fun i hi =>
    mul_le_mul_of_nonneg_left (row_compress hu hp hs hi)
      (add_nonneg (hp.1 i) (by norm_num : (0:ℝ) ≤ 3/25)))).trans_eq
        (collapse S hu (cut q t)))
  obtain ⟨ha,hw⟩ := exactly_three hu hp hs hb
  refine ⟨ha,fun i => ?_⟩
  obtain ⟨hi,ho⟩ := normalized_three hq ht hp ha i
  refine ⟨fun hmem => ?_,ho⟩
  rw [hi hmem]
  exact hw i hmem

#print axioms prefix_and_tail
#print axioms localize_four
end FourRanks
