import Maximizers
import ShortUpper

/-! From 35 voters on, reporting four places costs no more than reporting full
rankings, and the worst four-place profiles are the truncations of the worst
full profiles. The point is that one ballot with an early outsider costs more
than the distance from the sharp constant. -/
open Finset
noncomputable section
namespace FourRanks.Solve
open Core.Insert (pos pos_one pos_lt pos_eq Late Permitted Prefix full)
variable {A : Type} [Fintype A] [DecidableEq A] {S : Finset A} {r r' : A → ℕ}

/-- The full ranking r agrees with the shorter ballot r'. -/
def Completes (r r' : A → ℕ) : Prop := ∀ a b, r' a < r' b → r a < r b

omit [DecidableEq A] in
theorem prefix_permitted (h : Prefix 4 r) : Permitted r := by
  rcases le_or_gt (Fintype.card A) 4 with k|k
  · exact Or.inl ((full k).mp h)
  · obtain ⟨D,c,i,b,t⟩ := h
    exact Or.inr ⟨D,c.trans (min_eq_left k.le),i,b,t⟩

/-- A completion keeps every place that was reported alone. -/
theorem Completes.pos_eq (c : Completes r r') {x : A}
    (alone : ∀ y ≠ x, r' y ≠ r' x) : pos r x = pos r' x := by
  unfold pos; congr 1; ext y
  simp only [mem_top]
  refine or_congr_right' fun ne => ⟨fun h => ?_,c y x⟩
  rcases lt_trichotomy (r' y) (r' x) with l|l|l
  · exact l
  · exact absurd l (alone y ne)
  · exact absurd (c x y l) (not_lt.mpr h.le)

/-- A ballot and its completion start with the same two names. -/
theorem Completes.clean (hm : 3 ≤ Fintype.card A) (hp : Prefix 4 r') (c : Completes r r') :
    Clean S r ↔ Clean S r' := by
  have late := (prefix_permitted hp).late
  constructor
  · obtain ⟨D,card,i,b,_⟩ := hp
    have keep {x : A} (h : pos r x ≤ 2) : pos r' x = pos r x := by
      have hx : x ∈ D := by
        by_contra n
        have : D ⊆ top r x := fun y hy => (mem_top r x y).mpr (Or.inr (c y x (b y hy x n)))
        have := card_le_card this
        unfold pos at h
        omega
      refine (c.pos_eq fun y ne k => ?_).symm
      by_cases hy : y ∈ D
      · exact ne (i hy hx k)
      · exact absurd k (b x hx y hy).ne'
    rintro ⟨x,hx,y,hy,h₁,h₂⟩
    exact ⟨x,hx,y,hy,(keep (by omega)).trans h₁,(keep (by omega)).trans h₂⟩
  · have keep {x : A} (h : pos r' x ≤ 2) : pos r x = pos r' x :=
      c.pos_eq fun y ne k => ne (apart late (by omega) (Core.Insert.pos_eq.mpr k.symm)).symm
    rintro ⟨x,hx,y,hy,h₁,h₂⟩
    exact ⟨x,hx,y,hy,(keep (by omega)).trans h₁,(keep (by omega)).trans h₂⟩

/-- The entries among the three names are those of the projected full ranking. -/
theorem Completes.entries {e : Fin 3 ↪ A} (hm : 3 ≤ Fintype.card A) (hp : Prefix 4 r')
    (c : Completes r r') (inj : Function.Injective r) (h : Clean (univ.map e) r') (a b : Fin 3) :
    entry r' (e a) (e b) = entry (r ∘ e) a b := by
  have late := (prefix_permitted hp).late
  rw [← (((c.clean hm hp).mpr h).project (Core.Insert.strict_late inj)).2]
  exact h.same late (Core.Insert.strict_late inj) (fun x hx =>
    c.pos_eq fun y ne k => ne (apart late (by omega) (Core.Insert.pos_eq.mpr k.symm)).symm) a b

theorem completion {m : ℕ} (r' : Fin m → ℕ) : ∃ r, Function.Injective r ∧ Completes r r' := by
  refine ⟨fun x => r' x * m + x,fun a b h => ?_,fun a b h => ?_⟩
  · have h : r' a * m + a = r' b * m + b := h
    have := congrArg (· % m) h
    simp only [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt a.2,Nat.mod_eq_of_lt b.2] at this
    exact Fin.ext this
  · have := Nat.mul_le_mul_right m (Nat.succ_le_of_lt h)
    have := a.2
    simp only [Nat.succ_mul] at *; omega

/-- Reporting the first four places of a full ranking. -/
theorem truncation {m : ℕ} {r : Fin m → ℕ} (inj : Function.Injective r) :
    ∃ r', Prefix 4 r' ∧ Completes r r' := by
  have image := places inj
  refine ⟨fun x => min (pos r x) 5,⟨univ.filter fun x => pos r x ≤ 4,?_,?_,?_,?_⟩,fun a b h => ?_⟩
  · rw [Fintype.card_fin,← card_image_of_injective _ fun a b h => inj (pos_eq.mp h)]
    have : (univ.filter fun x => pos r x ≤ 4).image (pos r) = Icc 1 (min 4 m) := by
      ext k
      rw [mem_Icc]
      constructor
      · intro hk
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hk
        have := mem_Icc.mp (image ▸ mem_image_of_mem (pos r) (mem_univ x))
        have := (mem_filter.mp hx).2
        omega
      · intro hk
        obtain ⟨x,_,rfl⟩ := mem_image.mp (image ▸ mem_Icc.mpr (by omega) : k ∈ univ.image (pos r))
        exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ x,by omega⟩)
    rw [this]; simp
  · intro a ha b hb h
    have ha := (mem_filter.mp ha).2
    have hb := (mem_filter.mp hb).2
    have h : min (pos r a) 5 = min (pos r b) 5 := h
    exact inj (pos_eq.mp (by omega))
  · intro a ha b hb
    have ha := (mem_filter.mp ha).2
    have hb : ¬ pos r b ≤ 4 := fun k => hb (mem_filter.mpr ⟨mem_univ b,k⟩)
    change min (pos r a) 5 < min (pos r b) 5
    omega
  · intro a ha b hb
    have ha : ¬ pos r a ≤ 4 := fun k => ha (mem_filter.mpr ⟨mem_univ a,k⟩)
    have hb : ¬ pos r b ≤ 4 := fun k => hb (mem_filter.mpr ⟨mem_univ b,k⟩)
    change min (pos r a) 5 = min (pos r b) 5
    omega
  · exact pos_lt.mp (by have h : min (pos r a) 5 < min (pos r b) 5 := h; omega)

variable {m n : ℕ}

/-- A four-place profile that loses as much as the worst full one has no early
outsider. Its completions are worst possible full profiles. -/
theorem four_place_clean (hm : 3 ≤ m) (hn : 35 ≤ n) {rank' : Fin n → Fin m → ℕ}
    (hp : ∀ i, Prefix 4 (rank' i))
    (big : worst (m := 3) Function.Injective n ≤ loss rank' (equal n)) :
    ∃ e : Fin 3 ↪ Fin m, (∀ i, Clean (univ.map e) (rank' i)) ∧
      ∀ rank : Fin n → Fin m → ℕ, (∀ i, Function.Injective (rank i)) →
        (∀ i, Completes (rank i) (rank' i)) →
        loss rank' (equal n) = loss (fun i => rank i ∘ e) (equal n) := by
  have n0 : 0 < n := by omega
  have np : (0 : ℝ) < n := by exact_mod_cast n0
  have : Nonempty (Fin m) := ⟨⟨0,by omega⟩⟩
  have hv := equal_lottery n0
  obtain ⟨g,hg⟩ := Core.sharp_exists
  obtain ⟨gap,round,cost⟩ := finite_gap hg hn
  have s : Setting rank' (equal n) (27821/100000) :=
    ⟨hv,fun i => prefix_permitted (hp i),Or.inl rfl⟩
  obtain ⟨e,few,d⟩ := s.three (gap.le.trans big) hg
  have clean (i) : Clean (univ.map e) (rank' i) := by
    by_contra c
    have one : equal n i * early (univ.map e) (rank' i) ≤ earlyShare rank' (equal n) (univ.map e) :=
      single_le_sum (f := fun i => equal n i * early (univ.map e) (rank' i))
        (fun i _ => mul_nonneg (hv.1 i) ((outer_range _ _).1.trans (outer_range _ _).2.1)) (mem_univ i)
    rw [early_other c,mul_one] at one
    have saved := few.saved
    have one : 1 ≤ n * earlyShare rank' (equal n) (univ.map e) := by
      have := mul_le_mul_of_nonneg_left one np.le
      unfold equal at this
      rwa [mul_one_div_cancel np.ne'] at this
    have a := mul_le_mul_of_nonneg_left one (show 0 ≤ g - 274/1000 by linarith)
    have b := mul_le_mul_of_nonneg_left saved np.le
    have c := mul_le_mul_of_nonneg_left big np.le
    linarith
  refine ⟨e,clean,fun rank inj comp => ?_⟩
  rw [← d.value,loss_value hv]
  congr 1; funext a b
  exact Fintype.sum_congr (fun i => equal n i * entry (rank' i) (e a) (e b)) _ fun i => by
    rw [(comp i).entries (by simpa using hm) (hp i) (inj i) (clean i)]

/-- Truncating a worst full profile to four places keeps its loss. -/
theorem truncate_worst (hm : 3 ≤ m) (hn : 35 ≤ n) {rank rank' : Fin n → Fin m → ℕ}
    (inj : ∀ i, Function.Injective (rank i)) (hp : ∀ i, Prefix 4 (rank' i))
    (comp : ∀ i, Completes (rank i) (rank' i))
    (h : loss rank (equal n) = worst (m := m) Function.Injective n) :
    worst (m := 3) Function.Injective n ≤ loss rank' (equal n) := by
  have : Nonempty (Fin m) := ⟨⟨0,by omega⟩⟩
  obtain ⟨g,hg⟩ := Core.sharp_exists
  obtain ⟨e,clean,eq⟩ := (worst_profiles hm (by omega) inj).mp h
  have hc : 3 ≤ Fintype.card (Fin m) := by simpa using hm
  have clean' (i) := ((comp i).clean (S := univ.map e) hc (hp i)).mp (clean i)
  rw [← eq]
  exact clean_loss (equal_lottery (by omega)) (fun i => (prefix_permitted (hp i)).late) clean'
    (fun i => (inj i).comp e.injective) (fun i => (comp i).entries hc (hp i) (inj i) (clean' i))
    (eq ▸ three_large (by omega)) hg

/-- Four reported places are as good as full rankings from 35 voters on. -/
theorem four_places (hm : 3 ≤ m) (hn : 35 ≤ n) :
    worst (m := m) (Prefix 4) n = worst (m := m) Function.Injective n ∧
      worst (m := m) Function.Injective n = worst (m := 3) Function.Injective n := by
  have n0 : 0 < n := by omega
  have same := same_worst (n := n) hm (by omega)
  refine ⟨same ▸ le_antisymm ?_ ?_,same⟩
  · refine worst_le n0 (prefix_exists m 4) fun rank' hp => ?_
    by_contra! lt
    choose rank inj comp using fun i => completion (rank' i)
    obtain ⟨e,_,h⟩ := four_place_clean hm hn hp lt.le
    rw [h rank inj comp] at lt
    exact absurd (loss_le_worst n0 fun i => (inj i).comp e.injective) (not_le.mpr lt)
  · obtain ⟨⟨rank,inj,eq⟩,_⟩ := worst_attained (m := m) n0 ⟨Fin.val,Fin.val_injective⟩
    choose rank' hp comp using fun i => truncation (inj i)
    exact (truncate_worst hm hn inj hp comp eq).trans (loss_le_worst n0 hp)

/-- The worst four-place profiles are the truncations of the worst full ones. -/
theorem four_place_profiles (hm : 3 ≤ m) (hn : 35 ≤ n) {rank' : Fin n → Fin m → ℕ}
    (hp : ∀ i, Prefix 4 (rank' i)) :
    loss rank' (equal n) = worst (m := m) (Prefix 4) n ↔
      ∃ rank : Fin n → Fin m → ℕ, (∀ i, Function.Injective (rank i)) ∧
        (∀ i, Completes (rank i) (rank' i)) ∧
        loss rank (equal n) = worst (m := m) Function.Injective n := by
  have n0 : 0 < n := by omega
  obtain ⟨eq,same⟩ := four_places hm hn
  constructor
  · intro h
    choose rank inj comp using fun i => completion (rank' i)
    have value := h.trans (eq.trans same)
    obtain ⟨e,clean,k⟩ := four_place_clean hm hn hp value.ge
    exact ⟨rank,inj,comp,(worst_profiles hm (by omega) inj).mpr
      ⟨e,fun i => ((comp i).clean (by simpa using hm) (hp i)).mpr (clean i),
        (k rank inj comp).symm.trans value⟩⟩
  · rintro ⟨rank,inj,comp,h⟩
    refine le_antisymm (loss_le_worst n0 hp) ?_
    rw [eq,same]
    exact truncate_worst hm hn inj hp comp h

#print axioms four_places
#print axioms four_place_profiles
end FourRanks.Solve
