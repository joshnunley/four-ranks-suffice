import PlaceGap
import PlaceCover
import PlaceTrim
import Mathlib.Data.Fin.Tuple.Sort

/-! A rival lottery with four to eight active names lies in one of the nine
polytopes, provided some name has weight zero. The names are listed by
decreasing weight. -/
open Finset
noncomputable section
namespace FourRanks.Three
variable {A : Type} [Fintype A] [DecidableEq A] {q : A → ℝ}

omit [DecidableEq A] in
/-- All names in order of decreasing weight. -/
theorem listing [Nonempty A] (q : A → ℝ) : ∃ f : ℕ → A,
    (∀ u < Fintype.card A, ∀ v < Fintype.card A, f u = f v → u = v) ∧
    (∀ x, ∃ u < Fintype.card A, f u = x) ∧
    ∀ u v, u ≤ v → v < Fintype.card A → q (f v) ≤ q (f u) := by
  let g := (Fintype.equivFin A).symm
  let s := Tuple.sort fun i => - q (g i)
  let f (u : ℕ) : A := if h : u < Fintype.card A then g (s ⟨u,h⟩) else Classical.arbitrary A
  have hf {u} (h : u < Fintype.card A) : f u = g (s ⟨u,h⟩) := dif_pos h
  refine ⟨f,fun u hu v hv h => ?_,fun x => ?_,fun u v h hv => ?_⟩
  · rw [hf hu,hf hv] at h
    exact congrArg Fin.val (s.injective (g.injective h))
  · refine ⟨s.symm (g.symm x),Fin.isLt _,?_⟩
    rw [hf (Fin.isLt _)]; simp
  · rw [hf (h.trans_lt hv),hf hv]
    exact neg_le_neg_iff.mp (Tuple.monotone_sort (fun i => - q (g i)) (show (⟨u,_⟩ : Fin _) ≤ ⟨v,hv⟩ from h))

/-- The mixture coefficients of a list of weights that is zero from k on. -/
def step (P : ℕ → ℝ) (i : ℕ) : ℝ := ((i : ℝ) + 1) * (P i - P (i + 1))

theorem step_sum (P : ℕ → ℝ) (k : ℕ) : ∑ i ∈ range k, step P i = ∑ i ∈ range k, P i - k * P k := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ,ih,sum_range_succ,step]; push_cast; ring

theorem step_tail (P : ℕ → ℝ) (k : ℕ) (hP : P k = 0) {u : ℕ} (hu : u < k) :
    ∑ i ∈ range k, (if u ≤ i then 12 / ((i : ℝ) + 1) * step P i else 0) = 12 * P u := by
  have h (n) (hn : u ≤ n) : ∑ i ∈ range n, (if u ≤ i then 12 / ((i : ℝ) + 1) * step P i else 0) =
      12 * (P u - P n) := by
    induction n, hn using Nat.le_induction with
    | base =>
      rw [sum_eq_zero fun i hi => if_neg (not_le.mpr (mem_range.mp hi))]; ring
    | succ n hn ih =>
      rw [sum_range_succ,ih,if_pos hn,step]
      field_simp
      ring
  rw [h k hu.le,hP,sub_zero]

/-- The scaled weights of the first k names and one more limit s. -/
theorem point_eq {P : ℕ → ℝ} {k : ℕ} (hP : P k = 0) (one : ∑ i ∈ range k, P i = 1) (s : ℝ) (u : ℕ) :
    point k (fun i => (1 - s) * step P i) (fun i => s * step P i) u =
      if u < k then 1 + 12 * P u else s := by
  unfold point
  split
  · next h =>
    rw [← step_tail P k hP h]
    congr 1
    exact sum_congr rfl fun i _ => by split <;> ring
  · rw [← mul_sum,step_sum,one,hP]; ring

theorem anchored : ∀ h ∈ hulls, Anchored h.1 h.2 := by
  have plain (H : Hull) (h : 4 ≤ H.names) : Anchored H false := ⟨h,0,by simp [off]⟩
  have first (H : Hull) (S : ℕ) (h : 4 ≤ H.names)
      (e : ∀ u < H.names + 1, 7 * H.rival 0 u = S * bar u) : Anchored H true :=
    ⟨h,S,fun i _ hi u hu => by
      have : i = 0 := by simpa [off] using hi
      exact this ▸ e u (by omega)⟩
  simp only [hulls,List.forall_mem_cons,List.not_mem_nil,false_imp_iff,implies_true,and_true]
  exact ⟨first _ 112 (by decide) (by decide),first _ 448 (by decide) (by decide),
    first _ 448 (by decide) (by decide),first _ 448 (by decide) (by decide),plain _ (by decide),
    plain _ (by decide),plain _ (by decide),plain _ (by decide),plain _ (by decide)⟩

/-- One constant serves all nine polytopes. -/
theorem common_gap : ∃ c : ℝ, 0 < c ∧ ∀ h ∈ hulls, ∀ {A : Type} [Fintype A] [DecidableEq A]
    {q : A → ℝ} {f : ℕ → A} {σ : ℝ} {t : Fin h.1.size → ℝ}, lottery q → 0 < σ → (∀ i, 0 ≤ t i) →
    ∑ i, t i = 1 → Retained h.1.names f q (rivals h.1 t) σ →
    ∃ p, lottery p ∧ ∀ (r : A → ℕ) (e : Fin 3 → A), Reports r e →
      form (entry r) q p ≤ 2/7 - c * dist q (goal fun i : Fin 4 => f i) ^ 2 := by
  have all (L : List (Hull × Bool)) (ok : ∀ h ∈ L, Certified h.1 h.2 ∧ Anchored h.1 h.2) :
      ∃ c : ℝ, 0 < c ∧ ∀ h ∈ L, ∀ {A : Type} [Fintype A] [DecidableEq A]
      {q : A → ℝ} {f : ℕ → A} {σ : ℝ} {t : Fin h.1.size → ℝ}, lottery q → 0 < σ → (∀ i, 0 ≤ t i) →
      ∑ i, t i = 1 → Retained h.1.names f q (rivals h.1 t) σ →
      ∃ p, lottery p ∧ ∀ (r : A → ℕ) (e : Fin 3 → A), Reports r e →
        form (entry r) q p ≤ 2/7 - c * dist q (goal fun i : Fin 4 => f i) ^ 2 := by
    induction L with
    | nil => exact ⟨1,one_pos,by simp⟩
    | cons h L ih =>
      obtain ⟨c,hc,g⟩ := ih fun h hh => ok h (List.mem_cons_of_mem _ hh)
      obtain ⟨c',hc',g'⟩ := gap (ok h List.mem_cons_self).1 (ok h List.mem_cons_self).2
      refine ⟨min c c',lt_min hc hc',fun h' hh A _ _ q f σ t hq hσ ht hs ret => ?_⟩
      rcases List.mem_cons.mp hh with rfl|hh
      · obtain ⟨p,hp,hb⟩ := g' hq hσ ht hs ret
        refine ⟨p,hp,fun r e hr => (hb r e hr).trans ?_⟩
        linarith [mul_le_mul_of_nonneg_right (min_le_right c c') (sq_nonneg (dist q (goal fun i : Fin 4 => f i)))]
      · obtain ⟨p,hp,hb⟩ := g h' hh hq hσ ht hs ret
        refine ⟨p,hp,fun r e hr => (hb r e hr).trans ?_⟩
        linarith [mul_le_mul_of_nonneg_right (min_le_left c c') (sq_nonneg (dist q (goal fun i : Fin 4 => f i)))]
  exact all hulls fun h hh => ⟨hulls_ok h hh,anchored h hh⟩

/-- A rival lottery with four to eight active names, one of the other names
having weight zero, is up to scale a point of one of the nine polytopes. -/
theorem covered (hq : lottery q) {t : ℝ} (ht : 1 ≤ t) (hp : lottery (trim q t)) (zero : ∃ x, q x = 0)
    (lo : 4 ≤ active q t) (hi : active q t ≤ 8) :
    ∃ h ∈ hulls, ∃ (f : ℕ → A) (c : Fin h.1.size → ℝ) (σ : ℝ), 0 < σ ∧ (∀ i, 0 ≤ c i) ∧
      ∑ i, c i = 1 ∧ Retained h.1.names f q (rivals h.1 c) σ ∧ ∀ i < 4, 0 < q (f i) := by
  obtain ⟨x₀,hx₀⟩ := zero
  have : Nonempty A := ⟨x₀⟩
  have t0 : 0 < t := by linarith
  obtain ⟨f,inj,onto,mono⟩ := listing q
  set m := Fintype.card A with hm
  set k := active q t with hk
  set p := trim q t with hpd
  have rm := removed_ok hq t0.le
  have pos_iff (x) : 0 < p x ↔ 1/12 < t * q x := by
    simp only [hpd,trim,lt_max_iff,lt_irrefl,or_false,sub_pos]
  -- the active names are the first k
  set I := (range m).filter fun u => 0 < p (f u) with hI
  have cardI : I.card = k := by
    have : I.image f = univ.filter fun x => 0 < p x := by
      ext x
      simp only [hI,mem_image,mem_filter,mem_range,mem_univ,true_and]
      constructor
      · rintro ⟨u,⟨_,h⟩,rfl⟩; exact h
      · intro h; obtain ⟨u,hu,rfl⟩ := onto x; exact ⟨u,⟨hu,h⟩,rfl⟩
    rw [hk,active,← this,card_image_of_injOn]
    exact fun u hu v hv => inj u (mem_range.mp (mem_filter.mp hu).1) v (mem_range.mp (mem_filter.mp hv).1)
  have down {u v} (h : u ≤ v) (hv : v < m) (a : 0 < p (f v)) : 0 < p (f u) := by
    rw [pos_iff] at *
    exact a.trans_le (mul_le_mul_of_nonneg_left (mono u v h hv) t0.le)
  have first (u) (hu : u < m) : 0 < p (f u) ↔ u < k := by
    constructor
    · intro h
      have : range (u + 1) ⊆ I := fun v hv => by
        have hv := mem_range.mp hv
        exact mem_filter.mpr ⟨mem_range.mpr (by omega),down (by omega) hu h⟩
      have := card_le_card this
      rw [card_range,cardI] at this; omega
    · intro h
      by_contra n
      have : I ⊆ range u := fun v hv => by
        obtain ⟨hv,a⟩ := mem_filter.mp hv
        exact mem_range.mpr (not_le.mp fun l => n (down l (mem_range.mp hv) a))
      have := card_le_card this
      rw [card_range,cardI] at this; omega
  have km : k < m := by
    refine lt_of_lt_of_eq (card_lt_card (filter_ssubset.mpr ⟨x₀,mem_univ _,?_⟩)) card_univ
    simp [← hpd,pos_iff,hx₀]
  have weight (u) (hu : u < k) : 12 * (t * q (f u)) = 1 + 12 * p (f u) := by
    rw [trim_add q t,(rm _).2.2 ((first u (by omega)).mpr hu)]; ring
  have idle (u) (h : k ≤ u) (hu : u < m) : 12 * (t * q (f u)) ≤ 1 := by
    have := mt (first u hu).mp (not_lt.mpr h)
    rw [pos_iff] at this; linarith
  -- their first response weights
  let P (u : ℕ) : ℝ := if u < k then p (f u) else 0
  have Pk : P k = 0 := if_neg (lt_irrefl k)
  have Pu {u} (hu : u < k) : P u = p (f u) := if_pos hu
  have one : ∑ u ∈ range k, P u = 1 := by
    rw [← hp.2,sum_congr rfl fun u hu => Pu (mem_range.mp hu)]
    refine (sum_kept (fun u hu v hv => inj u (by omega) v (by omega)) p fun x hx => ?_).symm
    obtain ⟨u,hu,rfl⟩ := onto x
    refine le_antisymm (not_lt.mp fun h => hx ?_) (hp.1 _)
    exact mem_image_of_mem f (mem_range.mpr ((first u hu).mp h))
  have fall (i : ℕ) : 0 ≤ step P i := by
    refine mul_nonneg (by positivity) (sub_nonneg.mpr ?_)
    by_cases h : i + 1 < k
    · rw [Pu h,Pu (by omega)]
      exact max_le_max (by linarith [mul_le_mul_of_nonneg_left (mono i (i + 1) (by omega) (by omega)) t0.le]) le_rfl
    · rw [show P (i + 1) = 0 from if_neg h]
      simp only [P]; split
      · exact hp.1 _
      · rfl
  have steps : ∑ i ∈ range k, step P i = 1 := by rw [step_sum,one,Pk]; ring
  -- a polytope for these weights gives the claim
  have finish {n : ℕ} {v : ℕ → ℝ} (hn : n ≤ m) (hv : Covered n v)
      (kept : ∀ u < n, v u = 12 * (t * q (f u)))
      (other : ∀ u, n ≤ u → u < m → 12 * (t * q (f u)) ≤ v n) :
      ∃ h ∈ hulls, ∃ (f : ℕ → A) (c : Fin h.1.size → ℝ) (σ : ℝ), 0 < σ ∧ (∀ i, 0 ≤ c i) ∧
        ∑ i, c i = 1 ∧ Retained h.1.names f q (rivals h.1 c) σ ∧ ∀ i < 4, 0 < q (f i) := by
    obtain ⟨h,hh,c,D,rfl,hD,hc,hs,e⟩ := hv
    refine ⟨h,hh,f,c,12 * t * D,by positivity,hc,hs,⟨?_,?_,?_,rivals_blank (hulls_ok h hh)⟩,?_⟩
    · exact fun u hu v hv => inj u (by omega) v (by omega)
    · intro u hu; rw [e u hu.le,kept u hu]; ring
    · intro x hx
      obtain ⟨u,hu,rfl⟩ := onto x
      have : h.1.names ≤ u := not_lt.mp fun l => hx (mem_image_of_mem f (mem_range.mpr l))
      rw [e _ le_rfl]
      linarith [mul_le_mul_of_nonneg_left (other u this hu) hD.le]
    · intro i hi
      have := (pos_iff _).mp ((first i (by omega)).mpr (by omega))
      exact pos_of_mul_pos_right (by linarith : 0 < t * q (f i)) t0.le
  have large (hv : Covered k (point k 0 fun i => step P i)) := finish km.le hv
    (fun u hu => by
      have := point_eq Pk one 1 u
      simp only [sub_self,zero_mul,one_mul] at this
      rw [weight u hu,← Pu hu]
      exact this.trans (if_pos hu))
    (fun u hu hm => by
      have := point_eq Pk one 1 k
      simp only [sub_self,zero_mul,one_mul] at this
      exact (idle u hu hm).trans_eq (this.trans (if_neg (lt_irrefl k))).symm)
  let s := 12 * (t * q (f k))
  have s0 : 0 ≤ s := mul_nonneg (by norm_num) (mul_nonneg t0.le (hq.1 _))
  have s1 : s ≤ 1 := idle k le_rfl km
  have small (hv : Covered (k + 1) (point k (fun i => (1 - s) * step P i) fun i => s * step P i)) :=
    finish (Nat.succ_le_of_lt km) hv
    (fun u hu => by
      rw [point_eq Pk one]
      split
      · next h => rw [weight u h,Pu h]
      · rw [show u = k by omega])
    (fun u hu hm => by
      rw [point_eq Pk one,if_neg (by omega)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mono k u (by omega) hm) t0.le) (by norm_num))
  have hx (i) : 0 ≤ (1 - s) * step P i := mul_nonneg (by linarith) (fall i)
  have hy (i) : 0 ≤ s * step P i := mul_nonneg s0 (fall i)
  have both : ∑ i ∈ range k, ((1 - s) * step P i + s * step P i) = 1 := by
    refine (sum_congr rfl fun _ _ => ?_).trans steps
    ring
  clear_value k P s
  interval_cases k
  · exact small (cover_four hx hy both)
  · exact small (cover_five hx hy both)
  · exact large (cover_six fall steps)
  · exact large (cover_seven fall steps)
  · exact large (cover_eight fall steps)

#print axioms common_gap
#print axioms covered
end FourRanks.Three
