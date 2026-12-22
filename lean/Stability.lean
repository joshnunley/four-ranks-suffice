import Irrational
import FourRanksFinite
import NearMaximum

/-! Stability. A profile whose loss is within ε of the sharp constant consists,
up to a fraction O(ε) of its ballots, of ballots that start with AC, BC or CB
for three names A, B and C, and the frequencies of these three pairs are within
O(√ε) of the limiting ones. Conversely such a profile loses that much. The
constants are explicit and do not depend on the numbers of names or voters. -/
open Finset
noncomputable section
namespace FourRanks
open Core (orders K win D Z Triangle Sharp vec vec6)
open Core.Insert (pos pos_one pos_eq Late Permitted)
open Solve
variable {A V : Type} [Fintype A] [DecidableEq A] [Fintype V] {rank : V → A → ℕ} {v : V → ℝ}
  {r : A → ℕ} {e : Fin 3 ↪ A} {a b c g : ℝ}

/-- The ballot starts with the first two names of order j. The orders 0, 1 and 2
start with AC, BC and CB, where A, B and C are the names e 0, e 1 and e 2. -/
def Begins (e : Fin 3 ↪ A) (r : A → ℕ) (j : Fin 6) : Prop :=
  ∀ x, orders j x ≤ 2 → pos r (e x) = orders j x

instance (e : Fin 3 ↪ A) (r : A → ℕ) (j : Fin 6) : Decidable (Begins e r j) := by
  unfold Begins; infer_instance

/-- Weight of the ballots that start with the first two names of order j. -/
def startShare (rank : V → A → ℕ) (v : V → ℝ) (e : Fin 3 ↪ A) (j : Fin 6) : ℝ :=
  ∑ i, v i * if Begins e (rank i) j then 1 else 0

/-- The orders ACB, BCA and CBA. -/
def main3 (i : Fin 3) : Fin 6 := i.castLE (by norm_num)

/-- Weight of the ballots that start with none of AC, BC and CB. -/
def otherShare (rank : V → A → ℕ) (v : V → ℝ) (e : Fin 3 ↪ A) : ℝ :=
  1 - ∑ i, startShare rank v e (main3 i)

theorem first_two (j : Fin 6) : ∃ x y, orders j x = 1 ∧ orders j y = 2 := by revert j; decide

theorem Begins.clean {j : Fin 6} (h : Begins e r j) : Clean (univ.map e) r := by
  obtain ⟨x,y,hx,hy⟩ := first_two j
  exact ⟨e x,mem_map_of_mem e (mem_univ x),e y,mem_map_of_mem e (mem_univ y),
    (h x (by omega)).trans hx,(h y (by omega)).trans hy⟩

theorem clean_begins (h : Clean (univ.map e) r) : ∃ j, Begins e r j := by
  obtain ⟨i,hi,j,hj,h₁,h₂⟩ := h
  obtain ⟨a,_,rfl⟩ := mem_map.mp hi
  obtain ⟨b,_,rfl⟩ := mem_map.mp hj
  have ne : a ≠ b := fun k => by rw [k] at h₁; omega
  have : ∀ a b : Fin 3, a ≠ b → ∃ j, ∀ x, orders j x ≤ 2 →
      x = a ∧ orders j x = 1 ∨ x = b ∧ orders j x = 2 := by decide
  obtain ⟨j,hj⟩ := this a b ne
  refine ⟨j,fun x hx => ?_⟩
  rcases hj x hx with ⟨rfl,k⟩|⟨rfl,k⟩
  · exact h₁.trans k.symm
  · exact h₂.trans k.symm

theorem Begins.unique (hr : Late r) {j k : Fin 6} (h : Begins e r j) (h' : Begins e r k) : j = k := by
  by_contra n
  have : ∀ j k : Fin 6, j ≠ k → ∃ x y, orders j x ≤ 2 ∧ orders k y ≤ 2 ∧ orders j x = orders k y ∧ x ≠ y := by
    decide
  obtain ⟨x,y,hx,hy,eq,ne⟩ := this j k n
  have p := h x hx
  exact ne (e.injective (apart hr (by omega) ((p.trans eq).trans (h' y hy).symm)))

/-- The entries among the three names are those of the order. -/
theorem Begins.entries (hr : Late r) {j : Fin 6} (h : Begins e r j) (a b : Fin 3) :
    entry r (e a) (e b) = entry (orders j) a b := by
  obtain ⟨x,y,hx,hy⟩ := first_two j
  have p (z) : pos (orders j) z = orders j z := Core.top_counts j z
  have m (a) := mem_map_of_mem e (mem_univ a)
  rw [Clean.entries hr (card_names e) (m x) (m y) ((h x (by omega)).trans hx)
      ((h y (by omega)).trans hy) (m a) (m b),
    Clean.entries (S := univ) (orders_late j) (by simp) (mem_univ x) (mem_univ y) ((p x).trans hx)
      ((p y).trans hy) (mem_univ a) (mem_univ b)]
  simp only [e.injective.eq_iff]

/-- Each ballot starts with one of the six pairs or has an early outsider. -/
theorem begins_total (hr : Late r) :
    ∑ j, (if Begins e r j then (1 : ℝ) else 0) = 1 - early (univ.map e) r := by
  by_cases c : Clean (univ.map e) r
  · obtain ⟨j,hj⟩ := clean_begins c
    rw [early_clean c,sum_eq_single j (fun k _ ne => if_neg fun h => ne (h.unique hr hj)) (by simp),if_pos hj]
    norm_num
  · rw [early_other c,sum_eq_zero fun j _ => if_neg fun h => c h.clean]; norm_num

theorem share_total (hv : lottery v) (late : ∀ i, Late (rank i)) :
    ∑ j, startShare rank v e j = 1 - earlyShare rank v (univ.map e) := by
  simp only [startShare]
  rw [sum_comm]
  simp only [← mul_sum,begins_total (late _),mul_sub,mul_one,sum_sub_distrib,hv.2,earlyShare]

theorem share_nonneg (hv : lottery v) (e : Fin 3 ↪ A) (j : Fin 6) : 0 ≤ startShare rank v e j :=
  sum_nonneg fun i _ => mul_nonneg (hv.1 i) (by split <;> norm_num)

/-- The regrets among the three names come from the six pairs, up to the early outsiders. -/
theorem core_between (hv : lottery v) (late : ∀ i, Late (rank i)) (a b : Fin 3) :
    matrix orders (startShare rank v e) a b ≤ core (matrix rank v) e a b ∧
      core (matrix rank v) e a b ≤ matrix orders (startShare rank v e) a b +
        earlyShare rank v (univ.map e) := by
  have flip : matrix orders (startShare rank v e) a b =
      ∑ i, v i * ∑ j, (if Begins e (rank i) j then 1 else 0) * entry (orders j) a b := by
    simp only [matrix,startShare,sum_mul,mul_sum]
    rw [sum_comm]; simp only [mul_assoc]
  have each (i) : ∑ j, (if Begins e (rank i) j then (1 : ℝ) else 0) * entry (orders j) a b ≤
        entry (rank i) (e a) (e b) ∧ entry (rank i) (e a) (e b) ≤
      ∑ j, (if Begins e (rank i) j then (1 : ℝ) else 0) * entry (orders j) a b + early (univ.map e) (rank i) := by
    by_cases c : Clean (univ.map e) (rank i)
    · obtain ⟨j,hj⟩ := clean_begins c
      have : ∑ j, (if Begins e (rank i) j then (1 : ℝ) else 0) * entry (orders j) a b =
          entry (rank i) (e a) (e b) := by
        rw [sum_eq_single j (fun k _ ne => by rw [if_neg fun h => ne (h.unique (late i) hj),zero_mul])
          (by simp),if_pos hj,one_mul,hj.entries (late i)]
      rw [this,early_clean c]; simp
    · have : ∑ j, (if Begins e (rank i) j then (1 : ℝ) else 0) * entry (orders j) a b = 0 :=
        sum_eq_zero fun j _ => by rw [if_neg fun h => c h.clean,zero_mul]
      rw [this,early_other c,zero_add]
      exact ⟨entry_nonneg _ _ _,entry_le _ _ _⟩
  rw [flip]
  constructor
  · exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (each i).1 (hv.1 i)
  · rw [earlyShare,← sum_add_distrib]
    simp only [← mul_add]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (each i).2 (hv.1 i)

/-- The payoffs of the six orders against rival weights a, b, c. -/
theorem orders_col (w : Fin 6 → ℝ) (a b c : ℝ) (y : Fin 3) :
    col (matrix orders w) (vec a b c) y = ∑ j, w j * K a b c j y := by
  rw [← Core.ballot_matrix]
  simp only [col,matrix,ballotGame,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring

theorem K_range (t : Triangle a b c) (j : Fin 6) (y : Fin 3) : 0 ≤ K a b c j y ∧ K a b c j y ≤ 1 := by
  have := t.low; have := t.ab; have := t.bc; have := t.total
  fin_cases j <;> fin_cases y <;> simp [K,vec,vec6] <;> constructor <;> linarith

theorem six_split (f : Fin 6 → ℝ) : ∑ j, f j = ∑ i, f (main3 i) + (f 3 + f 4 + f 5) := by
  have : ∑ i, f (main3 i) = f 0 + f 1 + f 2 := Fin.sum_univ_three _
  rw [Fin.sum_univ_six,this]; ring

/-- Three names whose sorted rival weights guarantee the loss. -/
structure Rivals (rank : V → A → ℕ) (v : V → ℝ) (g : ℝ) (e : Fin 3 ↪ A) (a b c : ℝ) : Prop where
  triangle : Triangle a b c
  cols : ∀ y, loss rank v ≤ col (core (matrix rank v) e) (vec a b c) y
  early : earlyShare rank v (univ.map e) ≤ 233 * (g - loss rank v)

/-- The structure theorem provides the names. -/
theorem rivals_exist [Nonempty A] (hg : Sharp g) (hv : lottery v) (allowed : ∀ i, Permitted (rank i))
    (big : 27821/100000 ≤ loss rank v) : ∃ e a b c, Rivals rank v g e a b c := by
  have low := hg.low
  have s : Setting rank v (27821/100000) := ⟨hv,allowed,Or.inl rfl⟩
  obtain ⟨T,few⟩ := s.few hg big
  obtain ⟨e₀,rfl⟩ : ∃ e : Fin 3 ↪ A, univ.map e = T := by
    have eq := T.equivFinOfCardEq few.size
    refine ⟨eq.symm.toEmbedding.trans (Function.Embedding.subtype _),?_⟩
    ext x
    simp only [mem_map,mem_univ,true_and,Function.Embedding.trans_apply,Equiv.coe_toEmbedding,
      Function.Embedding.subtype_apply]
    exact ⟨fun ⟨a,h⟩ => h ▸ (eq.symm a).2,fun h => ⟨eq ⟨x,h⟩,by simp⟩⟩
  have d := s.decided hg big few
  obtain ⟨_,q,_,hq,_,hc⟩ := saddle (core (matrix rank v) e₀)
  rw [d.value] at hc
  -- sort the names by weight
  let σ := Tuple.sort fun i => - q i
  have mono : Monotone fun i => - q (σ i) := Tuple.monotone_sort fun i => - q i
  let e : Fin 3 ↪ A := σ.toEmbedding.trans e₀
  have names : univ.map e = univ.map e₀ := by
    ext x; simp only [mem_map,mem_univ,true_and]
    exact ⟨fun ⟨a,h⟩ => ⟨σ a,h⟩,fun ⟨a,h⟩ => ⟨σ.symm a,by simpa [e] using h⟩⟩
  have shape : vec (q (σ 0)) (q (σ 1)) (q (σ 2)) = fun i => q (σ i) := by funext i; fin_cases i <;> rfl
  refine ⟨e,q (σ 0),q (σ 1),q (σ 2),⟨?_,?_,?_,?_⟩,fun y => ?_,?_⟩
  · rw [← Fin.sum_univ_three fun i => q (σ i),Equiv.sum_comp σ q]; exact hq.2
  · exact neg_le_neg_iff.mp (mono (show (0 : Fin 3) ≤ 1 by decide))
  · exact neg_le_neg_iff.mp (mono (show (1 : Fin 3) ≤ 2 by decide))
  · linarith [(d.balanced q hq hc (σ 2)).1]
  · rw [shape]
    refine (hc (σ y)).trans_eq ?_
    exact (Equiv.sum_comp σ fun i => q i * core (matrix rank v) e₀ i (σ y)).symm
  · rw [names]
    have E0 := share_range (rank := rank) hv (univ.map e₀)
    have := mul_le_mul_of_nonneg_right (show 43/10000 ≤ g - 274/1000 by linarith) (E0.1.trans E0.2)
    linarith [few.saved]

/-- The average cost of the three winners against the rival weights. -/
theorem average_cost (hv : lottery v) (late : ∀ i, Late (rank i)) (t : Triangle a b c) :
    form (core (matrix rank v) e) (vec a b c) (win a b c) ≤
      ∑ j, startShare rank v e j * row (K a b c) j (win a b c) + earlyShare rank v (univ.map e) := by
  have hp := (Core.lotteries t).2.1
  have hq := (Core.lotteries t).1
  have e₁ : ∑ j, startShare rank v e j * row (K a b c) j (win a b c) =
      form (matrix orders (startShare rank v e)) (vec a b c) (win a b c) := by
    rw [by_cols]
    simp only [orders_col,row,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun j _ => by ring
  have e₂ (E : ℝ) : E = ∑ x, ∑ y, vec a b c x * win a b c y * E := by
    simp only [mul_assoc,← mul_sum,← sum_mul,hp.2,hq.2,one_mul]
  rw [e₁]; nth_rw 1 [e₂ (earlyShare rank v (univ.map e))]
  unfold form
  simp only [← sum_add_distrib,← mul_add]
  exact sum_le_sum fun x _ => sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left (core_between hv late x y).2 (mul_nonneg (hq.1 x) (hp.1 y))

theorem K_near {ρ : ℝ} (h : NearTop g a b c ρ) (i y : Fin 3) :
    |K a b c (main3 i) y - K (topA g) (topB g) (topC g) (main3 i) y| ≤ 75 * ρ := by
  obtain ⟨a₁,a₂⟩ := abs_le.mp h.a_near
  obtain ⟨b₁,b₂⟩ := abs_le.mp h.b_near
  obtain ⟨c₁,c₂⟩ := abs_le.mp h.c_near
  have ρ0 : 0 ≤ ρ := by linarith
  rw [abs_le]
  fin_cases i <;> fin_cases y <;> simp only [K,vec,vec6,main3,Fin.castLE] <;> constructor <;> norm_num <;>
    linarith

/-- A loss within ε of the constant forces the three pairs. -/
theorem stability [Nonempty A] (hg : Sharp g) (hv : lottery v) (allowed : ∀ i, Permitted (rank i))
    (near : g - 1/10^10 ≤ loss rank v) : ∃ e : Fin 3 ↪ A,
      otherShare rank v e ≤ 10^6 * (g - loss rank v) ∧
      ∀ i, |startShare rank v e (main3 i) / (1 - otherShare rank v e) - limitShare g i| ≤
        500 * √(g - loss rank v) := by
  have low := hg.low
  have high := hg.high
  have late (i) := (allowed i).late
  have top : loss rank v ≤ g := loss_le_of_response hv (Core.Insert.common rank hg allowed)
  obtain ⟨e,a,b,c,t,cols,E1⟩ := rivals_exist hg hv allowed (by norm_num at near; linarith)
  refine ⟨e,?_⟩
  set L := loss rank v with hL
  set ε := g - L with hε
  have ε0 : 0 ≤ ε := by linarith
  have ε1 : ε ≤ 1/10^10 := by linarith
  have average := average_cost (e := e) hv late t
  have total := share_total (e := e) hv late
  have E0 := (share_range (rank := rank) hv (univ.map e)).1.trans (share_range hv _).2
  have between := core_between (e := e) hv late
  set E := earlyShare rank v (univ.map e) with hE
  set w := startShare rank v e with hw
  have w0 (j) : 0 ≤ w j := share_nonneg hv e j
  have hp := (Core.lotteries t).2.1
  have hq := (Core.lotteries t).1
  have F1 := (Core.value hg t).1
  have pays := le_form hp cols
  rw [six_split] at total average
  set O := w 3 + w 4 + w 5 with hO
  have O0 : 0 ≤ O := by linarith [w0 3,w0 4,w0 5]
  have other : otherShare rank v e = E + O := by unfold otherShare; linarith
  set F := D a b c / Z a b with hF
  -- the value of the three-name game is close to the maximum
  have three : ∑ i, w (main3 i) * row (K a b c) (main3 i) (win a b c) ≤ (1 - E - O) * F := by
    rw [show 1 - E - O = ∑ i, w (main3 i) by linarith,sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (Core.six t _) (w0 _)
  have F0 : 0 ≤ F := by
    refine le_trans ?_ (Core.six t 0)
    exact sum_nonneg fun y _ => mul_nonneg (hp.1 y) (K_range t 0 y).1
  have close : NearTop g a b c (√ε) := by
    refine near_of_value hg t (Real.sqrt_nonneg _) ?_
    rw [Real.sq_sqrt ε0]
    have : w 3 * row (K a b c) 3 (win a b c) + w 4 * row (K a b c) 4 (win a b c) +
        w 5 * row (K a b c) 5 (win a b c) ≤ O * F := by
      rw [hO,add_mul,add_mul]
      exact add_le_add_three (mul_le_mul_of_nonneg_left (Core.six t _) (w0 _))
        (mul_le_mul_of_nonneg_left (Core.six t _) (w0 _)) (mul_le_mul_of_nonneg_left (Core.six t _) (w0 _))
    have := mul_nonneg E0 F0
    linarith
  set ρ := √ε with hρ
  have ρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have ρ1 : ρ ≤ 1/10^5 := by
    rw [hρ,Real.sqrt_le_left (by norm_num)]; norm_num at ε1 ⊢; exact ε1
  have ρ2 : ε = ρ^2 := (Real.sq_sqrt ε0).symm
  have ranges := close.ranges hg ρ1
  -- the other three orders are rare
  have O1 : O ≤ 780000 * ε := by
    have : w 3 * row (K a b c) 3 (win a b c) + w 4 * row (K a b c) 4 (win a b c) +
        w 5 * row (K a b c) 5 (win a b c) ≤ O * (F - 3/10^4) := by
      rw [hO,add_mul,add_mul]
      exact add_le_add_three (mul_le_mul_of_nonneg_left (ranges.others t 3 (by decide)) (w0 _))
        (mul_le_mul_of_nonneg_left (ranges.others t 4 (by decide)) (w0 _))
        (mul_le_mul_of_nonneg_left (ranges.others t 5 (by decide)) (w0 _))
    have := mul_nonneg E0 F0
    linarith
  have η1 : E + O ≤ 10^6 * ε := by linarith
  rw [other]
  refine ⟨η1,?_⟩
  -- each winner costs nearly the same
  have upper (y) : col (core (matrix rank v) e) (vec a b c) y ≤ g + 936 * ε := by
    have sum : ∑ y, win a b c y * (col (core (matrix rank v) e) (vec a b c) y - L) ≤ 234 * ε := by
      simp only [mul_sub,sum_sub_distrib,← sum_mul,hp.2,one_mul]
      rw [← by_cols]
      have : w 3 * row (K a b c) 3 (win a b c) + w 4 * row (K a b c) 4 (win a b c) +
          w 5 * row (K a b c) 5 (win a b c) ≤ O * F := by
        rw [hO,add_mul,add_mul]
        exact add_le_add_three (mul_le_mul_of_nonneg_left (Core.six t _) (w0 _))
          (mul_le_mul_of_nonneg_left (Core.six t _) (w0 _)) (mul_le_mul_of_nonneg_left (Core.six t _) (w0 _))
      have := mul_nonneg E0 F0
      linarith
    have one := (single_le_sum (fun y _ => mul_nonneg (hp.1 y) (sub_nonneg.mpr (cols y))) (mem_univ y)).trans sum
    have := mul_le_mul_of_nonneg_right (ranges.win_low t y) (sub_nonneg.mpr (cols y))
    linarith
  -- so do the three main orders alone
  set N := 1 - (E + O) with hN
  have N1 : 99/100 ≤ N := by norm_num at ε1; linarith
  have sumN : ∑ i, w (main3 i) = N := by linarith
  have main (y) : |∑ i, w (main3 i) * K a b c (main3 i) y - g * N| ≤ 12 * 10^5 * ε := by
    have split := orders_col w a b c y
    rw [six_split] at split
    have k₃ := K_range t 3 y
    have k₄ := K_range t 4 y
    have k₅ := K_range t 5 y
    have r₀ : 0 ≤ w 3 * K a b c 3 y + w 4 * K a b c 4 y + w 5 * K a b c 5 y :=
      add_nonneg (add_nonneg (mul_nonneg (w0 3) k₃.1) (mul_nonneg (w0 4) k₄.1)) (mul_nonneg (w0 5) k₅.1)
    have r₁ : w 3 * K a b c 3 y + w 4 * K a b c 4 y + w 5 * K a b c 5 y ≤ O :=
      add_le_add_three (mul_le_of_le_one_right (w0 3) k₃.2) (mul_le_of_le_one_right (w0 4) k₄.2)
        (mul_le_of_le_one_right (w0 5) k₅.2)
    have lo : col (matrix orders w) (vec a b c) y ≤ col (core (matrix rank v) e) (vec a b c) y :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (between x y).1 (hq.1 x)
    have hi : col (core (matrix rank v) e) (vec a b c) y ≤ col (matrix orders w) (vec a b c) y + E := by
      have : col (matrix orders w) (vec a b c) y + E = ∑ x, vec a b c x * (matrix orders w x y + E) := by
        simp only [mul_add,sum_add_distrib,← sum_mul,hq.2,one_mul,col]
      rw [this]
      exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (between x y).2 (hq.1 x)
    have := cols y
    have := upper y
    have small : g * (E + O) ≤ 28/100 * (E + O) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have := mul_nonneg (show 0 ≤ g by linarith) (show 0 ≤ E + O by linarith)
    rw [abs_le]
    constructor <;> linarith
  -- compare with the maximizing weights and solve for the frequencies
  refine fun i => (recover hg (σ := 100 * ρ) (d := fun i => w (main3 i) / N - limitShare g i) (fun y => ?_) i).trans
    (by linarith)
  have z0 (i) : 0 ≤ w (main3 i) / N := div_nonneg (w0 _) (by linarith)
  have z1 : ∑ i, w (main3 i) / N = 1 := by rw [← sum_div,sumN,div_self (by linarith)]
  have first : |∑ i, w (main3 i) / N * K a b c (main3 i) y - g| ≤ 13 * ρ := by
    have e : ∑ i, w (main3 i) / N * K a b c (main3 i) y - g =
        (∑ i, w (main3 i) * K a b c (main3 i) y - g * N) / N := by
      rw [sub_div,mul_div_cancel_right₀ _ (by linarith : N ≠ 0),sum_div]
      exact congrArg (· - g) (sum_congr rfl fun i _ => by ring)
    rw [e,abs_div,abs_of_pos (by linarith : 0 < N),div_le_iff₀ (by linarith)]
    refine (main y).trans ?_
    have := mul_le_mul_of_nonneg_left ρ1 ρ0
    have := mul_le_mul_of_nonneg_left N1 ρ0
    rw [ρ2,sq]; norm_num at *; linarith
  have second : |∑ i, w (main3 i) / N * (K a b c (main3 i) y - K (topA g) (topB g) (topC g) (main3 i) y)| ≤
      75 * ρ := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ i, w (main3 i) / N * (75 * ρ) := sum_le_sum fun i _ => by
          rw [abs_mul,abs_of_nonneg (z0 i)]
          exact mul_le_mul_of_nonneg_left (K_near close i y) (z0 i)
      _ = 75 * ρ := by rw [← sum_mul,z1,one_mul]
  have lim : ∑ i, limitShare g i * K (topA g) (topB g) (topC g) (main3 i) y = g := limit_columns hg y
  have e : ∑ i : Fin 3, (w (main3 i) / N - limitShare g i) * K (topA g) (topB g) (topC g) (main3 i) y =
      (∑ i, w (main3 i) / N * K a b c (main3 i) y - g) -
        ∑ i, w (main3 i) / N * (K a b c (main3 i) y - K (topA g) (topB g) (topC g) (main3 i) y) := by
    simp only [sub_mul,mul_sub,sum_sub_distrib]
    rw [lim]; ring
  have := (abs_sub _ _).trans (add_le_add first second)
  rw [← e] at this
  exact this.trans (by linarith)

/-- Profiles close to the three pairs lose nearly as much as the constant. -/
theorem stability_converse [Nonempty A] (hg : Sharp g) (hv : lottery v) (allowed : ∀ i, Permitted (rank i))
    (e : Fin 3 ↪ A) {δ : ℝ} (d1 : δ ≤ 1/512)
    (near : ∀ i, |startShare rank v e (main3 i) / (1 - otherShare rank v e) - limitShare g i| ≤ δ) :
    g - loss rank v ≤ otherShare rank v e + 4 * δ^2 := by
  have low := hg.low
  have high := hg.high
  have late (i) := (allowed i).late
  set w := startShare rank v e with hw
  set N := 1 - otherShare rank v e with hN
  have w0 (j) : 0 ≤ w j := share_nonneg hv e j
  have sumN : ∑ i, w (main3 i) = N := by rw [hN]; unfold otherShare; ring
  have n₀ := near 0
  have n₁ := near 1
  have h := limit_holds hg
  have l₀ : limitShare g 0 = limitA g := rfl
  have l₁ : limitShare g 1 = limitB g := rfl
  rw [l₀] at n₀
  rw [l₁] at n₁
  have Np : 0 < N := by
    refine lt_of_le_of_ne (sumN ▸ sum_nonneg fun i _ => w0 _) fun k => ?_
    rw [← k,div_zero] at n₀
    have := (abs_le.mp n₀).1
    linarith [h.a_low]
  have N1 : N ≤ 1 := by
    have := share_total (e := e) hv late
    rw [six_split] at this
    have E0 := (share_range (rank := rank) hv (univ.map e)).1.trans (share_range hv _).2
    linarith [w0 3,w0 4,w0 5]
  set a := w (main3 0) / N with ha
  set b := w (main3 1) / N with hb
  have total : w (main3 2) / N = 1 - a - b := by
    rw [ha,hb,eq_sub_iff_add_eq,eq_sub_iff_add_eq,← add_div,← add_div,div_eq_one_iff_eq Np.ne',← sumN,
      Fin.sum_univ_three]; ring
  have window : Window a b := by
    obtain ⟨a₁,a₂⟩ := abs_le.mp n₀
    obtain ⟨b₁,b₂⟩ := abs_le.mp n₁
    obtain ⟨_,_,_,_,_⟩ := h
    constructor <;> linarith
  -- the three orders alone, with the conditional frequencies
  have small : g - 4 * δ^2 ≤ loss orders (mix a b) := by
    have second := h.second_order hg d1 n₀ n₁
    rw [add_sub_cancel,add_sub_cancel] at second
    refine le_trans ?_ window.lower
    have z := window.bottom
    rw [le_div_iff₀ (by linarith)]
    unfold excess at second
    nlinarith [mul_le_mul_of_nonneg_right z.le (sq_nonneg δ)]
  have δ0 : 0 ≤ δ := (abs_nonneg _).trans n₀
  have δ2 : δ^2 ≤ 1/512^2 := by
    have := pow_le_pow_left₀ δ0 d1 2
    norm_num at this ⊢; exact this
  have s : Setting orders (mix a b) (18/65) :=
    ⟨window.lottery,fun i => Or.inl fun a b k => (Core.strict_orders i).2 a b k,
      Or.inr ⟨rfl,fun i a b k => (Core.strict_orders i).2 a b k⟩⟩
  have up : loss orders (mix a b) ≤ g :=
    loss_le_of_response window.lottery (Core.Insert.common orders hg s.allowed)
  obtain ⟨_,q,_,hq,_,hc⟩ := saddle (matrix orders (mix a b))
  rw [← loss_value window.lottery] at hc
  have balanced := s.balanced (e := Function.Embedding.refl _) hq fun y => by
    refine le_trans ?_ (hc y)
    norm_num at δ2; linarith
  -- the same rivals work for the whole profile
  suffices N * loss orders (mix a b) ≤ loss rank v by
    have := mul_le_mul_of_nonneg_left small Np.le
    have := mul_le_mul_of_nonneg_right N1 (sq_nonneg δ)
    have := mul_le_mul_of_nonneg_left (show g ≤ 1 by linarith) (show 0 ≤ 1 - N by linarith)
    have : otherShare rank v e = 1 - N := by rw [hN]; ring
    linarith
  rw [loss_value (rank := rank) hv]
  refine le_value (lift_lottery (e := e) hq) fun x => ?_
  by_cases hx : x ∈ univ.map e
  · obtain ⟨y,_,rfl⟩ := mem_map.mp hx
    rw [lift_col]
    refine (mul_le_mul_of_nonneg_left (hc y) Np.le).trans ?_
    rw [col,mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (core_between (rank := rank) (e := e) hv late i y).1) (hq.1 i)
    have shape (j : Fin 3) : N * mix a b (main3 j) = w (main3 j) := by
      have e₀ : N * a = w (main3 0) := mul_div_cancel₀ _ Np.ne'
      have e₁ : N * b = w (main3 1) := mul_div_cancel₀ _ Np.ne'
      have e₂ : N * (1 - a - b) = w (main3 2) := by rw [← total]; exact mul_div_cancel₀ _ Np.ne'
      fin_cases j
      · exact e₀
      · exact e₁
      · exact e₂
    rw [matrix,matrix,six_split,six_split]
    have zero : mix a b 3 = 0 ∧ mix a b 4 = 0 ∧ mix a b 5 = 0 := ⟨rfl,rfl,rfl⟩
    rw [zero.1,zero.2.1,zero.2.2,mul_add,mul_sum]
    refine add_le_add (le_of_eq (sum_congr rfl fun j _ => by rw [← mul_assoc,shape])) ?_
    simp only [zero_mul,add_zero,mul_zero]
    exact add_nonneg (add_nonneg (mul_nonneg (w0 3) (entry_nonneg _ _ _)) (mul_nonneg (w0 4) (entry_nonneg _ _ _)))
      (mul_nonneg (w0 5) (entry_nonneg _ _ _))
  · rw [col_average]
    have out := sum_le_sum fun i (_ : i ∈ univ) => mul_le_mul_of_nonneg_left (outside_col (late i)
      (card_names e) (lift_lottery (e := e) hq).1 (fun x hx => lift_out hx) (fun x hx => by
        obtain ⟨a,_,rfl⟩ := mem_map.mp hx
        rw [lift_at]; exact (balanced a).1.le) hx) (hv.1 i)
    refine le_trans ?_ out
    have : ∀ i, v i * (33/100 * (1 - early (univ.map e) (rank i))) =
        33/100 * v i - 33/100 * (v i * early (univ.map e) (rank i)) := fun i => by ring
    simp only [this,sum_sub_distrib,← mul_sum,hv.2]
    have E := share_total (e := e) hv late
    rw [six_split,sumN] at E
    unfold earlyShare at E
    have := mul_le_mul_of_nonneg_left (up.trans (by linarith : g ≤ 33/100)) Np.le
    linarith [w0 3,w0 4,w0 5]

/-- The profiles that attain the constant. -/
theorem sharp_profiles [Nonempty A] (hg : Sharp g) (hv : lottery v) (allowed : ∀ i, Permitted (rank i)) :
    loss rank v = g ↔ ∃ e : Fin 3 ↪ A, ∀ i, startShare rank v e (main3 i) = limitShare g i := by
  have top : loss rank v ≤ g := loss_le_of_response hv (Core.Insert.common rank hg allowed)
  have one : ∑ i, limitShare g i = 1 := by
    rw [Fin.sum_univ_three]; simp only [limitShare,vec]; norm_num
  constructor
  · intro eq
    obtain ⟨e,h₁,h₂⟩ := stability hg hv allowed (by rw [eq]; norm_num)
    rw [eq,sub_self,mul_zero] at h₁
    simp only [eq,sub_self,Real.sqrt_zero,mul_zero] at h₂
    have zero : otherShare rank v e = 0 := by
      refine le_antisymm h₁ ?_
      have := share_total (e := e) hv fun i => (allowed i).late
      rw [six_split] at this
      have E0 := (share_range (rank := rank) hv (univ.map e)).1.trans (share_range hv _).2
      have w0 (j) := share_nonneg (rank := rank) hv e j
      unfold otherShare; linarith [w0 3,w0 4,w0 5]
    refine ⟨e,fun i => ?_⟩
    have := abs_nonpos_iff.mp (h₂ i)
    rw [zero,sub_zero,div_one] at this
    linarith
  · rintro ⟨e,h⟩
    have zero : otherShare rank v e = 0 := by
      unfold otherShare; rw [sum_congr rfl fun i _ => h i,one,sub_self]
    have := stability_converse hg hv allowed e (δ := 0) (by norm_num) fun i => by
      rw [zero,h i]; simp
    rw [zero] at this
    linarith

variable {m n : ℕ}

/-- In a large electorate the worst full profiles have no other ballots, and each
of the three counts is within a constant of its limiting value. -/
theorem large_profiles (hg : Sharp g) (hm : 3 ≤ m) (hn : 10^6 < n) {rank : Fin n → Fin m → ℕ}
    (inj : ∀ i, Function.Injective (rank i)) (top : loss rank (equal n) = worst (m := m) Function.Injective n) :
    ∃ e : Fin 3 ↪ Fin m, (∀ i, ∃ j, Begins e (rank i) (main3 j)) ∧
      ∀ j, |((univ.filter fun i => Begins e (rank i) (main3 j)).card : ℝ) - limitShare g j * n| ≤ 500 := by
  have : Nonempty (Fin m) := ⟨⟨0,by omega⟩⟩
  have np : (10:ℝ)^6 < n := by exact_mod_cast hn
  have n0 : (0:ℝ) < n := by linarith
  have hv := equal_lottery (n := n) (by omega)
  obtain ⟨r₀,r₁⟩ := rate hg hm (n := n) (by omega)
  rw [← top] at r₀ r₁
  obtain ⟨e,h₁,h₂⟩ := stability hg hv (fun i => Or.inl (inj i)) (by
    have : (1:ℝ) / n^2 ≤ 1/10^10 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    linarith)
  have share (j : Fin 6) : startShare rank (equal n) e j =
      ((univ.filter fun i => Begins e (rank i) j).card : ℝ) / n := by
    simp only [startShare,equal,mul_ite,mul_one,mul_zero]
    rw [← sum_filter,sum_const,nsmul_eq_mul]; ring
  -- the exceptional ballots are fewer than one
  have late (i) : Late (rank i) := Core.Insert.strict_late (inj i)
  set bad := univ.filter fun i => ¬ ∃ j, Begins e (rank i) (main3 j) with hbad
  have few : (bad.card : ℝ) / n = otherShare rank (equal n) e := by
    have one (i) : (∑ j : Fin 3, if Begins e (rank i) (main3 j) then (1:ℝ) else 0) = if i ∈ bad then 0 else 1 := by
      by_cases k : ∃ j, Begins e (rank i) (main3 j)
      · obtain ⟨j,hj⟩ := k
        rw [if_neg (by rw [hbad,mem_filter,not_and,not_not]; exact fun _ => ⟨j,hj⟩),sum_eq_single j (fun l _ ne => if_neg fun h =>
          ne (Fin.castLE_injective _ (h.unique (late i) hj))) (by simp),if_pos hj]
      · rw [if_pos (mem_filter.mpr ⟨mem_univ i,k⟩),sum_eq_zero fun j _ => if_neg fun h => k ⟨j,h⟩]
    have : ∑ j, startShare rank (equal n) e (main3 j) = 1 - (bad.card : ℝ) / n := by
      simp only [startShare]
      rw [sum_comm]
      simp only [← mul_sum,one]
      have : ∀ i, equal n i * (if i ∈ bad then (0:ℝ) else 1) = equal n i - if i ∈ bad then 1 / (n:ℝ) else 0 :=
        fun i => by simp only [equal]; split <;> ring
      simp only [this,sum_sub_distrib,hv.2,sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul]; ring
    unfold otherShare; linarith
  have none : bad = ∅ := by
    rw [← card_eq_zero,← Nat.lt_one_iff]
    have : (bad.card : ℝ) / n ≤ 10^6 * (1 / (n:ℝ)^2) := by
      rw [few]; exact h₁.trans (mul_le_mul_of_nonneg_left r₁ (by norm_num))
    rw [div_le_iff₀ n0] at this
    have e : 10^6 * (1 / (n:ℝ)^2) * n = 10^6 / n := by field_simp
    rw [e] at this
    have : (bad.card : ℝ) < 1 := this.trans_lt ((div_lt_one n0).mpr np)
    exact_mod_cast this
  refine ⟨e,fun i => ?_,fun j => ?_⟩
  · by_contra k
    exact absurd (none ▸ mem_filter.mpr ⟨mem_univ i,k⟩ : i ∈ (∅ : Finset (Fin n))) (notMem_empty i)
  · have h := h₂ j
    rw [← few,none,card_empty,Nat.cast_zero,zero_div,sub_zero,div_one,share] at h
    have root : √(g - loss rank (equal n)) ≤ 1 / n := by
      rw [Real.sqrt_le_left (by positivity),div_pow,one_pow]; exact r₁
    have : |((univ.filter fun i => Begins e (rank i) (main3 j)).card : ℝ) / n - limitShare g j| * n ≤ 500 := by
      have := mul_le_mul_of_nonneg_right (h.trans (mul_le_mul_of_nonneg_left root (by norm_num))) n0.le
      rwa [mul_assoc,one_div_mul_cancel n0.ne',mul_one] at this
    have e : ((univ.filter fun i => Begins e (rank i) (main3 j)).card : ℝ) - limitShare g j * n =
        (((univ.filter fun i => Begins e (rank i) (main3 j)).card : ℝ) / n - limitShare g j) * n := by
      field_simp
    rw [e,abs_mul,abs_of_pos n0]; exact this

#print axioms large_profiles
#print axioms stability
#print axioms stability_converse
#print axioms sharp_profiles
end FourRanks
