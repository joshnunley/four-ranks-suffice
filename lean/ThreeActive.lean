import EarlyOutsiders
import CapThree
import PrefixForm
import Lift

/-! A profile with a large loss is decided by three candidates. This file finds
them from an optimal rival lottery and shows that the loss is the value of the
three-by-three regret matrix on those names. -/
open Finset
noncomputable section
namespace FourRanks.Solve
open Core.Insert (Permitted Localized second List3)
variable {A V : Type} [Fintype A] [DecidableEq A] [Fintype V] {rank : V → A → ℕ} {v : V → ℝ}
  {S : Finset A} {g h : ℝ}

/-- The weighted ballots are full rankings or report four places, and h is the
paper's threshold: 18/65 for full rankings and 0.27821 otherwise. -/
structure Setting (rank : V → A → ℕ) (v : V → ℝ) (h : ℝ) : Prop where
  weights : lottery v
  allowed : ∀ i, Permitted (rank i)
  threshold : h = 27821/100000 ∨ h = 18/65 ∧ ∀ i, Function.Injective (rank i)

omit [Fintype A] [DecidableEq A] in
theorem Setting.low (s : Setting rank v h) : 18/65 ≤ h := by
  rcases s.threshold with e|⟨e,_⟩
  · rw [e]; norm_num
  · exact e.ge

omit [Fintype A] [DecidableEq A] in
theorem Setting.high (s : Setting rank v h) : h ≤ 27821/100000 := by
  rcases s.threshold with e|⟨e,_⟩
  · exact e.le
  · rw [e]; norm_num

/-- An average is reached by some term of positive weight. -/
theorem some_term {I : Type} [Fintype I] {w x : I → ℝ} (hw : lottery w) {b : ℝ}
    (h : b ≤ ∑ i, w i * x i) : ∃ i, 0 < w i ∧ b ≤ x i := by
  by_contra! n
  have nn (i) : 0 ≤ w i * (b - x i) := by
    rcases (hw.1 i).eq_or_lt with e|p
    · rw [← e,zero_mul]
    · exact mul_nonneg p.le (sub_nonneg.mpr (n i p).le)
  have zero : ∑ i, w i * (b - x i) = 0 := by
    refine le_antisymm ?_ (sum_nonneg fun i _ => nn i)
    simp only [mul_sub,sum_sub_distrib,← sum_mul,hw.2]
    linarith
  have all (i) : w i = 0 := by
    have := (sum_eq_zero_iff_of_nonneg fun i _ => nn i).mp zero i (mem_univ i)
    rcases (hw.1 i).eq_or_lt with e|p
    · exact e.symm
    · exact absurd this (mul_pos p (sub_pos.mpr (n i p))).ne'
  have := hw.2
  simp [all] at this

theorem Setting.localize (s : Setting rank v h) {q : A → ℝ} {t : ℝ} (hq : lottery q) (ht : 0 < t)
    (hp : lottery (cut q t)) (hb : h ≤ form (matrix rank v) q (cut q t)) : Localized q t := by
  rw [form_average] at hb
  obtain ⟨i,_,hi⟩ := some_term s.weights hb
  rcases s.threshold with e|⟨e,inj⟩
  · rcases s.allowed i with inj|⟨_,rep⟩
    · exact localize_full inj hq ht hp (le_trans (by rw [e]; norm_num) hi)
    · exact localize_four rep hq ht hp (e ▸ hi)
  · exact localize_full (inj i) hq ht hp (e ▸ hi)

/-- Weight of the ballots with a name outside S in the first two places. -/
def earlyShare (rank : V → A → ℕ) (v : V → ℝ) (S : Finset A) : ℝ := ∑ i, v i * early S (rank i)

/-- Weight of the ballots that start with a name outside S. -/
def outerShare (rank : V → A → ℕ) (v : V → ℝ) (S : Finset A) : ℝ := ∑ i, v i * outer S (rank i)

/-- What the second response says about early outsiders. -/
structure Few (rank : V → A → ℕ) (v : V → ℝ) (g h : ℝ) (S : Finset A) : Prop where
  size : S.card = 3
  saved : (g - 274/1000) * earlyShare rank v S ≤ g - loss rank v
  saved_full : (∀ i, Function.Injective (rank i)) →
    (g - 267/1000) * earlyShare rank v S + 23/1000 * outerShare rank v S ≤ g - loss rank v
  outside : 73/300 + (1/2 - 73/300) * earlyShare rank v S + 1/2 * outerShare rank v S < h
  rare : earlyShare rank v S < 1/8
  margin : 1/8 < h - earlyShare rank v S

theorem share_range (hv : lottery v) (S : Finset A) :
    0 ≤ outerShare rank v S ∧ outerShare rank v S ≤ earlyShare rank v S :=
  ⟨sum_nonneg fun i _ => mul_nonneg (hv.1 i) (outer_range S _).1,
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (outer_range S _).2.1 (hv.1 i)⟩

theorem Setting.few [Nonempty A] (s : Setting rank v h) (hg : Core.Sharp g) (big : h ≤ loss rank v) :
    ∃ S : Finset A, Few rank v g h S := by
  obtain ⟨_,q,_,hq,_,ge⟩ := saddle (matrix rank v)
  rw [← loss_value s.weights] at ge
  have pays {p : A → ℝ} (hp : lottery p) : loss rank v ≤ form (matrix rank v) q p := le_form hp ge
  obtain ⟨t,⟨ht,hc⟩,_⟩ := scale_exists hq
  have loc := s.localize hq ht hc (big.trans (pays hc))
  obtain ⟨p,ready,_,hb⟩ := second hg hq ht hc loc
  refine ⟨active q t,?_⟩
  set S := active q t with hS
  have average (c d : ℝ) (h : ∀ i, form (entry (rank i)) q p ≤
      g - c * early S (rank i) - d * outer S (rank i)) :
      c * earlyShare rank v S + d * outerShare rank v S ≤ g - loss rank v := by
    have a := pays ready.play
    rw [form_average] at a
    have b := a.trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (s.weights.1 i))
    have e : ∑ i, v i * (g - c * early S (rank i) - d * outer S (rank i)) =
        g - c * earlyShare rank v S - d * outerShare rank v S := by
      have : ∀ i, v i * (g - c * early S (rank i) - d * outer S (rank i)) =
          v i * g - c * (v i * early S (rank i)) - d * (v i * outer S (rank i)) := fun i => by ring
      simp only [this,sum_sub_distrib,← mul_sum,← sum_mul,s.weights.2,one_mul,earlyShare,outerShare]
    linarith
  have saved := average (g - 274/1000) 0 fun i => by
    have := saving hg loc.1 (hb _ (s.allowed i).late)
    linarith
  have full (inj : ∀ i, Function.Injective (rank i)) := average (g - 267/1000) (23/1000) fun i =>
    saving_full (inj i) hg loc.1 (hb _ (s.allowed i).late)
  obtain ⟨o0,oe⟩ := share_range (rank := rank) s.weights S
  have gl := hg.low
  have gh := hg.high
  have small : 73/300 + (1/2 - 73/300) * earlyShare rank v S + 1/2 * outerShare rank v S < h ∧
      earlyShare rank v S < 1/8 ∧ 1/8 < h - earlyShare rank v S := by
    rcases s.threshold with e|⟨e,inj⟩
    · have : 43/10000 * earlyShare rank v S ≤ 1/10000 := by
        have := mul_le_mul_of_nonneg_right (show 43/10000 ≤ g - 274/1000 by linarith) (o0.trans oe)
        linarith
      rw [e]
      refine ⟨?_,?_,?_⟩ <;> linarith
    · have := full inj
      have : 113/10000 * earlyShare rank v S + 23/1000 * outerShare rank v S ≤ 138/100000 := by
        have := mul_le_mul_of_nonneg_right (show 113/10000 ≤ g - 267/1000 by linarith) (o0.trans oe)
        linarith
      rw [e]
      refine ⟨?_,?_,?_⟩ <;> linarith
  exact ⟨loc.1,by linarith,full,small.1,small.2.1,small.2.2⟩

/-! ### The three-by-three matrix -/

variable {e : Fin 3 ↪ A} {p q : Fin 3 → ℝ}

/-- Regrets of two names sum to at most one, since only one of them is ahead. -/
theorem pair_le (hv : lottery v) (x y : A) (ne : x ≠ y) (late : ∀ i, Core.Insert.Late (rank i)) :
    matrix rank v x y + matrix rank v y x ≤ 1 := by
  rw [matrix,matrix,← sum_add_distrib,← hv.2]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_add]
  refine mul_le_of_le_one_right (hv.1 i) ?_
  rcases lt_trichotomy (Core.Insert.pos (rank i) x) (Core.Insert.pos (rank i) y) with l|l|l
  · rw [entry_above (Or.inr l),add_zero]; exact entry_le _ _ _
  · have five := late i x y ne l
    have b (a c : A) (h : 5 ≤ Core.Insert.pos (rank i) a) : entry (rank i) a c ≤ 1/2 := by
      refine (entry_pos _ a c).trans (one_div_le_one_div_of_le (by norm_num) ?_)
      exact_mod_cast (by omega : 2 ≤ Core.Insert.pos (rank i) a)
    linarith [b x y five,b y x (l ▸ five)]
  · rw [entry_above (Or.inr l),zero_add]; exact entry_le _ _ _

theorem matrix_nonneg (hv : lottery v) (x y : A) : 0 ≤ matrix rank v x y :=
  sum_nonneg fun i _ => mul_nonneg (hv.1 i) (entry_nonneg _ _ _)

theorem matrix_le (hv : lottery v) (x y : A) : matrix rank v x y ≤ 1 :=
  (sum_le_sum fun i _ => mul_le_of_le_one_right (hv.1 i) (entry_le _ _ _)).trans_eq hv.2

theorem matrix_self (rank : V → A → ℕ) (v : V → ℝ) (x : A) : matrix rank v x x = 0 :=
  sum_eq_zero fun i _ => by rw [entry_above (Or.inl rfl),mul_zero]

/-- The regret bound of a lottery survives a cap of 0.73 on its probabilities. -/
theorem capped (s : Setting rank v h) (hp : lottery p) {U : ℝ} (hU : 27/100 ≤ U)
    (hr : ∀ a, row (core (matrix rank v) e) a p ≤ U) :
    ∃ p' : Fin 3 → ℝ, lottery p' ∧ (∀ a, p' a ≤ 73/100) ∧
      ∀ a, row (core (matrix rank v) e) a p' ≤ U := by
  by_cases c : ∀ a, p a ≤ 73/100
  · exact ⟨p,hp,c,hr⟩
  push Not at c
  obtain ⟨i,hi⟩ := c
  let j := i + 1
  let k := i + 2
  have ij : i ≠ j := by simp only [j]; fin_cases i <;> decide
  have ik : i ≠ k := by simp only [k]; fin_cases i <;> decide
  have jk : j ≠ k := by simp only [j,k]; fin_cases i <;> decide
  have split (f : Fin 3 → ℝ) : ∑ a, f a = f i + f j + f k := by
    simp only [j,k]; fin_cases i <;> simp [Fin.sum_univ_three] <;> ring
  have cases (a : Fin 3) : a = i ∨ a = j ∨ a = k := by
    simp only [j,k]; fin_cases i <;> fin_cases a <;> decide
  set B := core (matrix rank v) e with hB
  have diag (a) : B a a = 0 := matrix_self rank v _
  have nn (a b) : 0 ≤ B a b := matrix_nonneg s.weights _ _
  have le (a b) : B a b ≤ 1 := matrix_le s.weights _ _
  have total := (split p).symm.trans hp.2
  have rj := hr j
  have rk := hr k
  rw [row,split,diag] at rj rk
  obtain ⟨x,y,x0,y0,xy,h₁,h₂,h₃⟩ := cap_first (le i j) (le i k) (nn j i) (nn j k) (nn k i) (nn k j)
    (pair_le s.weights _ _ (e.injective.ne jk) fun i => (s.allowed i).late) hU hi.le (hp.1 j) (hp.1 k)
    total (by linarith) (by linarith)
  let p' (a : Fin 3) : ℝ := if a = i then 73/100 else if a = j then x else y
  have p1 : p' i = 73/100 := if_pos rfl
  have p2 : p' j = x := by simp [p',ij.symm]
  have p3 : p' k = y := by simp [p',ik.symm,jk.symm]
  refine ⟨p',⟨fun a => ?_,?_⟩,fun a => ?_,fun a => ?_⟩
  · rcases cases a with rfl|rfl|rfl
    · rw [p1]; norm_num
    · rw [p2]; exact x0
    · rw [p3]; exact y0
  · rw [split,p1,p2,p3]; linarith
  · rcases cases a with e|e|e
    · rw [e,p1]
    · rw [e,p2]; linarith
    · rw [e,p3]; linarith
  · rw [row,split,p1,p2,p3]
    rcases cases a with e|e|e
    · rw [e,diag]; linarith
    · rw [e,diag]; linarith
    · rw [e,diag]; linarith

/-- Rival lotteries on three names that guarantee the threshold are balanced. -/
theorem Setting.balanced (s : Setting rank v h) (hq : lottery q)
    (hb : ∀ b, h ≤ col (core (matrix rank v) e) q b) (a : Fin 3) : 11/50 < q a ∧ q a < 11/25 := by
  have hQ := lift_lottery (e := e) hq
  obtain ⟨t,⟨ht,hc⟩,_⟩ := scale_exists hQ
  have out {x} (hx : x ∉ univ.map e) : cut (lift e q) t x = 0 := by
    rw [cut,lift_out hx,mul_zero]; norm_num
  have shape : cut (lift e q) t = lift e fun a => cut (lift e q) t (e a) := by
    funext x
    by_cases hx : x ∈ univ.map e
    · obtain ⟨a,_,rfl⟩ := mem_map.mp hx; rw [lift_at]
    · rw [out hx,lift_out hx]
  have low : lottery fun a => cut (lift e q) t (e a) := by
    refine ⟨fun a => hc.1 _,?_⟩
    have := lift_sum e (fun a => cut (lift e q) t (e a)) fun _ => 1
    rw [← shape] at this
    simpa [hc.2] using this.symm
  have loc := s.localize hQ ht hc (by rw [shape,lift_form]; exact le_form low hb)
  have sub : active (lift e q) t ⊆ univ.map e := fun x hx => by
    by_contra n
    exact absurd (mem_filter.mp hx).2 (by rw [out n]; exact lt_irrefl _)
  have all : active (lift e q) t = univ.map e :=
    eq_of_subset_of_card_le sub (by rw [loc.1,card_map]; simp)
  have mass : ∑ x ∈ active (lift e q) t, lift e q x = 1 := by
    rw [all,sum_map]; simp only [lift_at]; exact hq.2
  have := (loc.2 (e a)).1 (all ▸ mem_map_of_mem e (mem_univ a))
  rwa [mass,div_one,lift_at] at this

/-- The loss is decided by the three-by-three matrix, and every other column
is strictly worse for the winner lottery. -/
structure Decided (rank : V → A → ℕ) (v : V → ℝ) (e : Fin 3 ↪ A) : Prop where
  value : gameValue (core (matrix rank v) e) = loss rank v
  balanced : ∀ q, lottery q → (∀ b, loss rank v ≤ col (core (matrix rank v) e) q b) →
    ∀ a, 11/50 < q a ∧ q a < 11/25
  outside : ∀ q, lottery q → (∀ b, loss rank v ≤ col (core (matrix rank v) e) q b) →
    ∀ x ∉ univ.map e, loss rank v < col (matrix rank v) (lift e q) x

theorem Setting.decided [Nonempty A] (s : Setting rank v h) (hg : Core.Sharp g) (big : h ≤ loss rank v)
    (few : Few rank v g h (univ.map e)) : Decided rank v e := by
  set B := core (matrix rank v) e with hB
  set S := univ.map e with hS
  have low := s.low
  have gl := hg.low
  have gh := hg.high
  -- the smaller matrix has at least the value of the whole one
  have ge : loss rank v ≤ gameValue B := by
    by_contra! lt
    obtain ⟨p,_,hp,_,hr,_⟩ := saddle B
    obtain ⟨p',hp',cap,hr'⟩ := capped s hp (le_max_right (gameValue B) (27/100))
      fun a => (hr a).trans (le_max_left _ _)
    have hP := lift_lottery (e := e) hp'
    have capP (x) : lift e p' x ≤ 73/100 := by
      by_cases hx : x ∈ S
      · obtain ⟨a,_,rfl⟩ := mem_map.mp hx; rw [lift_at]; exact cap a
      · rw [lift_out hx]; norm_num
    have rows (x) : row (matrix rank v) x (lift e p') < loss rank v := by
      by_cases hx : x ∈ S
      · obtain ⟨a,_,rfl⟩ := mem_map.mp hx
        rw [lift_row]
        exact (hr' a).trans_lt (max_lt lt (by linarith))
      · refine lt_of_le_of_lt ?_ (few.outside.trans_le big)
        rw [row_average']
        refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (outside_row (s.allowed i).late few.size
          hP (fun x hx => lift_out hx) capP hx) (s.weights.1 i)).trans_eq ?_
        have : ∀ i, v i * (73/300 + (1/2 - 73/300) * early S (rank i) + 1/2 * outer S (rank i)) =
            v i * (73/300) + (1/2 - 73/300) * (v i * early S (rank i)) +
              1/2 * (v i * outer S (rank i)) := fun i => by ring
        simp only [this,sum_add_distrib,← mul_sum,← sum_mul,s.weights.2,one_mul,earlyShare,outerShare]
    obtain ⟨x,hx⟩ : ∃ x, loss rank v ≤ row (matrix rank v) x (lift e p') := by
      obtain ⟨x,_,hx⟩ := exists_max_image univ (fun x => row (matrix rank v) x (lift e p')) univ_nonempty
      refine ⟨x,?_⟩
      rw [loss_value s.weights]
      exact value_le hP fun a => hx a (mem_univ a)
    exact absurd (rows x) (not_lt.mpr hx)
  have balanced (q) (hq : lottery q) (hb : ∀ b, loss rank v ≤ col B q b) (a) : 11/50 < q a ∧ q a < 11/25 :=
    s.balanced hq (fun b => big.trans (hb b)) a
  have outside (q) (hq : lottery q) (hb : ∀ b, loss rank v ≤ col B q b) (x) (hx : x ∉ S) :
      2887/10000 ≤ col (matrix rank v) (lift e q) x := by
    rw [col_average]
    have := sum_le_sum fun i (_ : i ∈ univ) => mul_le_mul_of_nonneg_left (outside_col (s.allowed i).late
      few.size (lift_lottery (e := e) hq).1 (fun x hx => lift_out hx) (fun x hx => by
        obtain ⟨a,_,rfl⟩ := mem_map.mp hx
        rw [lift_at]; exact (balanced q hq hb a).1.le) hx) (s.weights.1 i)
    refine le_trans ?_ this
    have : ∀ i, v i * (33/100 * (1 - early S (rank i))) = 33/100 * v i -
        33/100 * (v i * early S (rank i)) := fun i => by ring
    simp only [this,sum_sub_distrib,← mul_sum,s.weights.2]
    have := few.rare
    unfold earlyShare at this
    linarith
  -- the optimal rivals of the smaller matrix guarantee its value everywhere
  obtain ⟨_,q,_,hq,_,hc⟩ := saddle B
  have hb (b) : loss rank v ≤ col B q b := ge.trans (hc b)
  have cols {β : ℝ} (h₁ : β ≤ gameValue B) (h₂ : β ≤ 2887/10000) (x) :
      β ≤ col (matrix rank v) (lift e q) x := by
    by_cases hx : x ∈ S
    · obtain ⟨b,_,rfl⟩ := mem_map.mp hx
      rw [lift_col]; exact h₁.trans (hc b)
    · exact h₂.trans (outside q hq hb x hx)
  have top (β : ℝ) (h₁ : β ≤ gameValue B) (h₂ : β ≤ 2887/10000) : β ≤ loss rank v := by
    rw [loss_value s.weights]; exact le_value (lift_lottery hq) (cols h₁ h₂)
  have small : loss rank v < 2887/10000 := by
    have := loss_le_of_response s.weights (Core.Insert.common rank hg s.allowed)
    linarith
  have eq : gameValue B = loss rank v := by
    refine le_antisymm ?_ ge
    have := top (min (gameValue B) (2887/10000)) (min_le_left _ _) (min_le_right _ _)
    rcases min_choice (gameValue B) (2887/10000) with e|e <;> rw [e] at this
    · exact this
    · linarith
  exact ⟨eq,balanced,fun q hq hb x hx => small.trans_le (outside q hq hb x hx)⟩

#print axioms Setting.few
#print axioms Setting.decided
end FourRanks.Solve
