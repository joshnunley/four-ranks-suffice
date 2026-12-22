import Examples
import Model
import Remarks
import Stability
import Table
import WholeSharp

/-! The statements of the paper, in its order and under its labels. Each theorem
here restates the claim in full and takes its proof from the module that
establishes it. To compare the formalization with the paper, read this file and
the definitions of loss and worst in Loss, of entry in Ballots, and of Prefix in
LongBallots. A ballot is a function r from names to numbers with r a < r b when
a is reported above b. Unreported names are tied behind all others. -/
open Finset Matrix
noncomputable section
namespace FourRanks.Paper
open Core (Sharp Triangle orders win freq)
open Core.Insert (Prefix Bounds Electorates Program.Listed Program.Optimal Program.objective pos pos_lt
  pos_eq uniform_thresholds)
open Solve (Clean Completes Setting topTwo earlyShare outerShare prefix_permitted)

/-! ## Section 2. The model and the main results -/

/-- The sharp constant. -/
def γ : ℝ := Core.sharp_exists.choose

theorem γ_sharp : Sharp γ := Core.sharp_exists.choose_spec

/-- The largest optimal loss with n voters, m candidates and full rankings. -/
abbrev R (n m : ℕ) : ℝ := worst (m := m) Function.Injective n

/-- The largest optimal loss when only the first s places are reported. -/
abbrev Rs (s n m : ℕ) : ℝ := worst (m := m) (Prefix s) n

/-- The universal guarantee with s reported places. -/
def C (s : ℕ) : ℝ := sSup {x | ∃ n m, 0 < n ∧ 2 ≤ m ∧ Rs s n m = x}

theorem sup_eq {f : ℕ → ℕ → ℝ} {c : ℝ} (h : ∀ b, (∀ m, 2 ≤ m → ∀ n, 0 < n → f n m ≤ b) ↔ c ≤ b) :
    sSup {x | ∃ n m, 0 < n ∧ 2 ≤ m ∧ f n m = x} = c := by
  refine IsLUB.csSup_eq (isLUB_iff_le_iff.mpr fun b => ?_) ⟨_,1,2,one_pos,le_rfl,rfl⟩
  rw [← h]
  constructor
  · rintro h _ ⟨n,m,hn,hm,rfl⟩; exact h m hm n hn
  · intro h m hm n hn; exact h ⟨n,m,hn,hm,rfl⟩

/-- Bounds on worst losses are guarantees for all electorates. -/
theorem electorates_iff {m : ℕ} {kind : (Fin m → ℕ) → Prop} {b : ℝ} (hm : 0 < m) (hk : ∃ r, kind r) :
    Electorates m kind false b ↔ ∀ n, 0 < n → worst kind n ≤ b := by
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  constructor
  · exact fun h n hn => worst_le hn hk fun rank hr => (loss_iff (equal_lottery hn) false).mpr (h n hn rank hr)
  · exact fun h n hn rank hr => (loss_iff (equal_lottery hn) false).mp ((loss_le_worst hn hr).trans (h n hn))

theorem full_exists (m : ℕ) : ∃ r : Fin m → ℕ, Function.Injective r := ⟨Fin.val,Fin.val_injective⟩

theorem sup_full : sSup {x | ∃ n m, 0 < n ∧ 2 ≤ m ∧ R n m = x} = γ := by
  obtain ⟨w,_,unique,h⟩ := uniform_thresholds
  have e : γ = w := unique γ (by linarith [γ_sharp.low]) γ_sharp.zero
  refine sup_eq fun b => ?_
  rw [e,← ((h false).2 b).1]
  exact forall₂_congr fun m hm => (electorates_iff (by omega) (full_exists m)).symm

theorem sup_long {s : ℕ} (hs : 4 ≤ s) : C s = γ := by
  obtain ⟨w,_,unique,h⟩ := uniform_thresholds
  have e : γ = w := unique γ (by linarith [γ_sharp.low]) γ_sharp.zero
  refine sup_eq fun b => ?_
  rw [e,← ((h false).2 b).2 s hs]
  exact forall₂_congr fun m hm => (electorates_iff (by omega) (prefix_exists m s)).symm

/-- Theorem 1, `thm:sharp`. -/
theorem thm_sharp :
    (0 < γ ∧ 5*γ^5 + 42*γ^4 + 5348*γ^3 + 93960*γ^2 - 1728*γ - 6912 = 0 ∧
      (∀ y, 0 < y → 5*y^5 + 42*y^4 + 5348*y^3 + 93960*y^2 - 1728*y - 6912 = 0 → y = γ) ∧
      0.27830159364469009 ≤ γ ∧ γ ≤ 0.27830159364469010) ∧
    (sSup {x | ∃ n m, 0 < n ∧ 2 ≤ m ∧ R n m = x} = γ ∧ C 4 = γ ∧ C 3 = 2/7 ∧ γ < 2/7) ∧
    (∀ n m, 0 < n → 3 ≤ m → R n m = R n 3 ∧ 0 ≤ γ - R n 3 ∧ γ - R n 3 ≤ 1 / (n:ℝ)^2) ∧
    ∀ n m, 35 ≤ n → 3 ≤ m → Rs 4 n m = R n m ∧ R n m = R n 3 := by
  have low := γ_sharp.low
  have high := γ_sharp.high
  refine ⟨⟨by linarith,γ_sharp.zero,fun y hy h => Core.unique_root hy (by linarith) h γ_sharp.zero,
    le_trans (by norm_num) low,high.trans (by norm_num)⟩,
    ⟨sup_full,sup_long le_rfl,sup_eq fun b => Three.sharp_three,by linarith⟩,
    fun n m hn hm => ⟨any_field hm hn,rate γ_sharp le_rfl hn⟩,fun n m hn hm => Solve.four_places hm hn⟩

section Profiles
variable {A V : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype V] {rank : V → A → ℕ} {v : V → ℝ}

omit [Nonempty A] in
/-- Theorem 1, last sentence. Requiring utilities of total exactly one changes
no optimal loss, so all statements below hold in both models. -/
theorem thm_sharp_unit (hv : lottery v) : exactLoss rank v = loss rank v := exactLoss_eq hv

omit [DecidableEq A] [Nonempty A] in
/-- Section 2, proof of `prop:game`. Requiring that no voter gives two names the
same utility does not change what a lottery p can guarantee. -/
theorem strict_gaps {p : A → ℝ} {b : ℝ} (exactSum : Bool) :
    (∀ a u, (∀ i, admissible (rank i) (u i) ∧ Function.Injective (u i)) →
      (exactSum = true → ∀ i, ∑ x, u i x = 1) → regret v p u a ≤ b) ↔ Bounds rank v p b exactSum :=
  bounds_distinct exactSum

omit [Nonempty A] in
/-- `eq:regret` for full rankings. The number pos r a is the rank of a. -/
theorem eq_regret {r : A → ℕ} (h : Function.Injective r) (a b : A) :
    entry r a b = if pos r a < pos r b then 1 / (pos r a : ℝ) else 0 := by
  split
  · next lt => exact Solve.entry_below (fun e => by simp [e] at lt) lt.le
  · next n =>
    refine Solve.entry_above ?_
    rcases (not_lt.mp n).eq_or_lt with e|lt
    · exact Or.inl (h (pos_eq.mp e)).symm
    · exact Or.inr lt

omit [Nonempty A] in
/-- `eq:regret` for a ballot that reports e 0, ..., e (s-1) in this order. -/
theorem eq_regret_prefix {s : ℕ} {r : A → ℕ} {e : Fin s → A} (h : Reports r e) :
    (∀ i b, entry r (e i) b = if ∃ j ≤ i, e j = b then 0 else 1 / ((i:ℝ) + 1)) ∧
      ∀ a ∉ Set.range e, ∀ b, entry r a b = if b = a ∨ b ∈ Set.range e then 0 else 1 / ((s:ℝ) + 1) := by
  refine ⟨fun i b => ?_,fun a ha b => h.entry_other ha b⟩
  rw [h.entry_shown]
  simp [shown]

/-- `prop:game`. The loss is the value of the matrix game, and the optimal
lotteries are the solutions of the linear program. -/
theorem prop_game (hv : lottery v) :
    IsLeast {t | ∃ p, lottery p ∧ ∀ q, lottery q → form (matrix rank v) q p ≤ t} (loss rank v) ∧
    IsGreatest {t | ∃ q, lottery q ∧ ∀ p, lottery p → t ≤ form (matrix rank v) q p} (loss rank v) ∧
    IsLeast {t | ∃ p, lottery p ∧ ∀ a, row (matrix rank v) a p ≤ t} (loss rank v) := by
  obtain ⟨p,q,hp,hq,hr,hc⟩ := saddle (matrix rank v)
  rw [← loss_value hv] at hr hc
  exact ⟨⟨⟨p,hp,fun q' hq' => form_le hq' hr⟩,fun t ⟨p',hp',h⟩ => (le_form hp' hc).trans (h q hq)⟩,
    ⟨⟨q,hq,fun p' hp' => le_form hp' hc⟩,fun t ⟨q',hq',h⟩ => (h p hp).trans (form_le hq' hr)⟩,
    ⟨⟨p,hp,hr⟩,fun t ⟨p',hp',h⟩ => (le_form hp' hc).trans (form_le hq h)⟩⟩

/-- Algorithm 1. The program has a minimizer. Every minimizing lottery has
worst-case loss equal to the optimum, which is the optimal loss of the profile
and at most γ. -/
theorem algorithm_one (hv : lottery v) {T : V → Finset A} (listed : ∀ i, Program.Listed (rank i) (T i)) :
    (∃ p z, Program.Optimal rank T v p z) ∧ ∀ p z, Program.Optimal rank T v p z →
      lottery p ∧ Program.objective T v p z = loss rank v ∧ loss rank v ≤ γ ∧
        ∀ exactSum, Bounds rank v p (loss rank v) exactSum := by
  refine ⟨Core.Insert.Program.optimum rank T v listed hv,fun p z h => ?_⟩
  obtain ⟨hp,le,bounds,_⟩ := Core.Insert.Program.rule rank T v γ_sharp listed hv h
  have e : Program.objective T v p z = loss rank v := by
    refine le_antisymm ?_ ((loss_iff hv false).mpr ⟨p,hp,bounds false⟩)
    obtain ⟨p',_,hp',_,hr,_⟩ := saddle (matrix rank v)
    rw [← loss_value hv] at hr
    have value : Program.objective T v p' (loss rank v - ∑ i, v i * Core.Insert.Program.base (T i) p') =
        loss rank v := sub_add_cancel _ _
    rw [← value]
    exact h.2 _ _ ((Core.Insert.Program.feasible_iff rank T v listed hv p' _).mpr
      ⟨hp',fun a => (hr a).trans_eq value.symm⟩)
  exact ⟨hp,e,e ▸ le,fun z => e ▸ bounds z⟩

end Profiles

/-- Section 2. Reporting more places never increases the largest optimal loss. -/
theorem more_places {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    (∀ s t, s ≤ t → Rs t n m ≤ Rs s n m) ∧ ∀ s, R n m ≤ Rs s n m :=
  ⟨fun _ _ => worst_shorter hm hn,worst_full hm hn⟩

/-- Section 2, 100 voters: 43 ACB, 37 BCA and 20 CBA. -/
theorem hundred : loss orders (shares (Core.vec6 43 37 20 0 0 0)) = 1161/4172 := Examples.hundred_voters

/-- Section 1, ten voters: 4 ACB, 4 BCA, 1 CBA and 1 CAB. -/
theorem ten : loss orders (shares (Core.vec6 4 4 1 0 0 1)) = 32/115 := Examples.ten_voters

/-- Section 2, the prefixes ADE, BDE and CDE. -/
theorem three_can_cost_more : loss Core.Insert.Gap.ballot (equal 3) = 2/7 := Three.example_loss

/-- `lem:single`, for any kind of ballot. Losses are nonnegative, so b ≥ 0 is
no restriction. -/
theorem lem_single {m : ℕ} (hm : 0 < m) {kind : (Fin m → ℕ) → Prop} (hk : ∃ r, kind r) {b : ℝ} (hb : 0 ≤ b) :
    (∀ n, 0 < n → worst kind n ≤ b) ↔
      ∀ q, lottery q → ∃ p, lottery p ∧ ∀ r, kind r → form (entry r) q p ≤ b := by
  classical
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  constructor
  · intro h
    -- one ballot for every set of comparisons
    let sig (r : Fin m → ℕ) (x y : Fin m) : Bool := r x < r y
    let Menu := {s : Fin m → Fin m → Bool // ∃ r, kind r ∧ sig r = s}
    let menu (s : Menu) := s.2.choose
    have valid (s : Menu) : kind (menu s) := s.2.choose_spec.1
    have : Nonempty Menu := hk.elim fun r hr => ⟨⟨sig r,r,hr,rfl⟩⟩
    have covers := (Core.Insert.voters kind false b).mp ((electorates_iff hm hk).mpr h) Menu menu valid
    have answer := (integer_ballots menu hb).mp fun k hk => by
      obtain ⟨p,hp,h⟩ := covers k hk
      exact ⟨p,hp,fun a u hu => h a u hu (by simp)⟩
    intro q hq
    obtain ⟨p,hp,all⟩ := answer q hq
    refine ⟨p,hp,fun r hr => ?_⟩
    have same : entry r = entry (menu ⟨sig r,r,hr,rfl⟩) := entry_congr fun x y => by
      have := congrFun (congrFun (Exists.choose_spec (⟨r,hr,rfl⟩ : ∃ r', kind r' ∧ sig r' = sig r)).2 x) y
      simpa [sig] using this.symm
    rw [same]; exact all _
  · intro h n hn
    refine worst_le hn hk fun rank hr => loss_le_of_response (equal_lottery hn) fun q hq => ?_
    obtain ⟨p,hp,all⟩ := h q hq
    exact ⟨p,hp,fun i => all _ (hr i)⟩

/-! ## Section 3. The three-rival game -/

/-- `lem:core`. For sorted rival weights a, b, c the response win is x/Z and the
worst distribution freq is y/Z on the orders ACB, BCA and CBA. -/
theorem lem_core {a b c : ℝ} (t : Triangle a b c) :
    lottery (win a b c) ∧ lottery (freq a b c) ∧
    (∀ i, form (entry (orders i)) (Core.vec a b c) (win a b c) ≤ Core.D a b c / Core.Z a b) ∧
    ∀ p, lottery p → form (matrix orders (freq a b c)) (Core.vec a b c) p = Core.D a b c / Core.Z a b := by
  refine ⟨(Core.lotteries t).2.1,(Core.lotteries t).2.2,fun i => ?_,fun p hp => Core.cost t hp⟩
  rw [← ballot_row orders,Core.ballot_matrix]
  exact Core.six t i

/-- `lem:root`. The maximum over the triangle is γ, at one point only. -/
theorem lem_root : ∃ a b c, Triangle a b c ∧ Core.D a b c / Core.Z a b = γ ∧
    ∀ x y z, Triangle x y z → Core.D x y z / Core.Z x y ≤ γ ∧
      (Core.D x y z / Core.Z x y = γ → x = a ∧ y = b ∧ z = c) :=
  ⟨topA γ,topB γ,topC γ,top_triangle γ_sharp,top_value γ_sharp,fun _ _ _ t =>
    ⟨(Core.value γ_sharp t).1,(Core.value γ_sharp t).2.mp⟩⟩

/-- Section 3, the three distributions to five decimals: rival weights,
frequencies of ACB, BCA, CBA, and winning probabilities. -/
theorem displayed_decimals :
    (Shows (topA γ) 0.34936 ∧ Shows (topB γ) 0.34133 ∧ Shows (topC γ) 0.30931) ∧
    (Shows (limitShare γ 0) 0.43260 ∧ Shows (limitShare γ 1) 0.37256 ∧ Shows (limitShare γ 2) 0.19484) ∧
    (Shows (win (topA γ) (topB γ) (topC γ) 0) 0.35668 ∧ Shows (win (topA γ) (topB γ) (topC γ) 1) 0.34627 ∧
      Shows (win (topA γ) (topB γ) (topC γ) 2) 0.29705) := decimals γ_sharp

/-- Section 3. The constant is irrational, and no finite electorate reaches it. -/
theorem not_attained : Irrational γ ∧ ∀ n m, 0 < n → 0 < m → R n m < γ := by
  refine ⟨sharp_irrational γ_sharp,fun n m hn hm => ?_⟩
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  obtain ⟨⟨rank,inj,e⟩,_⟩ := worst_attained (m := m) hn (full_exists m)
  have s : shares (fun _ : Fin n => 1) = equal n := by funext i; simp [shares,volume,equal]
  rw [R,← e,← s]
  exact not_reached γ_sharp (fun i => Or.inl (inj i)) (by simpa [volume] using hn)

/-- `prop:round`, with the constant 1. The counts are listed in the order of orders. -/
theorem prop_round {n : ℕ} (hn : 0 < n) :
    ∃ c : Fin 6 → ℕ, voters3 c = n ∧ γ - 1 / (n:ℝ)^2 ≤ loss orders (shares c) := by
  obtain ⟨⟨c,size,e⟩,_⟩ := worst_counts hn
  exact ⟨c,size,e ▸ rounding γ_sharp hn⟩

/-! ## Section 4. Why three rivals suffice -/

section Responses
variable {A : Type} [Fintype A] [DecidableEq A] {q : A → ℝ} {t : ℝ} {r : A → ℕ}

omit [DecidableEq A] in
/-- `eq:first`. The first response cut q t has the entries max (t q - 3/25) 0. -/
theorem eq_first (hq : lottery q) : ∃! t : ℝ, 0 < t ∧ lottery (cut q t) := scale_exists hq

/-- `lem:loc`. The set active q t consists of the names with a positive first response. -/
theorem lem_loc (hq : lottery q) (ht : 0 < t) (hp : lottery (cut q t))
    (h : Function.Injective r ∧ 18/65 ≤ form (entry r) q (cut q t) ∨
      Prefix 4 r ∧ 0.27821 ≤ form (entry r) q (cut q t)) :
    (active q t).card = 3 ∧ ∀ i,
      (i ∈ active q t → 0.22 < q i / (∑ j ∈ active q t, q j) ∧ q i / (∑ j ∈ active q t, q j) < 0.44) ∧
      (i ∉ active q t → q i / (∑ j ∈ active q t, q j) ≤ 3/34) := by
  have loc : Core.Insert.Localized q t := by
    rcases h with ⟨inj,h⟩|⟨pre,h⟩
    · exact localize_full inj hq ht hp h
    · rcases prefix_permitted pre with inj|⟨D,rep⟩
      · exact localize_full inj hq ht hp (le_trans (by norm_num) h)
      · exact localize_four rep hq ht hp (le_trans (by norm_num) h)
  refine ⟨loc.1,fun i => ⟨fun hi => ?_,(loc.2 i).2⟩⟩
  obtain ⟨lo,hi⟩ := (loc.2 i).1 hi
  exact ⟨lt_of_eq_of_lt (by norm_num) lo,lt_of_lt_of_eq hi (by norm_num)⟩

/-- `lem:outside`. One lottery on the three active names answers all ballots. -/
theorem lem_outside (hq : lottery q) (ht : 0 < t) (hp : lottery (cut q t)) (loc : Core.Insert.Localized q t) :
    ∃ p, lottery p ∧ (∀ x ∉ active q t, p x = 0) ∧
      (∀ r, Function.Injective r ∨ Prefix 4 r → form (entry r) q p ≤ γ) ∧
      (∀ r, Function.Injective r → ∀ x ∉ active q t,
        (pos r x = 1 → form (entry r) q p ≤ 0.244) ∧ (pos r x = 2 → form (entry r) q p ≤ 0.267)) ∧
      ∀ r, Prefix 4 r → ∀ x ∉ active q t, pos r x ≤ 2 → form (entry r) q p ≤ 0.274 := by
  obtain ⟨p,hp,zero,all,early,four⟩ := Core.Insert.insertion_lemma γ_sharp hq ht hp loc
  refine ⟨p,hp,zero,fun r hr => all r ?_,fun r inj x hx => ⟨fun h => ?_,fun h => ?_⟩,fun r pre x hx h => ?_⟩
  · exact hr.elim Core.Insert.strict_late fun pre => (prefix_permitted pre).late
  · exact ((early r inj x hx).1 h).trans (by norm_num)
  · exact ((early r inj x hx).2 h).trans (by norm_num)
  · exact (four r (prefix_permitted pre).late x hx h).trans (by norm_num)

end Responses

/-! ## Section 5. Elections close to the worst case

Voters have arbitrary nonnegative weights v of total one. -/

section Structure
variable {A V : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype V] {rank : V → A → ℕ} {v : V → ℝ}

/-- The hypothesis of the structure theorem in either format. -/
def Close (rank : V → A → ℕ) (v : V → ℝ) : Prop :=
  (∀ i, Function.Injective (rank i)) ∧ 18/65 ≤ loss rank v ∨
    (∀ i, Prefix 4 (rank i)) ∧ 0.27821 ≤ loss rank v

omit [DecidableEq A] [Nonempty A] in
theorem Close.setting (hv : lottery v) (h : Close rank v) : ∃ h, Setting rank v h ∧ h ≤ loss rank v := by
  rcases h with ⟨inj,h⟩|⟨pre,h⟩
  · exact ⟨_,⟨hv,fun i => Or.inl (inj i),Or.inr ⟨rfl,inj⟩⟩,h⟩
  · exact ⟨_,⟨hv,fun i => prefix_permitted (pre i),Or.inl rfl⟩,le_trans (by norm_num) h⟩

/-- `thm:structure`. Three names are first or second on more than 1/8 of the
ballots each, and x / ∑ x is the only optimal lottery, where x = adj(B) 1. -/
theorem thm_structure (hv : lottery v) (close : Close rank v) :
    ∃ e : Fin 3 ↪ A, (∀ a, a ∈ univ.map e ↔ 1/8 < topTwo rank v a) ∧
      let B : Matrix (Fin 3) (Fin 3) ℝ := .of fun a b => matrix rank v (e a) (e b)
      let x := B.adjugate *ᵥ 1
      ∑ a, x a ≠ 0 ∧ loss rank v = B.det / ∑ a, x a ∧ (∀ a, 0 < x a / ∑ b, x b) ∧
        ∀ p, lottery p ∧ (∀ a, row (matrix rank v) a p ≤ loss rank v) ↔
          (∀ a, p (e a) = x a / ∑ b, x b) ∧ ∀ y ∉ univ.map e, p y = 0 := by
  obtain ⟨h,s,big⟩ := close.setting hv
  obtain ⟨e,names,_,total,value,positive,unique⟩ := Solve.structure_theorem s big γ_sharp
  refine ⟨e,names,total,value,positive,fun p => (unique p).trans ⟨?_,fun ⟨on,off⟩ => funext fun y => ?_⟩⟩
  · rintro rfl
    exact ⟨fun a => Solve.lift_at e _ a,fun y hy => Solve.lift_out hy⟩
  · by_cases hy : y ∈ univ.map e
    · obtain ⟨a,_,rfl⟩ := mem_map.mp hy
      exact (on a).trans (Solve.lift_at e (Solve.formula (Solve.sub rank v e)) a).symm
    · exact (off y hy).trans (Solve.lift_out hy).symm

/-- `eq:freq` and `eq:freq4` for the three names of the structure theorem. Here
f₁ is the weight of the ballots that start with an outsider, and f₂ the weight
of those that start with one of the three names followed by an outsider. -/
theorem eq_freq (hv : lottery v) (close : Close rank v) {S : Finset A} (hS : ∀ a, a ∈ S ↔ 1/8 < topTwo rank v a) :
    let f₁ := outerShare rank v S
    let f₂ := earlyShare rank v S - outerShare rank v S
    ((∀ i, Function.Injective (rank i)) → (γ - 0.244) * f₁ + (γ - 0.267) * f₂ ≤ γ - loss rank v) ∧
      (γ - 0.274) * (f₁ + f₂) ≤ γ - loss rank v ∧ f₁ + f₂ < 1/8 := by
  obtain ⟨h,s,big⟩ := close.setting hv
  obtain ⟨e,names,few,_⟩ := Solve.structure_theorem s big γ_sharp
  obtain rfl : S = univ.map e := by ext a; rw [hS,names]
  refine ⟨fun inj => ?_,?_,?_⟩
  · have := few.saved_full inj
    norm_num at this ⊢; linarith
  · have := few.saved
    rw [add_sub_cancel]
    norm_num at this ⊢; exact this
  · rw [add_sub_cancel]; exact few.rare

/-- Section 5. With all rankings equally frequent the only optimal lottery is
uniform, so the structure theorem needs its threshold. -/
theorem all_rankings {m : ℕ} (hm : 2 ≤ m) {p : Fin m → ℝ} (hp : lottery p) :
    (∀ a, row (matrix (everyone m) fun _ => 1 / (Fintype.card (Equiv.Perm (Fin m)) : ℝ)) a p ≤
      loss (everyone m) fun _ => 1 / (Fintype.card (Equiv.Perm (Fin m)) : ℝ)) ↔ ∀ a, p a = 1 / m :=
  everyone_uniform hm hp

/-- `thm:stab`, first part. The weight otherShare is η, startShare gives the
weights of the ballots that start with AC, BC and CB, and limitShare is μ*. -/
theorem thm_stab (hv : lottery v) (allowed : ∀ i, Function.Injective (rank i) ∨ Prefix 4 (rank i))
    (near : γ - 1/10^10 ≤ loss rank v) : ∃ e : Fin 3 ↪ A,
      otherShare rank v e ≤ 10^6 * (γ - loss rank v) ∧
      ∀ i, |startShare rank v e (main3 i) / (1 - otherShare rank v e) - limitShare γ i| ≤
        500 * √(γ - loss rank v) :=
  stability γ_sharp hv (fun i => (allowed i).elim Or.inl prefix_permitted) near

/-- `thm:stab`, converse. -/
theorem thm_stab_converse (hv : lottery v) (allowed : ∀ i, Function.Injective (rank i) ∨ Prefix 4 (rank i))
    (e : Fin 3 ↪ A) {δ : ℝ} (small : δ ≤ 1/512)
    (near : ∀ i, |startShare rank v e (main3 i) / (1 - otherShare rank v e) - limitShare γ i| ≤ δ) :
    γ - loss rank v ≤ otherShare rank v e + 4 * δ^2 :=
  stability_converse γ_sharp hv (fun i => (allowed i).elim Or.inl prefix_permitted) e small near

/-- Section 5. The weighted profiles that attain γ. -/
theorem attaining_profiles (hv : lottery v) (allowed : ∀ i, Function.Injective (rank i) ∨ Prefix 4 (rank i)) :
    loss rank v = γ ↔ ∃ e : Fin 3 ↪ A, ∀ i, startShare rank v e (main3 i) = limitShare γ i :=
  sharp_profiles γ_sharp hv fun i => (allowed i).elim Or.inl prefix_permitted

end Structure

/-- Section 5. In a worst full profile of a large electorate every ballot starts
with AC, BC or CB, and the counts are within a constant of the limiting ones. -/
theorem large_electorates {m n : ℕ} (hm : 3 ≤ m) (hn : 10^6 < n) {rank : Fin n → Fin m → ℕ}
    (inj : ∀ i, Function.Injective (rank i)) (worst_case : loss rank (equal n) = R n m) :
    ∃ e : Fin 3 ↪ Fin m, (∀ i, ∃ j, Begins e (rank i) (main3 j)) ∧
      ∀ j, |((univ.filter fun i => Begins e (rank i) (main3 j)).card : ℝ) - limitShare γ j * n| ≤ 500 :=
  large_profiles γ_sharp hm hn inj worst_case

/-! ## Section 6. Every finite electorate size -/

/-- `cor:finite`. Clean S r says that the first two names of r are in S. The
projected profile is the restriction of the ballots to the three names. -/
theorem cor_finite {m n : ℕ} (hm : 3 ≤ m) (hn : n = 3 ∨ 5 ≤ n) {rank : Fin n → Fin m → ℕ}
    (inj : ∀ i, Function.Injective (rank i)) :
    loss rank (equal n) = R n m ↔ ∃ e : Fin 3 ↪ Fin m, (∀ i, Clean (univ.map e) (rank i)) ∧
      loss (fun i => rank i ∘ e) (equal n) = R n 3 := Solve.worst_profiles hm hn inj

/-- Section 6, the finite formula. The worst loss on three names is a maximum
over count vectors. The formula cost3 / scale3 is a lower bound when the rival
weights are nonnegative, and it is exact when the loss exceeds 1/4. -/
theorem finite_formula :
    (∀ n, 0 < n → IsGreatest {x | ∃ c : Fin 6 → ℕ, voters3 c = n ∧ loss orders (shares c) = x} (R n 3)) ∧
    ∀ c : Fin 6 → ℕ, ((∀ a, 0 ≤ rival c a) → 0 < scale3 c → (cost3 c : ℝ) / scale3 c ≤ loss orders (shares c)) ∧
      (0 < voters3 c → 1/4 < loss orders (shares c) →
        (∀ a, 0 < rival c a) ∧ 0 < scale3 c ∧ loss orders (shares c) = (cost3 c : ℝ) / scale3 c) :=
  ⟨fun _ hn => worst_counts hn,fun _ => ⟨formula_le,formula_eq⟩⟩

/-- Section 6, integer profiles close to the bound. -/
theorem integer_profiles {n : ℕ} (hn : n = 3 ∨ 5 ≤ n) : 18/65 ≤ R n 3 := three_large hn

/-- Table 1 and its complete version for 3 to 100 voters. Each row lists the
worst loss for every m ≥ 3 and an electorate that attains it. -/
theorem table_values :
    (∀ n ∈ List.range' 3 98, ∃ r ∈ Table.table, r.voters = n) ∧
    ∀ r ∈ Table.table, (∀ m, 3 ≤ m → R r.voters m = (r.num : ℝ) / r.den) ∧ voters3 r.counts = r.voters ∧
      loss orders (shares r.counts) = (r.num : ℝ) / r.den :=
  ⟨Table.table_complete,fun _ hr => ⟨(Table.table_exact hr).1,Table.table_size hr,(Table.table_exact hr).2⟩⟩

/-- Section 6, one, two and four voters, and two candidates. -/
theorem small_electorates :
    (∀ m, 0 < m → R 1 m = 0) ∧ (∀ m, 2 ≤ m → R 2 m = 1/4) ∧ (∀ m, 3 ≤ m → R 4 m = 3/11) ∧
      ∀ n, 0 < n → R n 2 = ((n^2 / 4 : ℕ) : ℝ) / (n:ℝ)^2 :=
  ⟨fun _ => one_voter,fun _ => two_voters,fun _ => FourVoters.four_voters,fun _ => two_candidates⟩

/-- Section 6, the prefixes ABEF, BCEF, CDEF and DAEF. With four voters, four
ranks can cost more than full rankings. -/
theorem four_voter_gap : loss Examples.cycle (equal 4) = 11/40 ∧ 11/40 ≤ Rs 4 4 6 ∧ R 4 6 = 3/11 :=
  ⟨Examples.cycle_loss,Examples.cycle_loss ▸ loss_le_worst (by norm_num) Examples.cycle_ballots,
    FourVoters.four_voters (by norm_num)⟩

/-- `lem:finitegap`. -/
theorem lem_finitegap {n : ℕ} (hn : 35 ≤ n) :
    0.27821 < R n 3 ∧ n * (γ - R n 3) < 0.0043 ∧ 0.0043 < γ - 0.274 := by
  obtain ⟨h₁,h₂,h₃⟩ := finite_gap γ_sharp hn
  norm_num at h₁ h₂ h₃ ⊢
  exact ⟨h₁,h₂,h₃⟩

/-- Section 6. For at least 35 voters the worst four-place profiles are the
truncations of the worst full profiles. -/
theorem worst_truncations {m n : ℕ} (hm : 3 ≤ m) (hn : 35 ≤ n) {rank' : Fin n → Fin m → ℕ}
    (pre : ∀ i, Prefix 4 (rank' i)) :
    loss rank' (equal n) = Rs 4 n m ↔ ∃ rank : Fin n → Fin m → ℕ, (∀ i, Function.Injective (rank i)) ∧
      (∀ i, Completes (rank i) (rank' i)) ∧ loss rank (equal n) = R n m :=
  Solve.four_place_profiles hm hn pre

/-! ## Section 7. Shorter ballots -/

/-- `thm:short`. -/
theorem thm_short : C 1 = 1/2 ∧ C 2 = 1/3 ∧ C 3 = 2/7 ∧ (∀ s, 4 ≤ s → C s = γ) ∧ Rs 3 3 5 = 2/7 :=
  ⟨sup_eq fun _ => sharp_one,sup_eq fun _ => sharp_two,sup_eq fun _ => Three.sharp_three,fun _ => sup_long,
    Three.worst_zero (t := 1) le_rfl one_pos⟩

/-- Section 7, first choices only with a fixed number of candidates. -/
theorem first_choices {m : ℕ} (hm : 2 ≤ m) :
    (∀ n, 0 < n → Rs 1 n m ≤ (1 - 1 / (m:ℝ)) / 2) ∧ Rs 1 m m = (1 - 1 / (m:ℝ)) / 2 :=
  ⟨fun _ => first_le (by omega),first_exact hm⟩

section Three
variable {A V : Type} [Fintype A] [DecidableEq A] [Fintype V]

/-- `lem:three` for named candidates. The names g 0, ..., g 3 have the largest
rival weights in sorted order, and goal g has the weights 2/7, 2/7, 2/7, 1/7 on them. -/
theorem lem_three_names : ∃ c : ℝ, 0 < c ∧ ∀ {A : Type} [Fintype A] [DecidableEq A] {q : A → ℝ}, lottery q →
    ∀ g : Fin 4 → A, Function.Injective g → (∀ i j, i ≤ j → q (g j) ≤ q (g i)) →
      (∀ x ∉ Set.range g, q x ≤ q (g 3)) →
      ∃ p, lottery p ∧ ∀ r, Prefix 3 r → form (entry r) q p ≤ 2/7 - c * (∑ x, |q x - Three.goal g x|)^2 := by
  obtain ⟨c,hc,h⟩ := Three.one_ballot
  refine ⟨c,hc,fun {A} _ _ q hq g hg sorted top => ?_⟩
  obtain ⟨p,hp,g',hg',all⟩ := h (by simpa using Fintype.card_le_of_injective g hg) hq
  refine ⟨p,hp,fun r hr => (all r hr).trans (sub_le_sub_left (mul_le_mul_of_nonneg_left ?_ hc.le) _)⟩
  exact pow_le_pow_left₀ (FourRanks.dist_nonneg _ _) (sorted_nearest hq hg hg' sorted top) 2

/-- The weights q 0, ..., q (m-1), followed by zeros. -/
def extended {m : ℕ} (q : Fin m → ℝ) (i : ℕ) : ℝ := if h : i < m then q ⟨i,h⟩ else 0

/-- The weights 2/7, 2/7, 2/7, 1/7, followed by zeros. -/
def extremal (i : ℕ) : ℝ := if i < 3 then 2/7 else if i = 3 then 1/7 else 0

/-- `lem:three`, for any number of candidates and sorted rival weights. -/
theorem lem_three : ∃ c : ℝ, 0 < c ∧ ∀ (m : ℕ) (q : Fin m → ℝ), lottery q → Antitone q →
    ∃ p, lottery p ∧ ∀ r, Prefix 3 r →
      form (entry r) q p ≤ 2/7 - c * (∑ i ∈ range (max m 4), |extended q i - extremal i|)^2 := by
  obtain ⟨c,hc,h⟩ := lem_three_names
  have gap : γ < 2/7 := by linarith [γ_sharp.high]
  have scale {x y z d : ℝ} (hx : x ≤ 2/7 - z * d^2) (hy : y ≤ z) : x ≤ 2/7 - y * d^2 :=
    hx.trans (sub_le_sub_left (mul_le_mul_of_nonneg_right hy (sq_nonneg d)) _)
  refine ⟨min c ((2/7 - γ) / 4),lt_min hc (by linarith),fun m q hq anti => ?_⟩
  have hm : 0 < m := by
    rcases m.eq_zero_or_pos with rfl|hm
    · simpa using hq.2
    · exact hm
  rcases le_or_gt 4 m with h4|h3
  · have inj := Fin.castLE_injective h4
    have last (x : Fin m) (hx : x ∉ Set.range (Fin.castLE h4)) : Fin.castLE h4 3 ≤ x := by
      by_contra n
      have n : x.val < 3 := not_le.mp n
      exact hx ⟨⟨x,by omega⟩,rfl⟩
    obtain ⟨p,hp,all⟩ := h hq (Fin.castLE h4) inj (fun i j k => anti k) fun x hx => anti (last x hx)
    refine ⟨p,hp,fun r hr => scale ?_ (min_le_left _ _)⟩
    convert all r hr using 4
    rw [max_eq_left h4,← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun x _ => ?_
    have ext : extended q x = q x := by simp [extended]
    rw [ext]
    congr 2
    by_cases hx : x.val < 4
    · have := Three.goal_at inj ⟨x,hx⟩
      rw [show Fin.castLE h4 ⟨x,hx⟩ = x from rfl] at this
      rw [this]
      obtain ⟨k,hk⟩ : ∃ k : Fin 4, x.val = k := ⟨⟨x,hx⟩,rfl⟩
      simp only [hk]
      fin_cases k <;> norm_num [extremal,Three.bar]
    · rw [Three.goal_out fun ⟨k,hk⟩ => hx (hk ▸ k.isLt)]
      rw [extremal,if_neg (by omega),if_neg (by omega)]
  · have low := γ_sharp.low
    obtain ⟨p,hp,all⟩ := (lem_single hm (prefix_exists m 3) (b := γ) (by linarith)).mp
      (fun n hn => by rw [prefix_full (by omega)]; exact (not_attained.2 n m hn hm).le) q hq
    refine ⟨p,hp,fun r hr => scale (z := (2/7 - γ) / 4) ((all r hr).trans ?_) (min_le_right _ _)⟩
    have sum : ∑ i ∈ range (max m 4), extended q i = 1 := by
      rw [max_eq_right (by omega),← sum_subset (range_subset_range.mpr (by omega : m ≤ 4)),
        ← Fin.sum_univ_eq_sum_range,← hq.2]
      · exact sum_congr rfl fun x _ => by simp [extended]
      · intro i _ hi
        exact dif_neg (by simpa using hi)
    have two : ∑ i ∈ range (max m 4), |extended q i - extremal i| ≤ 2 := by
      calc _ ≤ ∑ i ∈ range (max m 4), (extended q i + extremal i) := sum_le_sum fun i _ => by
            have h₁ : 0 ≤ extended q i := by unfold extended; split <;> [exact hq.1 _; exact le_rfl]
            have h₂ : 0 ≤ extremal i := by unfold extremal; split_ifs <;> norm_num
            exact abs_le.mpr ⟨by linarith,by linarith⟩
        _ = 2 := by
            rw [sum_add_distrib,sum,max_eq_right (by omega)]
            norm_num [sum_range_succ,extremal]
    have := pow_le_pow_left₀ (sum_nonneg fun i _ => abs_nonneg _) two 2
    nlinarith

/-- `thm:three`, equality. Kind g k r says that r reports g k, then g 3, then a
name outside g, so g 0, g 1, g 2, g 3 are A, B, C, D. -/
theorem thm_three [Nonempty A] {rank : V → A → ℕ} {v : V → ℝ} (hv : lottery v) (used : ∀ i, 0 < v i)
    (pre : ∀ i, Prefix 3 (rank i)) :
    loss rank v ≤ 2/7 ∧ (loss rank v = 2/7 ↔ ∃ g : Fin 4 → A, Function.Injective g ∧
      (∀ i, ∃ k, Three.Kind g k (rank i)) ∧ ∀ k, ∑ i, v i * Three.hit g k (rank i) = 1/3) :=
  ⟨Three.at_most hv pre,Three.maximizers hv used pre⟩

/-- `thm:three`, profiles near the bound. The constant is absolute. -/
theorem thm_three_near : ∃ C : ℝ, 0 < C ∧ ∀ {A V : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype V]
    {rank : V → A → ℕ} {v : V → ℝ} {ε : ℝ}, lottery v → (∀ i, Prefix 3 (rank i)) → 0 ≤ ε → ε ≤ 1/200 →
    2/7 - ε ≤ loss rank v → ∃ g : Fin 4 → A, Function.Injective g ∧
      ∀ k, |∑ i, v i * Three.hit g k (rank i) - 1/3| ≤ C * √ε := Three.near_maximum

/-- Section 7. The square root in `thm:three` is needed. Some electorates within
ε of 2/7 have frequencies that miss 1/3 by √ε / 3, whichever names are chosen. -/
theorem root_scale {δ : ℝ} (hδ : 0 < δ) : ∃ (n : ℕ) (rank : Fin n → Fin 5 → ℕ) (ε : ℝ), 0 < ε ∧ ε ≤ δ ∧
    (∀ i, Prefix 3 (rank i)) ∧ 2/7 - ε ≤ loss rank (equal n) ∧
    ∀ (g : Fin 4 → Fin 5) k, √ε / 3 ≤ |∑ i, equal n i * Three.hit g k (rank i) - 1/3| := Three.root_needed hδ

end Three

/-- `thm:threefinite`, r = 0. -/
theorem thm_threefinite_zero {m t : ℕ} (hm : 5 ≤ m) (ht : 0 < t) :
    2/7 - Rs 3 (3 * t) m = 0 ∧ ∀ rank : Fin (3 * t) → Fin m → ℕ, (∀ i, Prefix 3 (rank i)) →
      (loss rank (equal (3 * t)) = Rs 3 (3 * t) m ↔ ∃ g : Fin 4 → Fin m, Function.Injective g ∧
        (∀ i, ∃ k, Three.Kind g k (rank i)) ∧ ∀ k, Three.voters (fun i => Three.Kind g k (rank i)) = t) := by
  have : Nonempty (Fin m) := ⟨⟨0,by omega⟩⟩
  have e : Rs 3 (3 * t) m = 2/7 := Three.worst_zero hm ht
  exact ⟨by rw [e]; ring,fun rank pre => by rw [e]; exact Three.whole_zero ht pre⟩

/-- `thm:threefinite`, r = 1 and r = 2. ShapeOne has t ballots ADx, t ballots
BDx and t + 1 ballots CDx. ShapeTwo has one additional ballot BAx. -/
theorem thm_threefinite : ∃ T : ℕ, ∀ m, 5 ≤ m → ∀ t, T ≤ t →
    (∀ n, n = 3 * t + 1 → 2/7 - Rs 3 n m = 108 / (7 * (35 * (n:ℝ)^2 + 14 * n + 5)) ∧
      ∀ rank : Fin n → Fin m → ℕ, (∀ i, Prefix 3 (rank i)) → (loss rank (equal n) = Rs 3 n m ↔
        ∃ g : Fin 4 → Fin m, Function.Injective g ∧ Three.ShapeOne g rank t)) ∧
    ∀ n, n = 3 * t + 2 → 2/7 - Rs 3 n m =
        3 * (1205 * (n:ℝ)^2 - 164 * n + 287) / (56 * n * (5 * n - 1) * (35 * (n:ℝ)^2 + 7 * n + 8)) ∧
      ∀ rank : Fin n → Fin m → ℕ, (∀ i, Prefix 3 (rank i)) → (loss rank (equal n) = Rs 3 n m ↔
        ∃ g : Fin 4 → Fin m, Function.Injective g ∧ Three.ShapeTwo g rank t) := by
  obtain ⟨T,h⟩ := Three.whole_three
  refine ⟨T,fun m hm t ht => ⟨?_,?_⟩⟩ <;> rintro n rfl
  · obtain ⟨value,shape⟩ := (h m hm t ht).1
    exact ⟨by rw [Rs,value,sub_sub_cancel]; rfl,shape⟩
  · obtain ⟨value,shape⟩ := (h m hm t ht).2
    exact ⟨by rw [Rs,value,sub_sub_cancel]; rfl,shape⟩

#print axioms thm_sharp
#print axioms thm_sharp_unit
#print axioms strict_gaps
#print axioms eq_regret
#print axioms eq_regret_prefix
#print axioms prop_game
#print axioms algorithm_one
#print axioms more_places
#print axioms hundred
#print axioms ten
#print axioms three_can_cost_more
#print axioms lem_single
#print axioms lem_core
#print axioms lem_root
#print axioms displayed_decimals
#print axioms not_attained
#print axioms prop_round
#print axioms eq_first
#print axioms lem_loc
#print axioms lem_outside
#print axioms thm_structure
#print axioms eq_freq
#print axioms all_rankings
#print axioms thm_stab
#print axioms thm_stab_converse
#print axioms attaining_profiles
#print axioms large_electorates
#print axioms cor_finite
#print axioms finite_formula
#print axioms integer_profiles
#print axioms table_values
#print axioms small_electorates
#print axioms four_voter_gap
#print axioms lem_finitegap
#print axioms worst_truncations
#print axioms thm_short
#print axioms first_choices
#print axioms lem_three_names
#print axioms lem_three
#print axioms thm_three
#print axioms thm_three_near
#print axioms root_scale
#print axioms thm_threefinite_zero
#print axioms thm_threefinite
end FourRanks.Paper
