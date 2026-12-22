import SharpThree

/-! Profiles near the maximum for three reported places. A loss of 2/7 - ε
forces three ballot types A D x, B D x and C D x, each with frequency
1/3 up to a constant times the square root of ε. The case ε = 0 lists all
maximizers. -/
open Finset
noncomputable section
namespace FourRanks.Three
open Core.Insert (Prefix)
variable {A : Type} [Fintype A] [DecidableEq A]

/-- The ballot reports g k, then g 3, then a name outside g. -/
def Kind (g : Fin 4 → A) (k : Fin 3) (r : A → ℕ) : Prop :=
  ∃ x, x ∉ Set.range g ∧ Reports r ![g k.castSucc,g 3,x]

/-- One for ballots of kind k. -/
def hit (g : Fin 4 → A) (k : Fin 3) (r : A → ℕ) : ℝ := by
  classical exact if Kind g k r then 1 else 0

/-- Seven times the extremal rival weights are bar, and 42 times the response is spread. -/
def spread (u : ℕ) : ℕ := [13,13,13,3].getD u 0

def single (k u : ℕ) : ℕ := if u = k then 1 else 0

/-- The words of the three types. -/
def Type3 (a b c : ℕ) : Prop := a < 3 ∧ b = 3 ∧ 4 ≤ c

instance (a b c : ℕ) : Decidable (Type3 a b c) := inferInstanceAs (Decidable (_ ∧ _))
instance (n a b c : ℕ) : Decidable (Word n a b c) := inferInstanceAs (Decidable (_ ∧ _))

/-- All 7 · 6 · 5 ordered triples, with repeated symbols for outside names. -/
theorem words : ∀ a < 6, ∀ b < 6, ∀ c < 6, Word 4 a b c →
    (cost 4 bar spread a b c ≤ if Type3 a b c then 1008 else 966) ∧
    ∀ k < 3, cost 4 bar (single k) a b c ≤
      if Type3 a b c then (if a = k then 0 else 36) else 84 := by decide +kernel

/-- The four names, numbered from zero. -/
def names (g : Fin 4 → A) (u : ℕ) : A := g (if h : u < 4 then ⟨u,h⟩ else 0)

variable {g : Fin 4 → A}

omit [Fintype A] [DecidableEq A] in
theorem names_eq (i : Fin 4) : names g i = g i := by simp [names]

omit [Fintype A] [DecidableEq A] in
theorem names_inj (hg : Function.Injective g) : ∀ u < 4, ∀ v < 4, names g u = names g v → u = v := by
  intro u hu v hv h
  simp only [names,dif_pos hu,dif_pos hv] at h
  exact congrArg Fin.val (hg h)

omit [Fintype A] in
theorem names_range (x : A) : x ∈ (range 4).image (names g) ↔ x ∈ Set.range g := by
  simp only [mem_image,mem_range,Set.mem_range]
  constructor
  · rintro ⟨u,hu,rfl⟩; exact ⟨⟨u,hu⟩,(names_eq _).symm⟩
  · rintro ⟨i,rfl⟩; exact ⟨i,i.isLt,names_eq i⟩

omit [Fintype A] in
theorem goal_at (hg : Function.Injective g) (i : Fin 4) : goal g (g i) = (bar i : ℝ) / 7 := by
  simp [goal,hg.eq_iff]

omit [Fintype A] in
theorem goal_out {x : A} (hx : x ∉ Set.range g) : goal g x = 0 :=
  sum_eq_zero fun i _ => if_neg fun h => hx ⟨i,h⟩

/-- Winner weights w on the four names. -/
def reply (g : Fin 4 → A) (w : ℕ → ℕ) : A → ℝ := answer 4 (names g) fun u => (w u : ℝ)

theorem reply_lottery (hg : Function.Injective g) {w : ℕ → ℕ} (inside : ∀ u, 4 ≤ u → w u = 0)
    (pos : 0 < ∑ u ∈ range 4, w u) : lottery (reply g w) :=
  answer_lottery (names_inj hg) (fun _ => Nat.cast_nonneg _) (fun u hu => by rw [inside u hu,Nat.cast_zero])
    (by exact_mod_cast pos)

/-- The payoff against the extremal lottery depends only on the word. -/
theorem word_payoff (hg : Function.Injective g) {w : ℕ → ℕ} (inside : ∀ u, 4 ≤ u → w u = 0)
    (pos : 0 < ∑ u ∈ range 4, w u) {r : A → ℕ} {e : Fin 3 → A} (hr : Reports r e) :
    12 * (7 * ((∑ u ∈ range 4, w u : ℕ) : ℝ)) * form (entry r) (goal g) (reply g w) =
      (cost 4 bar w (sym 4 (names g) (e 0)) (sym 4 (names g) (e 1)) (sym 4 (names g) (e 2)) : ℕ) := by
  rw [Nat.cast_sum,cost_cast]
  refine payoff_inside hr (names_inj hg) (fun u hu => ?_) (fun x hx => goal_out (mt (names_range x).mpr hx))
    (by rw [bar_zero le_rfl,Nat.cast_zero]) (fun _ => Nat.cast_nonneg _)
    (fun u hu => by rw [inside u hu,Nat.cast_zero]) (by exact_mod_cast pos)
  rw [show names g u = g ⟨u,hu⟩ from names_eq ⟨u,hu⟩,goal_at hg]
  ring

omit [Fintype A] [DecidableEq A] in
theorem hit_eq (k : Fin 3) (r : A → ℕ) [Decidable (Kind g k r)] :
    hit g k r = if Kind g k r then 1 else 0 := by unfold hit; congr

omit [Fintype A] [DecidableEq A] in
/-- A ballot has at most one kind, because its first name is determined. -/
theorem Kind.unique (hg : Function.Injective g) {k k' : Fin 3} {r : A → ℕ} (h : Kind g k r)
    (h' : Kind g k' r) : k = k' := by
  have first {e e' : Fin 3 → A} (h : Reports r e) (h' : Reports r e') : r (e 0) ≤ r (e' 0) := by
    by_cases m : e' 0 ∈ Set.range e
    · obtain ⟨i,hi⟩ := m
      rw [← hi]; exact h.ordered.monotone (Fin.zero_le i)
    · exact (h.first _ m 0).le
  obtain ⟨x,_,hx⟩ := h
  obtain ⟨y,_,hy⟩ := h'
  have e := le_antisymm (first hx hy) (first hy hx)
  have m : g k'.castSucc ∈ Set.range ![g k.castSucc,g 3,x] := by
    by_contra m; exact (hx.first _ m 0).ne e
  obtain ⟨i,hi⟩ := m
  have : i = 0 := hx.ordered.injective (by simpa [hi] using e.symm)
  subst this
  exact Fin.castSucc_injective _ (hg hi)

/-- What the finite table says about one ballot. -/
theorem table_ballot (hg : Function.Injective g) (hA : 3 ≤ Fintype.card A) {r : A → ℕ} (hr : Prefix 3 r) :
    ∑ k, hit g k r ≤ 1 ∧
    form (entry r) (goal g) (reply g spread) ≤ 2/7 - (1 - ∑ k, hit g k r) / 84 ∧
    ∀ k : Fin 3, form (entry r) (goal g) (reply g (single k)) ≤
      3/7 * (∑ k, hit g k r - hit g k r) + (1 - ∑ k, hit g k r) := by
  classical
  have table {e : Fin 3 → A} (he : Reports r e) := by
    obtain ⟨⟨ha,hb,hc⟩,_⟩ := word (n := 4) (f := names g) he.inj
    exact words _ ha _ hb _ hc (word he.inj)
  have pay {e : Fin 3 → A} (he : Reports r e) := word_payoff (w := spread) hg (fun u hu => by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hu; rfl) (by decide) he
  have pay' (k : Fin 3) {e : Fin 3 → A} (he : Reports r e) := word_payoff (w := single k) hg
    (fun u hu => if_neg (by omega)) (by fin_cases k <;> decide) he
  have t : ∑ u ∈ range 4, spread u = 42 := by decide
  have t' (k : Fin 3) : ∑ u ∈ range 4, single k u = 1 := by fin_cases k <;> decide
  simp only [t,t'] at pay pay'
  have sy (i : Fin 4) : sym 4 (names g) (g i) = i := by
    rw [← names_eq (g := g) i]; exact sym_f (names_inj hg) i.isLt
  by_cases some : ∃ k, Kind g k r
  · obtain ⟨k,hk⟩ := some
    have one (j) : hit g j r = if j = k then 1 else 0 := by
      rw [hit_eq]; exact if_congr ⟨fun h => h.unique hg hk,fun h => h ▸ hk⟩ rfl rfl
    obtain ⟨x,hx,he⟩ := hk
    have tb := table he
    have p := pay he
    have p' := fun j => pay' j he
    have sx : sym 4 (names g) x = 4 := sym_other (mt (names_range x).mp hx)
    have s0 : sym 4 (names g) (![g k.castSucc,g 3,x] 0) = k := sy k.castSucc
    have s1 : sym 4 (names g) (![g k.castSucc,g 3,x] 1) = 3 := sy 3
    have s2 : sym 4 (names g) (![g k.castSucc,g 3,x] 2) = 4 := sx
    rw [s0,s1,s2] at tb p
    simp only [s0,s1,s2] at p'
    have type : Type3 k 3 4 := ⟨k.isLt,rfl,le_rfl⟩
    rw [if_pos type] at tb
    simp only [one,sum_ite_eq',mem_univ,if_true]
    refine ⟨le_rfl,?_,fun j => ?_⟩
    · have c : ((cost 4 bar spread k 3 4 : ℕ) : ℝ) ≤ 1008 := by exact_mod_cast tb.1
      push_cast at p
      linarith
    · have c := tb.2 j j.isLt
      rw [if_pos type] at c
      have q := p' j
      by_cases h : j = k
      · rw [if_pos (by rw [h])] at c
        have c : ((cost 4 bar (single j) k 3 4 : ℕ) : ℝ) ≤ 0 := by exact_mod_cast c
        rw [if_pos h]
        push_cast at q; linarith
      · rw [if_neg fun e => h (Fin.ext e.symm)] at c
        have c : ((cost 4 bar (single j) k 3 4 : ℕ) : ℝ) ≤ 36 := by exact_mod_cast c
        rw [if_neg h]
        push_cast at q; linarith
  · have none (j) : hit g j r = 0 := by rw [hit_eq]; exact if_neg fun h => some ⟨j,h⟩
    obtain ⟨e,he⟩ := hr.reports hA
    have tb := table he
    have p := pay he
    have p' := fun j => pay' j he
    have type : ¬ Type3 (sym 4 (names g) (e 0)) (sym 4 (names g) (e 1)) (sym 4 (names g) (e 2)) := by
      rintro ⟨h0,h1,h2⟩
      have back {x : A} (h : sym 4 (names g) x < 4) : g ⟨_,h⟩ = x := by
        have m : x ∈ (range 4).image (names g) := by_contra fun m => h.ne (sym_other m)
        exact (names_eq (g := g) ⟨_,h⟩).symm.trans (sym_kept m).2
      refine some ⟨⟨_,h0⟩,e 2,fun m => ?_,?_⟩
      · exact absurd (sym_kept ((names_range _).mpr m)).1 (not_lt.mpr h2)
      · convert he using 1
        funext i
        fin_cases i
        · exact back (lt_trans h0 (by norm_num))
        · have := back (x := e 1) (by omega)
          exact (congrArg g (Fin.ext h1.symm : (3 : Fin 4) = ⟨_,_⟩)).trans this
        · rfl
    rw [if_neg type] at tb
    simp only [none,sum_const_zero]
    refine ⟨zero_le_one,?_,fun j => ?_⟩
    · have c := (Nat.cast_le (α := ℝ)).mpr tb.1
      push_cast at p c
      linarith
    · have c := tb.2 j j.isLt
      rw [if_neg type] at c
      have c := (Nat.cast_le (α := ℝ)).mpr c
      have q := p' j
      push_cast at q c
      linarith

/-- The paper's estimate near the maximum. The constant is the same for all
numbers of candidates and voters. -/
theorem near_maximum : ∃ C : ℝ, 0 < C ∧ ∀ {A V : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype V] {rank : V → A → ℕ} {v : V → ℝ} {ε : ℝ}, lottery v → (∀ i, Prefix 3 (rank i)) →
    0 ≤ ε → ε ≤ 1/200 → 2/7 - ε ≤ loss rank v →
    ∃ g : Fin 4 → A, Function.Injective g ∧ ∀ k, |∑ i, v i * hit g k (rank i) - 1/3| ≤ C * √ε := by
  obtain ⟨c,hc,lemma3⟩ := one_ballot
  refine ⟨314 * (1 / √c + 1),by positivity,?_⟩
  intro A V _ _ _ _ rank v ε hv hr h0 h1 h
  have big : 4 ≤ Fintype.card A := by
    by_contra! small
    obtain ⟨w,hw⟩ := Core.sharp_exists
    have : loss rank v ≤ w := loss_le_of_response hv fun q hq => by
      obtain ⟨p,hp,hb⟩ := Core.Insert.answer hw hq
      exact ⟨p,hp,fun i => hb (rank i) (Or.inl ((Core.Insert.full (by omega)).mp (hr i)))⟩
    linarith [hw.high]
  obtain ⟨_,q,_,hq,_,col_ge⟩ := saddle (matrix rank v)
  rw [← loss_value hv] at col_ge
  have ge {p : A → ℝ} (hp : lottery p) : 2/7 - ε ≤ form (matrix rank v) q p :=
    h.trans (le_form hp col_ge)
  obtain ⟨p,hp,g,hg,hb⟩ := lemma3 big hq
  set d := dist q (goal g) with hd
  have d0 : 0 ≤ d := dist_nonneg _ _
  have average (x y : V → ℝ) (hxy : ∀ i, x i ≤ y i) : ∑ i, v i * x i ≤ ∑ i, v i * y i :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hxy i) (hv.1 i)
  -- the rival lottery is close to the extremal one
  have small : c * d ^ 2 ≤ ε := by
    have a := ge hp
    rw [form_average] at a
    have b := a.trans (average _ _ fun i => hb _ (hr i))
    rw [← sum_mul,hv.2,one_mul] at b
    linarith
  have sq : d ≤ 1 / √c * √ε := by
    rw [one_div,inv_mul_eq_div,← Real.sqrt_div' _ hc.le]
    refine Real.le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ hc]; linarith
  have root : ε ≤ √ε := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith
  -- then almost all ballots are of the three kinds
  have tb (i) := table_ballot hg (by omega) (hr i)
  set f := fun k => ∑ i, v i * hit g k (rank i) with hf
  have total : ∑ i, v i * ∑ k, hit g k (rank i) = ∑ k, f k := by
    simp only [hf,mul_sum]; exact sum_comm
  have sums : ∑ i, v i * 1 = 1 := by simp [hv.2]
  have most : 1 - ∑ k, f k ≤ 84 * (d + ε) := by
    have hs := reply_lottery (w := spread) hg (fun u hu => by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hu; rfl) (by decide)
    have a := (ge hs).trans (form_near (q' := goal g) hv hs)
    rw [form_average] at a
    have b := average _ _ fun i => (tb i).2.1
    have e : ∑ i, v i * (2/7 - (1 - ∑ k, hit g k (rank i)) / 84) = 2/7 - (1 - ∑ k, f k) / 84 := by
      rw [← total]
      have : ∀ i, v i * (2/7 - (1 - ∑ k, hit g k (rank i)) / 84) =
          (2/7 - 1/84) * (v i * 1) + 1/84 * (v i * ∑ k, hit g k (rank i)) := fun i => by ring
      simp only [this,sum_add_distrib,← mul_sum]
      rw [sums]; ring
    linarith
  -- and no kind can exceed one third by much
  have cap (k) : f k ≤ 1/3 + 115 * (d + ε) := by
    have hs := reply_lottery (w := single k) hg (fun u hu => if_neg (by omega))
      (by fin_cases k <;> decide)
    have a := (ge hs).trans (form_near (q' := goal g) hv hs)
    rw [form_average] at a
    have b := average _ _ fun i => (tb i).2.2 k
    have e : ∑ i, v i * (3/7 * (∑ k, hit g k (rank i) - hit g k (rank i)) +
        (1 - ∑ k, hit g k (rank i))) = 3/7 * (∑ k, f k - f k) + (1 - ∑ k, f k) := by
      rw [← total,show f k = ∑ i, v i * hit g k (rank i) from rfl]
      have : ∀ i, v i * (3/7 * (∑ k, hit g k (rank i) - hit g k (rank i)) +
          (1 - ∑ k, hit g k (rank i))) = v i * 1 - 4/7 * (v i * ∑ k, hit g k (rank i)) -
            3/7 * (v i * hit g k (rank i)) := fun i => by ring
      simp only [this,sum_sub_distrib,← mul_sum]
      rw [sums]; ring
    linarith
  refine ⟨g,hg,fun k => ?_⟩
  change |f k - 1/3| ≤ _
  have bound : 314 * (d + ε) ≤ 314 * (1 / √c + 1) * √ε := by linarith
  have three : ∑ k, f k = f 0 + f 1 + f 2 := Fin.sum_univ_three f
  have c0 := cap 0
  have c1 := cap 1
  have c2 := cap 2
  rw [abs_le]
  constructor
  · fin_cases k
    · change _ ≤ f 0 - 1/3; linarith
    · change _ ≤ f 1 - 1/3; linarith
    · change _ ≤ f 2 - 1/3; linarith
  · linarith [cap k]

#print axioms near_maximum
end FourRanks.Three
