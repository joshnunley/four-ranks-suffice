import WholeThree
import ShortUpper

/-! The paper's theorem on whole voters with three reported places. -/
open Finset
noncomputable section
namespace FourRanks.Three
open Core.Insert (Prefix Copies label)
variable {A : Type} [Fintype A] [DecidableEq A] {n t : ℕ} {rank : Fin n → A → ℕ} {g : Fin 4 → A}

/-- A ballot that reports three given names. -/
def report (e : Fin 3 → A) (x : A) : ℕ := if x = e 0 then 0 else if x = e 1 then 1 else if x = e 2 then 2 else 3

omit [Fintype A] in
theorem report_at {e : Fin 3 → A} (he : Function.Injective e) (i : Fin 3) : report e (e i) = i := by
  have h₁ : e 1 ≠ e 0 := he.ne (by decide)
  have h₂ : e 2 ≠ e 0 := he.ne (by decide)
  have h₃ : e 2 ≠ e 1 := he.ne (by decide)
  fin_cases i <;> simp [report,h₁,h₂,h₃]

omit [Fintype A] in
theorem report_out {e : Fin 3 → A} {x : A} (hx : x ∉ Set.range e) : report e x = 3 := by
  have n (i) : x ≠ e i := fun h => hx ⟨i,h.symm⟩
  simp [report,n]

omit [Fintype A] in
theorem report_reports {e : Fin 3 → A} (he : Function.Injective e) : Reports (report e) e where
  ordered i j h := by simpa [report_at he] using h
  first x hx i := by rw [report_at he,report_out hx]; exact i.isLt
  tied x hx y hy := by rw [report_out hx,report_out hy]

theorem report_prefix (hA : 3 ≤ Fintype.card A) {e : Fin 3 → A} (he : Function.Injective e) :
    Prefix 3 (report e) := by
  have mem {x : A} : x ∈ univ.image e ↔ x ∈ Set.range e := by simp
  refine ⟨univ.image e,?_,?_,?_,?_⟩
  · rw [card_image_of_injective _ he,card_univ,Fintype.card_fin,min_eq_left hA]
  · intro x hx y hy h
    obtain ⟨i,rfl⟩ := mem.mp hx; obtain ⟨j,rfl⟩ := mem.mp hy
    rw [report_at he,report_at he] at h
    rw [Fin.ext h]
  · intro x hx y hy
    obtain ⟨i,rfl⟩ := mem.mp hx
    rw [report_at he,report_out fun h => hy (mem.mpr h)]; exact i.isLt
  · intro x hx y hy
    rw [report_out fun h => hx (mem.mpr h),report_out fun h => hy (mem.mpr h)]

/-! ### The extremal elections -/

omit [DecidableEq A] in
/-- Four names and a fifth outside them. -/
theorem five_names (hA : 5 ≤ Fintype.card A) :
    ∃ (g : Fin 4 → A) (x : A), Function.Injective g ∧ x ∉ Set.range g := by
  let e : Fin 5 ↪ A := (Fin.castLEEmb hA).trans (Fintype.equivFin A).symm.toEmbedding
  exact ⟨fun i => e i.castSucc,e 4,e.injective.comp (Fin.castSucc_injective _),
    fun ⟨i,hi⟩ => (Fin.castSucc_lt_last i).ne (e.injective hi)⟩

/-- The names on the main ballots and on B A x. -/
def sheet (g : Fin 4 → A) (x : A) : Fin 4 → Fin 3 → A := ![![g 0,g 3,x],![g 1,g 3,x],![g 2,g 3,x],![g 1,g 0,x]]

omit [Fintype A] [DecidableEq A] in
theorem sheet_inj (hg : Function.Injective g) {x : A} (hx : x ∉ Set.range g) (k : Fin 4) :
    Function.Injective (sheet g x k) := by
  have out (i) : g i ≠ x := fun h => hx ⟨i,h⟩
  have key {a b : Fin 4} (h : a ≠ b) : Function.Injective ![g a,g b,x] := by
    have := hg.ne h
    intro i j e
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  fin_cases k
  exacts [key (by decide),key (by decide),key (by decide),key (by decide)]

/-- Any numbers of the four ballots occur in some electorate. -/
theorem build (hA : 5 ≤ Fintype.card A) (c : Fin 4 → ℕ) (hn : n = ∑ k, c k) :
    ∃ (g : Fin 4 → A) (rank : Fin n → A → ℕ), Function.Injective g ∧ (∀ i, Prefix 3 (rank i)) ∧
      (∀ i, Turn g 1 0 (rank i) ∧ 0 < c 3 ∨ ∃ k, Kind g k (rank i)) ∧
      (∀ k : Fin 3, voters (fun i => Kind g k (rank i)) = c k.castSucc) ∧
      voters (fun i => Turn g 1 0 (rank i)) = c 3 := by
  obtain ⟨g,x,hg,hx⟩ := five_names hA
  have size : Fintype.card (Copies c) = n := by simp [Copies,hn,Fintype.card_sigma]
  subst size
  have rep (k) := report_reports (sheet_inj hg hx k)
  have main (k : Fin 3) : Kind g k (report (sheet g x k.castSucc)) := by
    refine ⟨x,hx,?_⟩
    have := rep k.castSucc
    fin_cases k <;> exact this
  have turn : Turn g 1 0 (report (sheet g x 3)) := ⟨x,hx,rep 3⟩
  have apart (k : Fin 3) (r : A → ℕ) (h : Kind g k r) (h' : Turn g 1 0 r) : False :=
    main_ne k (types_inj ((h.at hg).unique (h'.at hg (by decide))))
  have kinds (k : Fin 3) (l : Fin 4) : Kind g k (report (sheet g x l)) ↔ l = k.castSucc := by
    refine ⟨fun h => ?_,fun h => h ▸ main k⟩
    by_cases e : l = 3
    · subst e; exact (apart k _ h turn).elim
    · obtain ⟨j,rfl⟩ : ∃ j : Fin 3, l = j.castSucc := ⟨⟨l,by omega⟩,rfl⟩
      rw [(main j).unique hg h]
  have turns (l : Fin 4) : Turn g 1 0 (report (sheet g x l)) ↔ l = 3 := by
    refine ⟨fun h => ?_,fun h => h ▸ turn⟩
    by_contra e
    obtain ⟨j,rfl⟩ : ∃ j : Fin 3, l = j.castSucc := ⟨⟨l,by omega⟩,rfl⟩
    exact apart j _ (main j) h
  have count (l : Fin 4) : voters (fun i => label c i = l) = c l := by
    classical
    have e : voters (fun i => label c i = l) = Fintype.card {i : Copies c // i.1 = l} := by
      unfold voters
      rw [← Fintype.card_subtype]
      exact Fintype.card_congr ((Fintype.equivFin (Copies c)).symm.subtypeEquiv fun i => Iff.rfl)
    rw [e,Fintype.card_congr (Equiv.sigmaSubtype l),Fintype.card_fin]
  refine ⟨g,fun i => report (sheet g x (label c i)),hg,
    fun i => report_prefix (by omega) (sheet_inj hg hx _),fun i => ?_,fun k => ?_,?_⟩
  · by_cases e : label c i = 3
    · refine Or.inl ⟨(turns _).mpr e,?_⟩
      have := ((Fintype.equivFin (Copies c)).symm i).2
      change Fin (c (label c i)) at this
      rw [e] at this; exact Fin.pos this
    · obtain ⟨j,hj⟩ : ∃ j : Fin 3, label c i = j.castSucc := ⟨⟨(label c i).val,by omega⟩,rfl⟩
      exact Or.inr ⟨j,(kinds j _).mpr hj⟩
  · rw [voters_congr fun i => kinds k (label c i),count]
  · rw [voters_congr fun i => turns (label c i),count]

theorem build_one (hA : 5 ≤ Fintype.card A) (t : ℕ) : ∃ (g : Fin 4 → A) (rank : Fin (3 * t + 1) → A → ℕ),
    Function.Injective g ∧ (∀ i, Prefix 3 (rank i)) ∧ ShapeOne g rank t := by
  obtain ⟨g,rank,hg,hr,all,k,_⟩ := build (n := 3 * t + 1) hA ![t,t,t+1,0] (by simp [Fin.sum_univ_succ]; ring)
  exact ⟨g,rank,hg,hr,fun i => (all i).resolve_left fun h => absurd h.2 (by simp),k 0,k 1,k 2⟩

theorem build_two (hA : 5 ≤ Fintype.card A) (t : ℕ) : ∃ (g : Fin 4 → A) (rank : Fin (3 * t + 2) → A → ℕ),
    Function.Injective g ∧ (∀ i, Prefix 3 (rank i)) ∧ ShapeTwo g rank t := by
  obtain ⟨g,rank,hg,hr,all,k,l⟩ := build (n := 3 * t + 2) hA ![t,t,t+1,1] (by simp [Fin.sum_univ_succ]; ring)
  exact ⟨g,rank,hg,hr,fun i => (all i).imp_left And.left,k 0,k 1,k 2,l⟩

/-! ### Large electorates -/

theorem deficit_one_le {n : ℝ} (hn : 1 ≤ n) : deficitOne n ≤ (31104 : ℤ) / (70560 * n^2) := by
  unfold deficitOne
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast; nlinarith

theorem deficit_two_le {n : ℝ} (hn : 1 ≤ n) : deficitTwo n ≤ (26028 : ℤ) / (70560 * n^2) := by
  have h : 0 < 5 * n - 1 := by linarith
  unfold deficitTwo
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have n2 : 0 ≤ (n - 1) * n := mul_nonneg (by linarith) (by linarith)
  have n3 : 0 ≤ (n - 1) * n * n := mul_nonneg n2 (by linarith)
  have key : 175 * n * (1205 * n^2 - 164 * n + 287) ≤ 1205 * ((5 * n - 1) * (35 * n^2 + 7 * n + 8)) := by
    nlinarith
  have := mul_le_mul_of_nonneg_left key (show (0:ℝ) ≤ n * 1209.6 by positivity)
  push_cast; nlinarith

/-- For large electorates a loss at least that of the best rounding forces its
shape. The bound on t is the same for all numbers of candidates. -/
theorem shape_forced : ∃ T : ℕ, 100 ≤ T ∧ ∀ {A : Type} [Fintype A] [DecidableEq A] [Nonempty A], ∀ t, T ≤ t →
    (∀ rank : Fin (3 * t + 1) → A → ℕ, (∀ i, Prefix 3 (rank i)) →
      2/7 - deficitOne ((3 * t + 1 : ℕ) : ℝ) ≤ loss rank (equal (3 * t + 1)) →
      ∃ g : Fin 4 → A, Function.Injective g ∧ ShapeOne g rank t) ∧
    (∀ rank : Fin (3 * t + 2) → A → ℕ, (∀ i, Prefix 3 (rank i)) →
      2/7 - deficitTwo ((3 * t + 2 : ℕ) : ℝ) ≤ loss rank (equal (3 * t + 2)) →
      ∃ g : Fin 4 → A, Function.Injective g ∧ ShapeTwo g rank t) := by
  obtain ⟨K,K1,near⟩ := near_profile
  obtain ⟨N,hN⟩ := exists_nat_ge (10^9 * K^3)
  refine ⟨max 100 N,le_max_left _ _,?_⟩
  intro A _ _ _ t ht
  have t100 := (le_max_left _ _).trans ht
  have tN := (le_max_right _ _).trans ht
  have step {n : ℕ} (hn : 3 * t + 1 ≤ n) {rank : Fin n → A → ℕ} (hr : ∀ i, Prefix 3 (rank i)) {c : ℤ}
      (c0 : 0 ≤ c) (c1 : c ≤ 31104) (hl : 2/7 - c / (70560 * (n:ℝ)^2) ≤ loss rank (equal n)) :
      ∃ (g : Fin 4 → A) (spot : Fin n → Fin 4 → Fin 4), Function.Injective g ∧
        (∀ i, At g (rank i) (spot i)) ∧ (∀ i, ∃ w, spot i = types w) ∧ second (rows spot) (cols spot) ≤ c := by
    have np : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have c1' : (c:ℝ) ≤ 70560 := by exact_mod_cast c1.trans (by norm_num)
    have weak : 2/7 - 1 / (n:ℝ)^2 ≤ loss rank (equal n) := by
      refine le_trans (sub_le_sub_left ?_ _) hl
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (n:ℝ)]
    obtain ⟨g,spot,h,hp⟩ := near (by omega) hr weak
    have big : 10^9 * K^3 ≤ n := hN.trans (by exact_mod_cast (by omega : N ≤ n))
    obtain ⟨all,le⟩ := h.twelve K1 big hp c0 c1 hl
    exact ⟨g,spot,h.inj,h.at_spot,all,le⟩
  have card {g : Fin 4 → A} (hg : Function.Injective g) : 3 ≤ Fintype.card A := by
    have := Fintype.card_le_of_injective g hg
    rw [Fintype.card_fin] at this; omega
  have one (k : ℕ) : (1:ℝ) ≤ ((3 * t + (k + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 3 * t + (k + 1))
  constructor
  · intro rank hr hl
    obtain ⟨g,spot,hg,hs,all,le⟩ := step le_rfl hr (c := 31104) (by norm_num) le_rfl
      ((sub_le_sub_left (deficit_one_le (one 0)) _).trans hl)
    exact (shapes (card hg) hg hr hs all).1 rfl le
  · intro rank hr hl
    obtain ⟨g,spot,hg,hs,all,le⟩ := step (by omega) hr (c := 26028) (by norm_num) (by norm_num)
      ((sub_le_sub_left (deficit_two_le (one 1)) _).trans hl)
    exact (shapes (card hg) hg hr hs all).2 rfl le

/-- Electorates with 3t voters lose at most 2/7, with equality exactly for t
main ballots of each kind. -/
theorem whole_zero [Nonempty A] (ht : 0 < t) {rank : Fin (3 * t) → A → ℕ} (hr : ∀ i, Prefix 3 (rank i)) :
    loss rank (equal (3 * t)) = 2/7 ↔ ∃ g : Fin 4 → A, Function.Injective g ∧ (∀ i, ∃ k, Kind g k (rank i)) ∧
      ∀ k, voters (fun i => Kind g k (rank i)) = t := by
  have t0 : (0:ℝ) < t := by exact_mod_cast ht
  rw [maximizers (equal_lottery (by omega)) (fun i => by simp only [equal]; positivity) hr]
  refine exists_congr fun g => and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun k => ?_
  simp only [equal]
  rw [← mul_sum,hits]
  push_cast
  constructor
  · intro h; field_simp at h; exact_mod_cast h
  · intro h; rw [h]; field_simp

/-- The worst loss with 3t voters. -/
theorem worst_zero {m : ℕ} (hm : 5 ≤ m) (ht : 0 < t) : worst (m := m) (Prefix 3) (3 * t) = 2/7 := by
  have : Nonempty (Fin m) := ⟨⟨0,by omega⟩⟩
  have hn : 0 < 3 * t := by omega
  refine le_antisymm (worst_le hn (prefix_exists m 3) fun rank hr => at_most (equal_lottery hn) hr) ?_
  obtain ⟨g,rank,hg,hr,all,k,_⟩ := build (A := Fin m) (n := 3 * t) (by simpa using hm) ![t,t,t,0]
    (by simp [Fin.sum_univ_succ]; ring)
  have e := (whole_zero ht hr).mpr ⟨g,hg,fun i => (all i).resolve_left fun h => absurd h.2 (by simp),fun j => by
    rw [k j]; fin_cases j <;> rfl⟩
  exact e ▸ loss_le_worst hn hr

/-- Three reported places and n = 3t + r voters, for large t: the worst losses
and exactly the elections that reach them. -/
theorem whole_three : ∃ T : ℕ, ∀ m, 5 ≤ m → ∀ t, T ≤ t →
    (worst (m := m) (Prefix 3) (3 * t + 1) = 2/7 - deficitOne ((3 * t + 1 : ℕ) : ℝ) ∧
      ∀ rank : Fin (3 * t + 1) → Fin m → ℕ, (∀ i, Prefix 3 (rank i)) →
        (loss rank (equal _) = worst (m := m) (Prefix 3) (3 * t + 1) ↔
          ∃ g : Fin 4 → Fin m, Function.Injective g ∧ ShapeOne g rank t)) ∧
    (worst (m := m) (Prefix 3) (3 * t + 2) = 2/7 - deficitTwo ((3 * t + 2 : ℕ) : ℝ) ∧
      ∀ rank : Fin (3 * t + 2) → Fin m → ℕ, (∀ i, Prefix 3 (rank i)) →
        (loss rank (equal _) = worst (m := m) (Prefix 3) (3 * t + 2) ↔
          ∃ g : Fin 4 → Fin m, Function.Injective g ∧ ShapeTwo g rank t)) := by
  obtain ⟨T,T100,forced⟩ := shape_forced
  refine ⟨T,fun m hm t ht => ?_⟩
  have : Nonempty (Fin m) := ⟨⟨0,by omega⟩⟩
  have t100 := T100.trans ht
  have hA : 5 ≤ Fintype.card (Fin m) := by simpa using hm
  have wrap {n : ℕ} (hn : 0 < n) {y : ℝ} {shape : (Fin 4 → Fin m) → (Fin n → Fin m → ℕ) → Prop}
      (force : ∀ rank : Fin n → Fin m → ℕ, (∀ i, Prefix 3 (rank i)) → y ≤ loss rank (equal n) →
        ∃ g : Fin 4 → Fin m, Function.Injective g ∧ shape g rank)
      (value : ∀ g rank, Function.Injective g → shape g rank → loss rank (equal n) = y)
      (some : ∃ g rank, Function.Injective g ∧ (∀ i, Prefix 3 (rank i)) ∧ shape g rank) :
      worst (m := m) (Prefix 3) n = y ∧ ∀ rank : Fin n → Fin m → ℕ, (∀ i, Prefix 3 (rank i)) →
        (loss rank (equal n) = worst (m := m) (Prefix 3) n ↔
          ∃ g : Fin 4 → Fin m, Function.Injective g ∧ shape g rank) := by
    have e : worst (m := m) (Prefix 3) n = y := by
      refine le_antisymm (worst_le hn (prefix_exists m 3) fun rank hr => ?_) ?_
      · by_contra! h
        obtain ⟨g,hg,s⟩ := force rank hr h.le
        exact h.ne' (value g rank hg s)
      · obtain ⟨g,rank,hg,hr,s⟩ := some
        exact value g rank hg s ▸ loss_le_worst hn hr
    refine ⟨e,fun rank hr => ⟨fun h => force rank hr (h.trans e).ge,?_⟩⟩
    rintro ⟨g,hg,s⟩
    rw [e,value g rank hg s]
  exact ⟨wrap (by omega) (forced t ht).1 (fun g rank hg s => one_value t100 rfl hg s) (build_one hA t),
    wrap (by omega) (forced t ht).2 (fun g rank hg s => two_value t100 rfl hg s) (build_two hA t)⟩

/-- The square root in `near_maximum` is needed: elections within ε of 2/7 can
have frequencies that miss 1/3 by √ε / 3, whichever names are chosen. -/
theorem root_needed {δ : ℝ} (hδ : 0 < δ) : ∃ (n : ℕ) (rank : Fin n → Fin 5 → ℕ) (ε : ℝ), 0 < ε ∧ ε ≤ δ ∧
    (∀ i, Prefix 3 (rank i)) ∧ 2/7 - ε ≤ loss rank (equal n) ∧
    ∀ (g : Fin 4 → Fin 5) k, √ε / 3 ≤ |∑ i, equal n i * hit g k (rank i) - 1/3| := by
  obtain ⟨N,hN⟩ := exists_nat_ge (1 / δ)
  let t := max 100 N
  obtain ⟨n,hn⟩ : ∃ n, n = 3 * t + 1 := ⟨_,rfl⟩
  obtain ⟨g,rank,hg,hr,s⟩ : ∃ (g : Fin 4 → Fin 5) (rank : Fin n → Fin 5 → ℕ), Function.Injective g ∧
      (∀ i, Prefix 3 (rank i)) ∧ ShapeOne g rank t := by rw [hn]; exact build_one (by simp) t
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have np : (0:ℝ) < n := by linarith
  refine ⟨n,rank,1 / (n:ℝ)^2,by positivity,?_,hr,?_,fun g k => ?_⟩
  · have : 1 / δ ≤ n := hN.trans (by exact_mod_cast (by omega : N ≤ n))
    rw [div_le_iff₀ hδ] at this
    rw [div_le_iff₀ (by positivity)]; nlinarith
  · rw [one_value (le_max_left _ _) hn hg s]
    refine sub_le_sub_left ((deficit_one_le n1).trans ?_) _
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast; nlinarith [sq_nonneg (n:ℝ)]
  · rw [Real.sqrt_div zero_le_one,Real.sqrt_one,Real.sqrt_sq np.le]
    simp only [equal]
    rw [← mul_sum,hits]
    generalize voters (fun i => Kind g k (rank i)) = c
    have e : 1 / (n:ℝ) * c - 1/3 = ((3 * c - n : ℤ) : ℝ) / (3 * n) := by push_cast; field_simp
    have one : (1:ℝ) ≤ |((3 * c - n : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (show (3 * c - n : ℤ) ≠ 0 by push_cast [hn]; omega)
    rw [e,abs_div,abs_of_pos (by positivity : (0:ℝ) < 3 * n),div_div,mul_comm (n:ℝ) 3]
    exact div_le_div_of_nonneg_right one (by positivity)

#print axioms root_needed
#print axioms whole_zero
#print axioms worst_zero
#print axioms whole_three
end FourRanks.Three
