import WholeShape

/-! Whole voters with three reported places: the paper's formulas for large
electorates. With 3t voters the bound 2/7 is attained. One more voter adds a
main ballot, and two more voters add a main ballot and a ballot B A x. -/
open Finset
noncomputable section
namespace FourRanks.Three
open Core.Insert (Prefix pos)
variable {A : Type} [Fintype A] [DecidableEq A] {n t : ℕ} {rank : Fin n → A → ℕ} {g : Fin 4 → A} {r : A → ℕ}

omit [Fintype A] [DecidableEq A] in
theorem hits (k : Fin 3) : ∑ i, hit g k (rank i) = voters fun i => Kind g k (rank i) := by
  classical
  simp only [hit_eq,voters,sum_boole]

/-- One for a ballot B A x. -/
def turned (g : Fin 4 → A) (r : A → ℕ) : ℝ := by classical exact if Turn g 1 0 r then 1 else 0

omit [Fintype A] [DecidableEq A] in
theorem turned_eq (r : A → ℕ) [Decidable (Turn g 1 0 r)] : turned g r = if Turn g 1 0 r then 1 else 0 := by
  unfold turned; congr

omit [Fintype A] [DecidableEq A] in
theorem turned_sum : ∑ i, turned g (rank i) = voters fun i => Turn g 1 0 (rank i) := by
  classical
  simp only [turned_eq,voters,sum_boole]

theorem main_ne : ∀ k : Fin 3, k.castLE (by norm_num : 3 ≤ 12) ≠ code 1 0 := by decide

/-- Each ballot has exactly one of the four kinds. -/
theorem split_ballot (hg : Function.Injective g) (h : Turn g 1 0 r ∨ ∃ k, Kind g k r) :
    ∑ k, hit g k r + turned g r = 1 ∧ ∀ a b, entry r (g a) (g b) =
      ∑ k : Fin 3, hit g k r * (pay (types (k.castLE (by norm_num))) a b / 12) +
        turned g r * (pay (types 8) a b / 12) := by
  classical
  have apart {k : Fin 3} (hk : Kind g k r) (ht : Turn g 1 0 r) : False := by
    exact main_ne k (types_inj ((hk.at hg).unique (ht.at hg (by decide))))
  rcases h with ht|⟨k,hk⟩
  · have none (k) : hit g k r = 0 := by rw [hit_eq]; exact if_neg fun h => apart h ht
    have one : turned g r = 1 := by rw [turned_eq]; exact if_pos ht
    simp only [none,one,sum_const_zero,zero_mul,one_mul,zero_add,true_and]
    exact fun a b => (ht.at hg (by decide)).entry hg a b
  · have one (j) : hit g j r = if j = k then 1 else 0 := by
      rw [hit_eq]; exact if_congr ⟨fun h => h.unique hg hk,fun h => h ▸ hk⟩ rfl rfl
    have none : turned g r = 0 := by rw [turned_eq]; exact if_neg fun h => apart hk h
    simp only [one,none,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,if_true,add_zero,true_and]
    exact fun a b => (hk.at hg).entry hg a b

/-- The accumulated regrets among the four names. -/
theorem split_sum (hg : Function.Injective g) (h : ∀ i, Turn g 1 0 (rank i) ∨ ∃ k, Kind g k (rank i)) (a b : Fin 4) :
    ∑ i, entry (rank i) (g a) (g b) =
      ∑ k : Fin 3, (voters fun i => Kind g k (rank i) : ℝ) * (pay (types (k.castLE (by norm_num))) a b / 12) +
        (voters fun i => Turn g 1 0 (rank i) : ℝ) * (pay (types 8) a b / 12) := by
  rw [sum_congr rfl fun i _ => (split_ballot hg (h i)).2 a b,sum_add_distrib,sum_comm]
  simp only [← sum_mul,hits,turned_sum]

theorem others_sum (hg : Function.Injective g) (h : ∀ i, Turn g 1 0 (rank i) ∨ ∃ k, Kind g k (rank i)) :
    ∑ i, (1 - ∑ k, hit g k (rank i)) = (voters fun i => Turn g 1 0 (rank i) : ℝ) := by
  rw [← turned_sum]
  exact sum_congr rfl fun i _ => by linarith [(split_ballot hg (h i)).1]

theorem table4 : ∀ a b, pay (types 0) a b = ![![0,12,12,12],![0,0,3,0],![0,3,0,0],![0,6,6,0]] a b ∧
    pay (types 1) a b = ![![0,0,3,0],![12,0,12,12],![3,0,0,0],![6,0,6,0]] a b ∧
    pay (types 2) a b = ![![0,3,0,0],![3,0,0,0],![12,12,0,12],![6,6,0,0]] a b ∧
    pay (types 8) a b = ![![0,0,6,6],![12,0,12,12],![0,0,0,3],![0,0,3,0]] a b := by decide +kernel

/-- Accumulated regrets of the first shape, in the order A, B, C, D. -/
def tableOne (T : ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![0,5*T/4 + 1/4,5*T/4,T],![5*T/4 + 1/4,0,5*T/4,T],![5*T/4 + 1,5*T/4 + 1,0,T + 1],![T + 1/2,T + 1/2,T,0]]

/-- Accumulated regrets of the second shape. -/
def tableTwo (T : ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![0,5*T/4 + 1/4,5*T/4 + 1/2,T + 1/2],![5*T/4 + 5/4,0,5*T/4 + 1,T + 1],![5*T/4 + 1,5*T/4 + 1,0,T + 5/4],
    ![T + 1/2,T + 1/2,T + 1/4,0]]

theorem sum_one (T : ℝ) (a b : Fin 4) : T * (pay (types 0) a b / 12) + T * (pay (types 1) a b / 12) +
    (T + 1) * (pay (types 2) a b / 12) = tableOne T a b := by
  obtain ⟨h₀,h₁,h₂,_⟩ := table4 a b
  rw [h₀,h₁,h₂]
  fin_cases a <;> fin_cases b <;> simp [tableOne] <;> ring

theorem sum_two (T : ℝ) (a b : Fin 4) : T * (pay (types 0) a b / 12) + T * (pay (types 1) a b / 12) +
    (T + 1) * (pay (types 2) a b / 12) + pay (types 8) a b / 12 = tableTwo T a b := by
  obtain ⟨h₀,h₁,h₂,h₈⟩ := table4 a b
  rw [h₀,h₁,h₂,h₈]
  fin_cases a <;> fin_cases b <;> simp [tableTwo] <;> ring

/-- The deficit for 3t + 1 voters. -/
def deficitOne (n : ℝ) : ℝ := 108 / (7 * (35 * n^2 + 14 * n + 5))

/-- The deficit for 3t + 2 voters. -/
def deficitTwo (n : ℝ) : ℝ :=
  3 * (1205 * n^2 - 164 * n + 287) / (56 * n * (5 * n - 1) * (35 * n^2 + 7 * n + 8))

theorem one_value [Nonempty A] (ht : 100 ≤ t) (hn : n = 3 * t + 1) (hg : Function.Injective g)
    (h : ShapeOne g rank t) : loss rank (equal n) = 2/7 - deficitOne n := by
  obtain ⟨all,k₀,k₁,k₂⟩ := h
  have all' (i) : Turn g 1 0 (rank i) ∨ ∃ k, Kind g k (rank i) := Or.inr (all i)
  have none : voters (fun i => Turn g 1 0 (rank i)) = 0 := by
    classical
    unfold voters
    rw [card_eq_zero,filter_eq_empty_iff]
    intro i _ h
    obtain ⟨k,hk⟩ := all i
    exact main_ne k (types_inj ((hk.at hg).unique (h.at hg (by decide))))
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le ht
  have s0 : (0:ℝ) ≤ s := Nat.cast_nonneg s
  have s2 := pow_nonneg s0 2; have s3 := pow_nonneg s0 3; have s4 := pow_nonneg s0 4
  set T : ℝ := 100 + s with hT
  have T0 : 0 < T := by positivity
  have cast : ((100 + s : ℕ) : ℝ) = T := by push_cast; rfl
  have nT : (n : ℝ) = 3 * T + 1 := by rw [hn]; push_cast; ring
  have cast1 : ((100 + s + 1 : ℕ) : ℝ) = T + 1 := by push_cast; ring
  have ent (a b) : ∑ i, entry (rank i) (g a) (g b) = tableOne T a b := by
    rw [split_sum hg all',Fin.sum_univ_three,k₀,k₁,k₂,none,cast,cast1,Nat.cast_zero,zero_mul,add_zero]
    exact sum_one T a b
  have value := exact_value (P := 175*T^3 + 175*T^2 + 58*T + 6) (D := 150*T^4 + 200*T^3 + 74*T^2 + 8*T)
    (p := ![50*T^3 + 20*T^2 + 2*T,50*T^3 + 20*T^2 + 2*T,50*T^3 + 110*T^2 + 50*T + 6,25*T^3 + 25*T^2 + 4*T])
    (q := ![50*T^3 + 70*T^2 + 32*T + 4,50*T^3 + 70*T^2 + 32*T + 4,50*T^3 + 10*T^2,25*T^3 + 25*T^2 - 6*T - 2])
    (rank := rank) (n := n) (by omega) hg ent (by positivity)
    (fun a => by fin_cases a <;> simp <;> positivity)
    (fun a => by
      fin_cases a <;> simp <;> try positivity
      rw [hT]; nlinarith)
    (by simp [Fin.sum_univ_succ]; ring) (by simp [Fin.sum_univ_succ]; ring)
    (fun a => by fin_cases a <;> simp [Fin.sum_univ_four,tableOne] <;> ring)
    (fun b => by fin_cases b <;> simp [Fin.sum_univ_four,tableOne] <;> ring)
    (fun k => by fin_cases k <;> simp <;> rw [hT] <;> nlinarith)
    (by rw [others_sum hg all',none,nT,Nat.cast_zero,add_zero,hT]; nlinarith)
    (by
      simp only [Fin.sum_univ_three,hits,k₀,k₁,k₂]
      rw [cast,cast1]
      simp
      rw [hT]; nlinarith)
  rw [value,nT,deficitOne]
  have e : 175*T^3 + 175*T^2 + 58*T + 6 = (5*T + 1) * (35*T^2 + 28*T + 6) := by ring
  have f : 35 * (3*T + 1)^2 + 14 * (3*T + 1) + 5 = 9 * (35*T^2 + 28*T + 6) := by ring
  rw [e,f]
  field_simp; ring

theorem two_value [Nonempty A] (ht : 100 ≤ t) (hn : n = 3 * t + 2) (hg : Function.Injective g)
    (h : ShapeTwo g rank t) : loss rank (equal n) = 2/7 - deficitTwo n := by
  obtain ⟨all,k₀,k₁,k₂,one⟩ := h
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le ht
  have s0 : (0:ℝ) ≤ s := Nat.cast_nonneg s
  have s2 := pow_nonneg s0 2; have s3 := pow_nonneg s0 3; have s4 := pow_nonneg s0 4
  set T : ℝ := 100 + s with hT
  have T0 : 0 < T := by positivity
  have cast : ((100 + s : ℕ) : ℝ) = T := by push_cast; rfl
  have nT : (n : ℝ) = 3 * T + 2 := by rw [hn]; push_cast; ring
  have cast1 : ((100 + s + 1 : ℕ) : ℝ) = T + 1 := by push_cast; ring
  have ent (a b) : ∑ i, entry (rank i) (g a) (g b) = tableTwo T a b := by
    rw [split_sum hg all,Fin.sum_univ_three,k₀,k₁,k₂,one,cast,cast1,Nat.cast_one,one_mul]
    exact sum_two T a b
  have value := exact_value (P := 350*T^3 + 700*T^2 + 474*T + 108)
    (D := (3600*T^4 + 9600*T^3 + 9159*T^2 + 3696*T + 513) / 12)
    (p := ![100*T^3 + 135*T^2 + 38*T - 9,100*T^3 + 275*T^2 + 234*T + 63,100*T^3 + 265*T^2 + 220*T + 63,
      50*T^3 + 25*T^2 - 18*T - 9])
    (q := ![100*T^3 + 225*T^2 + 170*T + 45,100*T^3 + 145*T^2 + 70*T + 9,100*T^3 + 155*T^2 + 72*T + 9,
      50*T^3 + 175*T^2 + 162*T + 45])
    (rank := rank) (n := n) (by omega) hg ent (by positivity)
    (fun a => by
      fin_cases a <;> simp <;> try positivity
      all_goals rw [hT]; nlinarith)
    (fun a => by fin_cases a <;> simp <;> positivity)
    (by simp [Fin.sum_univ_succ]; ring) (by simp [Fin.sum_univ_succ]; ring)
    (fun a => by fin_cases a <;> simp [Fin.sum_univ_four,tableTwo] <;> ring)
    (fun b => by fin_cases b <;> simp [Fin.sum_univ_four,tableTwo] <;> ring)
    (fun k => by fin_cases k <;> simp <;> rw [hT] <;> nlinarith)
    (by rw [others_sum hg all,one,nT,Nat.cast_one,hT]; nlinarith)
    (by
      simp only [Fin.sum_univ_three,hits,k₀,k₁,k₂]
      rw [cast,cast1]
      simp
      rw [hT]; nlinarith)
  rw [value,nT,deficitTwo]
  have e₁ : 350*T^3 + 700*T^2 + 474*T + 108 = 2 * (5*T + 3) * (35*T^2 + 49*T + 18) := by ring
  have e₂ : 5 * (3*T + 2) - 1 = 3 * (5*T + 3) := by ring
  have e₃ : 35 * (3*T + 2)^2 + 7 * (3*T + 2) + 8 = 9 * (35*T^2 + 49*T + 18) := by ring
  rw [e₁,e₂,e₃]
  field_simp; ring

#print axioms one_value
#print axioms two_value
end FourRanks.Three
