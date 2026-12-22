import WholeNear

/-! Whole voters with three reported places, sixth part: the exact loss of the
two shapes. Both optimal lotteries have polynomial weights in t. -/
open Finset
noncomputable section
namespace FourRanks.Three
open Core.Insert (Prefix pos pos_one)
open Solve (lift lift_at lift_out lift_row lift_col lift_lottery entry_below)
variable {A : Type} [Fintype A] [DecidableEq A] {n t : ℕ} {rank : Fin n → A → ℕ} {g : Fin 4 → A} {r : A → ℕ}

/-- An outside winner loses to the favorite and to the common second choice. -/
theorem outside_winner (hg : Function.Injective g) {q : A → ℝ} (hq : lottery q) {k : Fin 3} (hk : Kind g k r)
    {x : A} (hx : x ∉ Set.range g) : q (g k.castSucc) + q (g 3) / 2 ≤ col (entry r) q x := by
  obtain ⟨y,hy,he⟩ := hk
  obtain ⟨h₁,h₂,_⟩ := ballot_places he
  have ne (i) : g i ≠ x := fun e => hx ⟨i,e⟩
  have far : 3 ≤ pos r x := by
    by_cases h : x ∈ Set.range ![g k.castSucc,g 3,y]
    · obtain ⟨j,rfl⟩ := h
      fin_cases j
      · exact absurd rfl (ne _)
      · exact absurd rfl (ne _)
      · exact (place_shown he 2).ge
    · rw [place_other he h]; norm_num
  have e₁ : entry r (g k.castSucc) x = 1 := by
    rw [entry_below (ne _) (by omega),h₁]; norm_num
  have e₂ : entry r (g 3) x = 1/2 := by
    rw [entry_below (ne _) (by omega),h₂]; norm_num
  have d : g k.castSucc ≠ g 3 := hg.ne (Fin.castSucc_lt_last k).ne
  have : q (g k.castSucc) * entry r (g k.castSucc) x + q (g 3) * entry r (g 3) x ≤ col (entry r) q x := by
    rw [← sum_pair d (f := fun a => q a * entry r a x)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun a _ _ => mul_nonneg (hq.1 a) (entry_nonneg r a x)
  rw [e₁,e₂] at this; linarith

/-- Polynomial weights that equalize rows and columns give the exact loss. The
last two hypotheses control the names outside the four. -/
theorem exact_value [Nonempty A] (hn : 0 < n) (hg : Function.Injective g) {N : Fin 4 → Fin 4 → ℝ}
    (hN : ∀ a b, ∑ i, entry (rank i) (g a) (g b) = N a b) {p q : Fin 4 → ℝ} {P D : ℝ} (hP : 0 < P)
    (p0 : ∀ a, 0 ≤ p a) (q0 : ∀ a, 0 ≤ q a) (p1 : ∑ a, p a = P) (q1 : ∑ a, q a = P)
    (hr : ∀ a, ∑ b, N a b * p b = D) (hc : ∀ b, ∑ a, q a * N a b = D)
    (cap : ∀ k : Fin 3, p k.castSucc ≤ 3/10 * P)
    (few : (n / 5 + ∑ i, (1 - ∑ k, hit g k (rank i))) * P ≤ D)
    (many : D ≤ ∑ k : Fin 3, (∑ i, hit g k (rank i)) * (q k.castSucc + q 3 / 2)) :
    loss rank (equal n) = D / (n * P) := by
  have np : (0:ℝ) < n := by exact_mod_cast hn
  let e : Fin 4 ↪ A := ⟨g,hg⟩
  have lp : lottery fun a => p a / P := ⟨fun a => div_nonneg (p0 a) hP.le,by rw [← sum_div,p1,div_self hP.ne']⟩
  have lq : lottery fun a => q a / P := ⟨fun a => div_nonneg (q0 a) hP.le,by rw [← sum_div,q1,div_self hP.ne']⟩
  have ent (a b) : matrix rank (equal n) (g a) (g b) = N a b / n := by
    simp only [matrix,equal,← mul_sum,hN]; ring
  have mem (y : A) : y ∉ Set.range g → y ∉ univ.map e := fun n m => by
    obtain ⟨a,_,rfl⟩ := mem_map.mp m; exact n ⟨a,rfl⟩
  rw [loss_value (equal_lottery hn)]
  apply le_antisymm
  · refine value_le (lift_lottery (e := e) lp) fun x => ?_
    by_cases hx : x ∈ Set.range g
    · obtain ⟨a,rfl⟩ := hx
      refine le_of_eq ?_
      rw [lift_row,← hr a,sum_div]
      refine sum_congr rfl fun b _ => ?_
      change _ * matrix rank (equal n) (g a) (g b) = _
      rw [ent]; field_simp
    · have cap' (k : Fin 3) : lift e (fun a => p a / P) (g k.castSucc) ≤ 3/10 := by
        change lift e _ (e k.castSucc) ≤ _
        rw [lift_at,div_le_iff₀ hP]; exact cap k
      rw [row_average']
      refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (outside_main hg (lift_lottery (e := e) lp)
        (fun y hy => lift_out (mem y hy)) cap' hx) ((equal_lottery hn).1 i)).trans ?_
      have s : ∑ i, equal n i * (1/5 + (1 - ∑ k, hit g k (rank i))) =
          (n / 5 + ∑ i, (1 - ∑ k, hit g k (rank i))) / n := by
        simp only [equal,← mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
        ring
      rw [s,div_le_div_iff₀ np (by positivity)]
      calc _ = n * ((n / 5 + ∑ i, (1 - ∑ k, hit g k (rank i))) * P) := by ring
        _ ≤ n * D := mul_le_mul_of_nonneg_left few np.le
        _ = D * n := mul_comm _ _
  · refine le_value (lift_lottery (e := e) lq) fun x => ?_
    by_cases hx : x ∈ Set.range g
    · obtain ⟨b,rfl⟩ := hx
      refine le_of_eq ?_
      rw [lift_col,← hc b,sum_div]
      refine sum_congr rfl fun a _ => ?_
      change _ = _ * matrix rank (equal n) (g a) (g b)
      rw [ent]; field_simp
    · classical
      have each (i) : ∑ k : Fin 3, hit g k (rank i) * ((q k.castSucc + q 3 / 2) / P) ≤
          col (entry (rank i)) (lift e fun a => q a / P) x := by
        by_cases some : ∃ k, Kind g k (rank i)
        · obtain ⟨k,hk⟩ := some
          have one (j) : hit g j (rank i) = if j = k then 1 else 0 := by
            rw [hit_eq]; exact if_congr ⟨fun h => h.unique hg hk,fun h => h ▸ hk⟩ rfl rfl
          simp only [one,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,if_true]
          refine le_trans (le_of_eq ?_) (outside_winner hg (lift_lottery (e := e) lq) hk hx)
          change _ = lift e _ (e _) + lift e _ (e 3) / 2
          rw [lift_at,lift_at]; ring
        · have none (k) : hit g k (rank i) = 0 := by rw [hit_eq]; exact if_neg fun h => some ⟨k,h⟩
          simp only [none,zero_mul,sum_const_zero]
          exact sum_nonneg fun a _ => mul_nonneg ((lift_lottery (e := e) lq).1 a) (entry_nonneg _ _ _)
      rw [col_average]
      refine le_trans ?_ (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (each i) ((equal_lottery hn).1 i))
      have s : ∑ i, equal n i * ∑ k : Fin 3, hit g k (rank i) * ((q k.castSucc + q 3 / 2) / P) =
          (∑ k : Fin 3, (∑ i, hit g k (rank i)) * (q k.castSucc + q 3 / 2)) / (n * P) := by
        simp only [equal,← mul_sum]
        rw [sum_comm,mul_sum,sum_div]
        refine sum_congr rfl fun k _ => ?_
        rw [← sum_mul]; field_simp
      rw [s]
      exact div_le_div_of_nonneg_right many (by positivity)

#print axioms outside_winner
#print axioms exact_value
end FourRanks.Three
