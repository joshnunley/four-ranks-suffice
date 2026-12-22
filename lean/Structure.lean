import ThreeSolve

/-! The paper's structure theorem. When the loss is at least 18/65 with full
rankings, or at least 0.27821 with four reported places, exactly three names
occur in the first two places on more than 1/8 of the ballots. The unique
optimal lottery is positive on these names and has a closed form. -/
open Finset Matrix
noncomputable section
namespace FourRanks.Solve
open Core.Insert (pos)
variable {A V : Type} [Fintype A] [DecidableEq A] [Fintype V] {rank : V → A → ℕ} {v : V → ℝ}
  {g h : ℝ} {e : Fin 3 ↪ A}

/-- Weight of the ballots that place x first or second. -/
def topTwo (rank : V → A → ℕ) (v : V → ℝ) (x : A) : ℝ :=
  ∑ i, v i * if pos (rank i) x ≤ 2 then 1 else 0

/-- The regret matrix on three names. -/
def sub (rank : V → A → ℕ) (v : V → ℝ) (e : Fin 3 ↪ A) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of (core (matrix rank v) e)

theorem Decided.rigid (d : Decided rank v e) (pos : 0 < loss rank v) : Rigid (sub rank v e) (loss rank v) :=
  ⟨d.value,pos,fun q hq hb a => by linarith [(d.balanced q hq hb a).1]⟩

/-- An optimal lottery uses only the three names. -/
theorem Decided.support [Nonempty A] (d : Decided rank v e) {p : A → ℝ} (hp : lottery p)
    (hr : ∀ a, row (matrix rank v) a p ≤ loss rank v) : ∀ x ∉ univ.map e, p x = 0 := by
  obtain ⟨_,q,_,hq,_,hc⟩ := saddle (core (matrix rank v) e)
  rw [d.value] at hc
  have cols (x) : loss rank v ≤ col (matrix rank v) (lift e q) x := by
    by_cases hx : x ∈ univ.map e
    · obtain ⟨b,_,rfl⟩ := mem_map.mp hx; rw [lift_col]; exact hc b
    · exact (d.outside q hq hc x hx).le
  have zero : ∑ x, p x * (col (matrix rank v) (lift e q) x - loss rank v) = 0 := by
    refine le_antisymm ?_ (sum_nonneg fun x _ => mul_nonneg (hp.1 x) (sub_nonneg.mpr (cols x)))
    simp only [mul_sub,sum_sub_distrib,← sum_mul,hp.2,one_mul]
    rw [← by_cols]
    exact sub_nonpos.mpr (form_le (lift_lottery hq) hr)
  intro x hx
  have := (sum_eq_zero_iff_of_nonneg fun x _ => mul_nonneg (hp.1 x) (sub_nonneg.mpr (cols x))).mp
    zero x (mem_univ x)
  exact (mul_eq_zero.mp this).resolve_right (sub_pos.mpr (d.outside q hq hc x hx)).ne'

/-- The optimal lottery on the three names, and its uniqueness. -/
theorem Decided.optimal [Nonempty A] (d : Decided rank v e) (pos : 0 < loss rank v)
    {p : A → ℝ} (hp : lottery p) (hr : ∀ a, row (matrix rank v) a p ≤ loss rank v) :
    mass (sub rank v e) ≠ 0 ∧ loss rank v = (sub rank v e).det / mass (sub rank v e) ∧
      p = lift e (formula (sub rank v e)) ∧ ∀ a, 0 < p (e a) := by
  have out := d.support hp hr
  have shape : p = lift e (p ∘ e) := by
    funext x
    by_cases hx : x ∈ univ.map e
    · obtain ⟨a,_,rfl⟩ := mem_map.mp hx; rw [lift_at]; rfl
    · rw [out x hx,lift_out hx]
  have hp' : lottery (p ∘ e) := by
    refine ⟨fun a => hp.1 _,?_⟩
    have := lift_sum e (p ∘ e) fun _ => 1
    rw [← shape] at this
    simpa [hp.2] using this.symm
  obtain ⟨m,val,form,positive⟩ := (d.rigid pos).solution hp' fun a => by
    have := hr (e a)
    rw [shape,lift_row] at this
    exact this
  exact ⟨m,val,shape.trans (congrArg (lift e) form),positive⟩

/-- The paper's theorem. The set of the three names is read off the ballots.
Few bounds the ballots that place another name first or second. -/
theorem structure_theorem [Nonempty A] (s : Setting rank v h) (big : h ≤ loss rank v) (hg : Core.Sharp g) :
    ∃ e : Fin 3 ↪ A, (∀ x, x ∈ univ.map e ↔ 1/8 < topTwo rank v x) ∧ Few rank v g h (univ.map e) ∧
      mass (sub rank v e) ≠ 0 ∧ loss rank v = (sub rank v e).det / mass (sub rank v e) ∧
      (∀ a, 0 < formula (sub rank v e) a) ∧
      ∀ p, lottery p ∧ (∀ a, row (matrix rank v) a p ≤ loss rank v) ↔
        p = lift e (formula (sub rank v e)) := by
  obtain ⟨S,few⟩ := s.few hg big
  obtain ⟨e,rfl⟩ : ∃ e : Fin 3 ↪ A, univ.map e = S := by
    have eq := S.equivFinOfCardEq few.size
    refine ⟨eq.symm.toEmbedding.trans (Function.Embedding.subtype _),?_⟩
    ext x
    simp only [mem_map,mem_univ,true_and,Function.Embedding.trans_apply,Equiv.coe_toEmbedding,
      Function.Embedding.subtype_apply]
    exact ⟨fun ⟨a,h⟩ => h ▸ (eq.symm a).2,fun h => ⟨eq ⟨x,h⟩,by simp⟩⟩
  have d := s.decided hg big few
  have positive : 0 < loss rank v := by linarith [s.low]
  obtain ⟨p,_,hp,_,hr,_⟩ := saddle (matrix rank v)
  rw [← loss_value s.weights] at hr
  obtain ⟨m,val,form,pp⟩ := d.optimal positive hp hr
  have pp : ∀ a, 0 < formula (sub rank v e) a := fun a => by
    have := pp a
    rwa [form,lift_at] at this
  refine ⟨e,fun x => ⟨fun hx => ?_,fun hx => ?_⟩,few,m,val,pp,fun p' => ⟨fun h => ?_,?_⟩⟩
  · -- each of the three rows pays the loss, almost only through the first two places
    have tight : loss rank v ≤ row (matrix rank v) x p := by
      obtain ⟨a,_,rfl⟩ := mem_map.mp hx
      have hp' : lottery (formula (sub rank v e)) := by
        refine ⟨fun a => (pp a).le,?_⟩
        have := lift_sum e (formula (sub rank v e)) fun _ => 1
        rw [← form] at this
        simpa [hp.2] using this.symm
      rw [form,lift_row]
      refine ((d.rigid positive).equal hp' (fun a => ?_) a).ge
      have := hr (e a)
      rw [form,lift_row] at this
      exact this
    have bound := sum_le_sum fun i (_ : i ∈ univ) => mul_le_mul_of_nonneg_left
      (third_row (s.allowed i).late few.size hp (d.support hp hr) hx) (s.weights.1 i)
    rw [← row_average'] at bound
    simp only [mul_add,sum_add_distrib] at bound
    have := few.margin
    unfold earlyShare at this
    unfold topTwo
    linarith
  · by_contra n
    have := sum_le_sum fun i (_ : i ∈ univ) => mul_le_mul_of_nonneg_left
      (outside_early (s.allowed i).late few.size n) (s.weights.1 i)
    have r := few.rare
    unfold earlyShare at r
    unfold topTwo at hx
    linarith
  · exact (d.optimal positive h.1 h.2).2.2.1
  · rintro rfl
    rw [← form]; exact ⟨hp,hr⟩

#print axioms structure_theorem
end FourRanks.Solve
