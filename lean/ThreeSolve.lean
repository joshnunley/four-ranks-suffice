import ThreeActive
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! Solving the three-by-three matrix. Its optimal rival lotteries are all
positive, so the matrix is invertible and the optimal winner lottery has the
closed form of the paper. -/
open Finset Matrix
noncomputable section
namespace FourRanks.Solve
variable {B : Matrix (Fin 3) (Fin 3) ℝ} {L : ℝ} {q z : Fin 3 → ℝ}

/-- Sum of the entries of the adjugate. -/
def mass (B : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := ∑ a, (B.adjugate *ᵥ 1) a

/-- The paper's lottery adj(B) 1 divided by its total. -/
def formula (B : Matrix (Fin 3) (Fin 3) ℝ) (a : Fin 3) : ℝ := (B.adjugate *ᵥ 1) a / mass B

/-- Moving along a direction of total zero reaches a lottery with a zero. -/
theorem reach (hq : lottery q) (hz : ∑ a, z a = 0) (ne : z ≠ 0) :
    ∃ s : ℝ, 0 ≤ s ∧ lottery (fun a => q a + s * z a) ∧ ∃ a, q a + s * z a = 0 := by
  obtain ⟨b,hb⟩ : ∃ b, z b < 0 := by
    by_contra! n
    exact ne (funext fun a => (sum_eq_zero_iff_of_nonneg fun a _ => n a).mp hz a (mem_univ a))
  let N := univ.filter fun a => z a < 0
  obtain ⟨a,ha,least⟩ := exists_min_image N (fun a => q a / -z a) ⟨b,mem_filter.mpr ⟨mem_univ b,hb⟩⟩
  have za : 0 < -z a := neg_pos.mpr (mem_filter.mp ha).2
  have s0 : 0 ≤ q a / -z a := div_nonneg (hq.1 a) za.le
  refine ⟨q a / -z a,s0,⟨fun c => ?_,?_⟩,a,?_⟩
  · rcases le_or_gt 0 (z c) with h|h
    · exact add_nonneg (hq.1 c) (mul_nonneg s0 h)
    · have := least c (mem_filter.mpr ⟨mem_univ c,h⟩)
      rw [le_div_iff₀ (neg_pos.mpr h)] at this
      linarith
  · rw [sum_add_distrib,← mul_sum,hz,mul_zero,add_zero,hq.2]
  · have : q a / -z a * -z a = q a := div_mul_cancel₀ _ za.ne'
    linarith

/-- The facts about the matrix that the closed form needs. -/
structure Rigid (B : Matrix (Fin 3) (Fin 3) ℝ) (L : ℝ) : Prop where
  value : gameValue B = L
  pos : 0 < L
  positive : ∀ q, lottery q → (∀ b, L ≤ col B q b) → ∀ a, 0 < q a

theorem col_add (q z : Fin 3 → ℝ) (s : ℝ) (b : Fin 3) :
    col B (fun a => q a + s * z a) b = col B q b + s * col B z b := by
  simp only [col,add_mul,sum_add_distrib,mul_sum,mul_assoc]

/-- No direction of total zero improves every column. -/
theorem Rigid.stuck (h : Rigid B L) (hz : ∑ a, z a = 0) (ne : z ≠ 0) : ∃ b, col B z b < 0 := by
  by_contra! n
  obtain ⟨_,q,_,hq,_,hc⟩ := saddle B
  obtain ⟨s,hs,hl,a,ha⟩ := reach hq hz ne
  have := h.positive _ hl (fun b => by
    rw [col_add]
    linarith [h.value ▸ hc b,mul_nonneg hs (n b)]) a
  exact this.ne' ha

theorem Rigid.det_ne (h : Rigid B L) : B.det ≠ 0 := by
  intro d
  obtain ⟨z,hz,k⟩ := exists_vecMul_eq_zero_iff.mpr d
  have k (b) : col B z b = 0 := congrFun k b
  obtain ⟨_,q,_,hq,_,hc⟩ := saddle B
  rw [h.value] at hc
  by_cases s : ∑ a, z a = 0
  · obtain ⟨b,hb⟩ := h.stuck s hz
    rw [k b] at hb; exact lt_irrefl _ hb
  -- otherwise subtract a multiple of z from an optimal lottery
  have c (b) : col B (fun a => q a + -(∑ a, z a)⁻¹ * z a) b = col B q b := by
    rw [col_add,k b,mul_zero,add_zero]
  obtain ⟨b,hb⟩ := h.stuck (z := fun a => q a + -(∑ a, z a)⁻¹ * z a) (by
    rw [sum_add_distrib,← mul_sum,hq.2,neg_mul,inv_mul_cancel₀ s]; ring) fun e => by
      have := c 0
      rw [e] at this
      have zero : col B 0 0 = 0 := by simp [col]
      linarith [hc 0,h.pos,zero.symm.trans this]
  rw [c b] at hb
  linarith [hc b,h.pos]

/-- An optimal winner lottery makes all three rows equal. -/
theorem Rigid.equal (h : Rigid B L) {p : Fin 3 → ℝ} (hp : lottery p) (hr : ∀ a, row B a p ≤ L) :
    ∀ a, row B a p = L := by
  obtain ⟨_,q,_,hq,_,hc⟩ := saddle B
  rw [h.value] at hc
  have low : L ≤ form B q p := le_form hp hc
  have zero : ∑ a, q a * (L - row B a p) = 0 := by
    refine le_antisymm ?_ (sum_nonneg fun a _ => mul_nonneg (hq.1 a) (sub_nonneg.mpr (hr a)))
    simp only [mul_sub,sum_sub_distrib,← sum_mul,hq.2,one_mul]
    exact sub_nonpos.mpr (low.trans_eq (by_rows B q p))
  intro a
  have := (sum_eq_zero_iff_of_nonneg fun a _ => mul_nonneg (hq.1 a) (sub_nonneg.mpr (hr a))).mp
    zero a (mem_univ a)
  rcases mul_eq_zero.mp this with e|e
  · exact absurd e (h.positive q hq hc a).ne'
  · linarith

theorem Rigid.solution (h : Rigid B L) {p : Fin 3 → ℝ} (hp : lottery p) (hr : ∀ a, row B a p ≤ L) :
    mass B ≠ 0 ∧ L = B.det / mass B ∧ p = formula B ∧ ∀ a, 0 < p a := by
  have eq := h.equal hp hr
  have d := h.det_ne
  have mul : B *ᵥ p = fun _ => L := by
    funext a
    rw [← eq a]
    exact Finset.sum_congr (s₁ := univ) rfl fun b _ => mul_comm (B a b) (p b)
  -- multiply by the adjugate
  have adj : B.det • p = L • (B.adjugate *ᵥ 1) := by
    have := congrArg (B.adjugate *ᵥ ·) mul
    simp only [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec] at this
    rw [this,show (fun _ : Fin 3 => L) = L • (1 : Fin 3 → ℝ) by funext; simp,mulVec_smul]
  have adj (a) : B.det * p a = L * (B.adjugate *ᵥ 1) a := by simpa using congrFun adj a
  have total : B.det = L * mass B := by
    rw [mass,mul_sum,← sum_congr rfl fun a _ => adj a,← mul_sum,hp.2,mul_one]
  have m : mass B ≠ 0 := fun e => d (by rw [total,e,mul_zero])
  have val : L = B.det / mass B := by rw [total]; field_simp
  have form (a) : p a = formula B a := by
    have := adj a
    rw [total] at this
    rw [formula,eq_div_iff m]
    exact mul_left_cancel₀ h.pos.ne' (by linarith)
  refine ⟨m,val,funext form,fun a => (hp.1 a).lt_of_ne' fun zero => ?_⟩
  -- a zero probability would leave a direction that improves one column
  let z : Fin 3 → ℝ := B⁻¹ a
  have u : IsUnit B.det := isUnit_iff_ne_zero.mpr d
  have cz (b) : col B z b = (1 : Matrix (Fin 3) (Fin 3) ℝ) a b := by
    rw [← nonsing_inv_mul B u]; rfl
  have sz : ∑ b, z b = 0 := by
    have : L * ∑ b, z b = p a := by
      have e : (B⁻¹ * B) *ᵥ p = B⁻¹ *ᵥ fun _ => L := by rw [← mul,mulVec_mulVec]
      rw [nonsing_inv_mul B u,one_mulVec] at e
      rw [e,mul_sum]
      exact sum_congr rfl fun b _ => mul_comm _ _
    rw [zero] at this
    exact (mul_eq_zero.mp this).resolve_left h.pos.ne'
  have nz : z ≠ 0 := fun e => by
    have := cz a
    rw [e] at this
    simp [col] at this
  obtain ⟨b,hb⟩ := h.stuck sz nz
  rw [cz b,one_apply] at hb
  split at hb <;> linarith

#print axioms Rigid.solution
end FourRanks.Solve
