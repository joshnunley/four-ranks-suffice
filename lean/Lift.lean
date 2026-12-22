import Loss

/-! Lotteries on a few names as lotteries on the whole field. -/
open Finset
noncomputable section
namespace FourRanks.Solve
variable {A : Type} [Fintype A] [DecidableEq A] {k : ℕ} {e : Fin k ↪ A} {p q : Fin k → ℝ}
  {K : A → A → ℝ}

/-- The regret matrix restricted to k names. -/
def core (K : A → A → ℝ) (e : Fin k ↪ A) (a b : Fin k) : ℝ := K (e a) (e b)

/-- A lottery on k names as a lottery on all names. -/
def lift (e : Fin k ↪ A) (p : Fin k → ℝ) (x : A) : ℝ := ∑ a, if e a = x then p a else 0

omit [Fintype A] in
theorem lift_at (e : Fin k ↪ A) (p : Fin k → ℝ) (a : Fin k) : lift e p (e a) = p a := by
  simp [lift,e.injective.eq_iff]

omit [Fintype A] in
theorem lift_out {x : A} (hx : x ∉ univ.map e) : lift e p x = 0 :=
  sum_eq_zero fun a _ => if_neg fun h : e a = x => hx (h ▸ mem_map_of_mem e (mem_univ a))

theorem lift_sum (e : Fin k ↪ A) (p : Fin k → ℝ) (f : A → ℝ) : ∑ x, lift e p x * f x = ∑ a, p a * f (e a) := by
  simp only [lift,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

theorem lift_lottery (hp : lottery p) : lottery (lift e p) :=
  ⟨fun x => sum_nonneg fun a _ => by split; exacts [hp.1 a,le_rfl],by
    have := lift_sum e p fun _ => 1
    simpa [hp.2] using this⟩

theorem lift_row (x : A) : row K x (lift e p) = ∑ a, p a * K x (e a) := lift_sum e p _
theorem lift_col (x : A) : col K (lift e q) x = ∑ a, q a * K (e a) x := lift_sum e q fun a => K a x

theorem lift_form : form K (lift e q) (lift e p) = form (core K e) q p := by
  rw [by_rows,by_rows,lift_sum]
  exact sum_congr rfl fun a _ => congrArg (q a * ·) (lift_row _)

#print axioms lift_form
end FourRanks.Solve
