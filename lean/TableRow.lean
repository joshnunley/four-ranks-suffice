import TableSearch
import SmallCheck

/-! What Lean checks for one row of the table of worst losses. -/
namespace FourRanks.Table
open Core (orders)

/-- Number of voters, loss num/den, and the numbers of ballots of each order. -/
structure Row where
  (voters num den abc acb bac bca cab cba : ℕ)

/-- The counts in the numbering of `orders`. -/
def Row.counts (r : Row) : Fin 6 → ℕ := Core.vec6 r.acb r.bca r.cba r.abc r.bac r.cab

/-- The listed election has the listed loss, and the search finds nothing worse. -/
def Row.Good (r : Row) : Prop :=
  0 < r.voters ∧ 0 < r.den ∧ r.den ≤ 4 * r.num ∧ Usable r.voters r.counts ∧
    r.den * cost3 r.counts = r.num * scale3 r.counts ∧ covers r.voters r.num r.den = true

instance (r : Row) : Decidable r.Good := by unfold Row.Good; infer_instance

theorem Row.Good.exact {r : Row} (h : r.Good) :
    worst (m := 3) Function.Injective r.voters = (r.num : ℝ) / r.den ∧
      loss orders (shares r.counts) = (r.num : ℝ) / r.den := by
  obtain ⟨hn,hD,quarter,⟨size,nonneg,pos⟩,value,search⟩ := h
  have up := worst_upper hn hD quarter search
  have low := formula_le nonneg pos
  have attained := (worst_counts hn).2 ⟨r.counts,size,rfl⟩
  have e : (cost3 r.counts : ℝ) / scale3 r.counts = r.num / r.den := by
    have D0 : (r.den : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
    have s0 : (scale3 r.counts : ℝ) ≠ 0 := by exact_mod_cast pos.ne'
    rw [div_eq_div_iff s0 D0,mul_comm]
    exact_mod_cast value
  rw [e] at low
  exact ⟨le_antisymm up (low.trans attained),le_antisymm (attained.trans up) low⟩

#print axioms Row.Good.exact
end FourRanks.Table
