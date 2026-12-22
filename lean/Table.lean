import SmallElectorates
import TableRows1
import TableRows2
import TableRows3
import TableRows4
import TableRows5
import TableRows6

/-! The table of worst losses for 3 to 100 voters. -/
namespace FourRanks.Table
open Core (orders)

def table : List Row := rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6

/-- There is a row for each number of voters from 3 to 100. -/
theorem table_complete : ∀ n ∈ List.range' 3 98, ∃ r ∈ table, r.voters = n := by decide +kernel

theorem good {r : Row} (hr : r ∈ table) : r.Good := by
  simp only [table,List.mem_append] at hr
  rcases hr with ((((h|h)|h)|h)|h)|h
  exacts [good1 r h,good2 r h,good3 r h,good4 r h,good5 r h,good6 r h]

/-- The listed counts add up to the number of voters. -/
theorem table_size {r : Row} (hr : r ∈ table) : voters3 r.counts = r.voters := (good hr).2.2.2.1.1

/-- Every row gives the exact worst loss for any three or more candidates, and
the listed election attains it. -/
theorem table_exact {r : Row} (hr : r ∈ table) :
    (∀ m, 3 ≤ m → worst (m := m) Function.Injective r.voters = (r.num : ℝ) / r.den) ∧
      loss orders (shares r.counts) = (r.num : ℝ) / r.den := by
  have h := good hr
  exact ⟨fun m hm => (any_field hm h.1).trans h.exact.1,h.exact.2⟩

#print axioms table_complete
#print axioms table_exact
end FourRanks.Table
