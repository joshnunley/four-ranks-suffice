import TableRow

/-! Rows of the table of worst losses, written by checks/table_data.py. The
columns are the number of voters, the loss as a fraction, and the numbers of
ballots ABC, ACB, BAC, BCA, CAB and CBA. Lean's kernel checks each row. -/
namespace FourRanks.Table

def rows6 : List Row := [
  ⟨8,595,2144,0,3,1,2,1,1⟩,
  ⟨14,57,205,0,6,0,5,0,3⟩,
  ⟨20,32,115,0,8,0,8,2,2⟩,
  ⟨26,2536,9113,0,11,0,10,1,4⟩,
  ⟨32,2373,8528,0,14,0,12,0,6⟩,
  ⟨38,1755,6308,0,16,0,15,2,5⟩,
  ⟨44,8227,29568,1,18,0,16,0,9⟩,
  ⟨50,2407,8650,0,21,0,19,2,8⟩,
  ⟨56,101655,365288,0,24,0,21,1,10⟩,
  ⟨62,17280,62093,0,27,0,23,0,12⟩,
  ⟨68,60535,217532,0,29,0,26,2,11⟩,
  ⟨74,14672,52725,0,32,0,28,0,14⟩,
  ⟨80,3708,13325,0,34,0,30,1,15⟩,
  ⟨86,52725,189458,0,37,0,32,0,17⟩,
  ⟨92,7060,25369,0,40,0,34,0,18⟩,
  ⟨98,181665,652778,0,42,0,37,1,18⟩]

theorem good6 : ∀ r ∈ rows6, r.Good := by decide +kernel

#print axioms good6
end FourRanks.Table
