import TableRow

/-! Rows of the table of worst losses, written by checks/table_data.py. The
columns are the number of voters, the loss as a fraction, and the numbers of
ballots ABC, ACB, BAC, BCA, CAB and CBA. Lean's kernel checks each row. -/
namespace FourRanks.Table

def rows4 : List Row := [
  ⟨6,5,18,0,2,2,0,0,2⟩,
  ⟨12,5,18,0,4,4,0,0,4⟩,
  ⟨18,1684,6057,0,7,1,6,2,2⟩,
  ⟨24,7991,28728,0,10,0,9,1,4⟩,
  ⟨30,871,3130,0,13,0,11,0,6⟩,
  ⟨36,26899,96660,0,15,0,14,2,5⟩,
  ⟨42,278,999,0,18,0,16,1,7⟩,
  ⟨48,2373,8528,0,21,0,18,0,9⟩,
  ⟨54,4793,17226,1,22,0,20,1,10⟩,
  ⟨60,871,3130,0,26,0,22,0,12⟩,
  ⟨66,27697,99528,0,28,0,25,2,11⟩,
  ⟨72,108221,388872,0,31,0,27,0,14⟩,
  ⟨78,22933,82407,0,34,0,29,0,15⟩,
  ⟨84,85724,308049,0,36,0,32,1,15⟩,
  ⟨90,20111,72270,0,39,0,34,0,17⟩,
  ⟨96,9493,34112,0,41,0,36,1,18⟩]

theorem good4 : ∀ r ∈ rows4, r.Good := by decide +kernel

#print axioms good4
end FourRanks.Table
