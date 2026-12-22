import TableRow

/-! Rows of the table of worst losses, written by checks/table_data.py. The
columns are the number of voters, the loss as a fraction, and the numbers of
ballots ABC, ACB, BAC, BCA, CAB and CBA. Lean's kernel checks each row. -/
namespace FourRanks.Table

def rows5 : List Row := [
  ⟨7,33,119,1,2,0,2,0,2⟩,
  ⟨13,1276,4589,0,5,1,4,1,2⟩,
  ⟨19,502,1805,0,8,1,6,0,4⟩,
  ⟨25,180,647,0,10,0,10,2,3⟩,
  ⟨31,17201,61814,0,13,0,12,1,5⟩,
  ⟨37,14672,52725,0,16,0,14,0,7⟩,
  ⟨43,7633,27434,0,18,0,17,2,6⟩,
  ⟨49,4881,17542,0,21,0,18,0,10⟩,
  ⟨55,8739,31405,0,23,0,21,2,9⟩,
  ⟨61,131393,472140,0,26,0,23,1,11⟩,
  ⟨67,34887,125357,0,29,0,25,0,13⟩,
  ⟨73,112362,403763,0,31,0,28,2,12⟩,
  ⟨79,142612,512473,0,34,0,30,1,14⟩,
  ⟨85,871,3130,0,36,0,32,2,15⟩,
  ⟨91,436645,1569022,0,39,0,34,1,17⟩,
  ⟨97,16548,59461,0,42,0,36,0,19⟩]

theorem good5 : ∀ r ∈ rows5, r.Good := by decide +kernel

#print axioms good5
end FourRanks.Table
