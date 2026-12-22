import TableRow

/-! Rows of the table of worst losses, written by checks/table_data.py. The
columns are the number of voters, the loss as a fraction, and the numbers of
ballots ABC, ACB, BAC, BCA, CAB and CBA. Lean's kernel checks each row. -/
namespace FourRanks.Table

def rows1 : List Row := [
  ⟨3,5,18,0,1,1,0,0,1⟩,
  ⟨9,5,18,0,3,3,0,0,3⟩,
  ⟨15,324,1165,0,6,0,6,1,2⟩,
  ⟨21,298,1071,0,9,0,8,0,4⟩,
  ⟨27,343,1233,0,11,0,11,2,3⟩,
  ⟨33,10493,37719,0,14,1,11,0,7⟩,
  ⟨39,5729,20592,1,16,0,14,0,8⟩,
  ⟨45,5859,21055,0,19,0,17,1,8⟩,
  ⟨51,12826,46087,0,22,0,19,0,10⟩,
  ⟨57,26728,96045,0,24,0,22,2,9⟩,
  ⟨63,16067,57736,0,27,0,24,1,11⟩,
  ⟨69,7930,28497,0,30,0,26,0,13⟩,
  ⟨75,679,2440,0,32,0,28,1,14⟩,
  ⟨81,154210,554121,0,35,0,30,0,16⟩,
  ⟨87,126941,456141,0,37,0,33,2,15⟩,
  ⟨93,155255,557876,0,40,0,35,1,17⟩,
  ⟨99,26789,96261,0,43,0,37,0,19⟩]

theorem good1 : ∀ r ∈ rows1, r.Good := by decide +kernel

#print axioms good1
end FourRanks.Table
