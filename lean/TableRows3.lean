import TableRow

/-! Rows of the table of worst losses, written by checks/table_data.py. The
columns are the number of voters, the loss as a fraction, and the numbers of
ballots ABC, ACB, BAC, BCA, CAB and CBA. Lean's kernel checks each row. -/
namespace FourRanks.Table

def rows3 : List Row := [
  ⟨5,18,65,0,2,0,2,0,1⟩,
  ⟨11,5,18,0,5,0,4,0,2⟩,
  ⟨17,241,867,0,7,1,5,0,4⟩,
  ⟨23,3525,12673,1,9,0,8,0,5⟩,
  ⟨29,7075,25433,0,12,1,10,1,5⟩,
  ⟨35,711,2555,0,15,0,13,0,7⟩,
  ⟨41,19875,71422,0,17,0,16,2,6⟩,
  ⟨47,15002,53909,0,20,0,18,1,8⟩,
  ⟨53,43125,154972,0,23,0,20,0,10⟩,
  ⟨59,118987,427632,0,25,0,22,1,11⟩,
  ⟨65,2044,7345,0,28,0,24,0,13⟩,
  ⟨71,9405,33796,0,30,0,27,2,12⟩,
  ⟨77,52865,189959,0,33,0,29,1,14⟩,
  ⟨83,165780,595691,0,36,0,31,0,16⟩,
  ⟨89,203712,732025,0,38,0,34,2,15⟩,
  ⟨95,26199,94145,0,41,0,35,0,19⟩]

theorem good3 : ∀ r ∈ rows3, r.Good := by decide +kernel

#print axioms good3
end FourRanks.Table
