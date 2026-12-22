import TableRow

/-! Rows of the table of worst losses, written by checks/table_data.py. The
columns are the number of voters, the loss as a fraction, and the numbers of
ballots ABC, ACB, BAC, BCA, CAB and CBA. Lean's kernel checks each row. -/
namespace FourRanks.Table

def rows2 : List Row := [
  ⟨4,3,11,1,1,0,1,0,1⟩,
  ⟨10,32,115,0,4,0,4,1,1⟩,
  ⟨16,2373,8528,0,7,0,6,0,3⟩,
  ⟨22,153,550,0,9,0,9,2,2⟩,
  ⟨28,3180,11431,1,11,0,10,0,6⟩,
  ⟨34,1031,3706,0,14,0,13,2,5⟩,
  ⟨40,1543,5545,0,17,0,15,1,7⟩,
  ⟨46,7060,25369,0,20,0,17,0,9⟩,
  ⟨52,2536,9113,0,22,0,20,2,8⟩,
  ⟨58,18803,67570,0,25,0,22,1,10⟩,
  ⟨64,2373,8528,0,28,0,24,0,12⟩,
  ⟨70,711,2555,0,30,0,26,0,14⟩,
  ⟨76,36399,130796,0,33,0,28,0,15⟩,
  ⟨82,159614,573549,0,35,0,31,1,15⟩,
  ⟨88,32927,118316,0,38,0,33,0,17⟩,
  ⟨94,34399,123610,0,41,0,35,0,18⟩,
  ⟨100,1161,4172,0,43,0,37,0,20⟩]

theorem good2 : ∀ r ∈ rows2, r.Good := by decide +kernel

#print axioms good2
end FourRanks.Table
