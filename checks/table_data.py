"""Write lean/TableRows1.lean to TableRows6.lean from results/additive.csv.

Each file lists some rows of the table and asks Lean's kernel to check them.
The rows are spread so that the six files take about the same time. Nothing
here is trusted: Lean checks every number it reads.
"""
import csv
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
FILES = 6

HEAD = """import TableRow

/-! Rows of the table of worst losses, written by checks/table_data.py. The
columns are the number of voters, the loss as a fraction, and the numbers of
ballots ABC, ACB, BAC, BCA, CAB and CBA. Lean's kernel checks each row. -/
namespace FourRanks.Table

def rows{k} : List Row := [
{rows}]

theorem good{k} : ∀ r ∈ rows{k}, r.Good := by decide +kernel

#print axioms good{k}
end FourRanks.Table
"""


def files():
    """Path and text of each Lean file."""
    with open(ROOT / "results" / "additive.csv") as f:
        rows = [[int(x) for x in row] for row in list(csv.reader(f))[1:]]
    for k in range(FILES):
        lines = ",\n".join("  ⟨" + ",".join(map(str, row)) + "⟩" for row in rows[k::FILES])
        yield ROOT / "lean" / f"TableRows{k + 1}.lean", HEAD.format(k=k + 1, rows=lines)


if __name__ == "__main__":
    for path, text in files():
        path.write_text(text)
