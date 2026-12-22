import Payoff
/-! External replay of the very same Boolean in Cells.payoff.
The file supplied by export_hulls.py contains no prefix, score or verdict. -/
open FourRanks

namespace Audit
abbrev VectorN := Array Nat

/-- A word lists retained names 0..n-1, plus one fresh outsider n+i at
slot i. It stops at a length in 0..3. Missing slots have zero mass. -/
def words (n : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | k + 1 => (words n k).flatMap fun w =>
      ((List.range n).filter (fun i => !w.contains i) ++ [n+k]).map (fun x => w ++ [x])

/-- Fill unused positions with distinct zero-mass names. This keeps
the denominator for an unreported rival equal to four. -/
def complete (n : Nat) (word : List Nat) := word ++ List.range' (n + word.length) (3 - word.length)

def position (word : List Nat) (i : Nat) : Nat :=
  if word.contains i then word.idxOf i + 1 else 4

/-- First three ranks contribute 12, 6, 4 in twelfths. A distinct pair
of omitted names contributes 3. The diagonal always contributes zero. -/
def rate (word : List Nat) (i j : Nat) : Nat :=
  let s := position word i
  let t := position word j
  if i == j then 0 else if s < t then 12 / s else if s == 4 && t == 4 then 3 else 0

def build (a n : Nat) (q w : Array VectorN) (word : List Nat) :
    Cells (Fin a) (Fin (n + 3)) (Fin n) :=
  let v := Array.ofFn fun i : Fin (n+3) =>
    Array.ofFn fun j : Fin n => rate (complete n word) i.val j.val
  { Q := fun i u =>
      if u.val < n then q[i.val]![u.val]!
      else if word.contains u.val then q[i.val]![n]! else 0
    w := fun i j k => w[i.val * a + j.val]![k.val]!
    price := fun i j => v[i.val]![j.val]! }

def readRow (s : String) : IO VectorN := do
  let mut row := #[]
  for x in s.splitOn " " do
    let some v := x.toNat? | throw (IO.userError "invalid natural number")
    row := row.push v
  return row

def replay (path : String) : IO Unit := do
  let lines := ((← IO.FS.readFile path).trimAscii.toString.splitOn "\n").toArray
  let mut offset := 0
  let mut total := 0
  for h in [:9] do
    let header ← readRow lines[offset]!
    unless header.size == 3 do throw (IO.userError "invalid header")
    let a := header[0]!
    let n := header[1]!
    let den := header[2]!
    let shape := #[(8,5,174),(8,5,174),(8,5,174),(8,5,174),(10,6,280),(10,6,280),
                   (6,6,280),(7,7,424),(8,8,612)]
    let (a',n',expectedWords) := shape[h]!
    unless a == a' && n == n' && den > 0 do throw (IO.userError "wrong shape")
    offset := offset + 1
    let mut q := #[]
    for _ in [:a] do
      let v ← readRow lines[offset]!
      unless v.size == n+1 && (v.extract 0 n).toList.sum == den do
        throw (IO.userError "wrong vertex length or mass")
      q := q.push v
      offset := offset + 1
    let mut w := #[]
    for _ in [:a*a] do
      let v ← readRow lines[offset]!
      unless v.size == n do throw (IO.userError "wrong response length")
      w := w.push v
      offset := offset + 1
    let r := fun i : Fin a => if h < 4 && i.val == 0 then 0 else 1
    let mut num := 0
    for len in [:4] do
      for word in words n len do
        let d := build a n q w word
        let rank := fun i : Fin (n+3) => position (complete n word) i.val
        let embed := fun j : Fin n => (⟨j.val, by omega⟩ : Fin (n+3))
        unless d.verify r rank embed do
          throw (IO.userError s!"rejected hull {h+1}, prefix {word}")
        num := num + 1
    let cnt := num * (a*(a+1)*(a+2)/6)
    let expected := #[20880,20880,20880,20880,61600,61600,15680,35616,73440]
    unless num == expectedWords && cnt == expected[h]! do throw (IO.userError "prefix count mismatch")
    IO.println s!"hull {h+1}: {num} prefixes, {cnt} triple tests"
    total := total + cnt
  unless offset == lines.size && total == 331456 do throw (IO.userError "bad total or trailing data")
  IO.println s!"Cells.verify passed for {total} tests."

end Audit

def main (args : List String) : IO Unit := do
  match args with
  | [path] => Audit.replay path
  | _ => throw (IO.userError "expected one path from export_hulls.py")
