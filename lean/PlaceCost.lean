import Sorted

/-! The integer statement checked for ballots that report three places.

Names are natural numbers. The names 0, ..., n-1 are retained and can win.
On a ballot the symbol n is a name that is not retained and has the largest
allowed rival weight, and the symbol n+1 is one with rival weight zero. -/
open Finset
namespace FourRanks.Three

section Cost
variable {R : Type*} [CommSemiring R]

/-- Winner weight on the retained names outside S. -/
def left (n : ℕ) (w : ℕ → R) (S : Finset ℕ) : R := ∑ v ∈ range n \ S, w v

/-- Twelve times the payoff of rival weights y against winner weights w on a
ballot that reports a, b, c in this order. Places one, two and three pay 1,
1/2 and 1/3 for the winners placed later. An unreported name may be fourth
and pays 1/4 for the other unreported winners. -/
def cost (n : ℕ) (y w : ℕ → R) (a b c : ℕ) : R :=
  12 * (y a * left n w {a}) + 6 * (y b * left n w {a,b}) + 4 * (y c * left n w {a,b,c}) +
    3 * ∑ u ∈ range n \ {a,b,c}, y u * left n w {a,b,c,u}

/-- Total rival weight, including the reported names that are not retained. -/
def mass (n : ℕ) (y : ℕ → R) (a b c : ℕ) : R :=
  ∑ u ∈ range n, y u + ((if a = n then y n else 0) + (if b = n then y n else 0) +
    (if c = n then y n else 0))

end Cost

/-- A retained name is reported at most once. -/
def Word (n a b c : ℕ) : Prop :=
  (a < n + 2 ∧ b < n + 2 ∧ c < n + 2) ∧ (a < n → a ≠ b ∧ a ≠ c) ∧ (b < n → b ≠ c)

/-- Rival weights at the vertices of a polytope, and winner weights for every
pair of vertices. A vertex lists the weights of the retained names and then the
largest weight of any other name. The row j of weight holds the winner weights
of the pairs (j,j), (j,j+1), (j,j+2), ... -/
structure Hull where
  names : ℕ
  vertex : List (List ℕ)
  weight : List (List (List ℕ))

namespace Hull
variable (H : Hull)

def size : ℕ := H.vertex.length

/-- Rival weight of name u at vertex i. -/
def rival (i u : ℕ) : ℕ := (H.vertex.getD i []).getD u 0

/-- Winner weight of name u for the unordered pair of vertices j and k. -/
def win (j k u : ℕ) : ℕ := ((H.weight.getD (min j k) []).getD (max j k - min j k) []).getD u 0

end Hull

/-- One unless i is the first vertex of a polytope that contains the extremal
rival weights. -/
def off (extremal : Bool) (i : ℕ) : ℕ := if extremal = true ∧ i = 0 then 0 else 1

/-- The finite certificate. In each test 7 times the loss in twelfths is
compared with 24 times the mass, so the loss per unit mass is at most 2/7.
The bonus asks for one spare unit when two of the vertices are not extremal. -/
structure Certified (H : Hull) (extremal : Bool) : Prop where
  rival_pos : ∀ i < H.size, 0 < ∑ u ∈ range H.names, H.rival i u
  win_pos : ∀ i < H.size, 0 < ∑ u ∈ range H.names, H.win i i u
  blank : ∀ i, H.rival i (H.names + 1) = 0
  inside : ∀ j k u, H.names ≤ u → H.win j k u = 0
  tests : ∀ a b c, Word H.names a b c → ∀ i j k, i ≤ j → j ≤ k → k < H.size →
    let L := fun x y z => cost H.names (H.rival x) (H.win y z) a b c
    let M := fun x y z => mass H.names (H.rival x) a b c * ∑ u ∈ range H.names, H.win y z u
    7 * (L i j k + L j i k + L k i j) + bonus (off extremal) i j k ≤
      24 * (M i j k + M j i k + M k i j)

section Linear
variable {R : Type*} [CommSemiring R] {ι : Type*} (s : Finset ι) (c : ι → R)
  (n : ℕ) (x : ι → ℕ → R) (y : ℕ → R) (a b d : ℕ)

theorem left_sum (S : Finset ℕ) :
    left n (fun u => ∑ i ∈ s, c i * x i u) S = ∑ i ∈ s, c i * left n (x i) S := by
  simp only [left,mul_sum]
  exact sum_comm

theorem cost_rival : cost n (fun u => ∑ i ∈ s, c i * x i u) y a b d =
    ∑ i ∈ s, c i * cost n (x i) y a b d := by
  have h : ∑ u ∈ range n \ {a,b,d}, (∑ i ∈ s, c i * x i u) * left n y {a,b,d,u} =
      ∑ i ∈ s, c i * ∑ u ∈ range n \ {a,b,d}, x i u * left n y {a,b,d,u} := by
    simp only [sum_mul,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp only [cost,h]
  simp only [sum_mul,mul_sum (s := s),← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem cost_win : cost n y (fun u => ∑ i ∈ s, c i * x i u) a b d =
    ∑ i ∈ s, c i * cost n y (x i) a b d := by
  have h : ∑ u ∈ range n \ {a,b,d}, y u * ∑ i ∈ s, c i * left n (x i) {a,b,d,u} =
      ∑ i ∈ s, c i * ∑ u ∈ range n \ {a,b,d}, y u * left n (x i) {a,b,d,u} := by
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp only [cost,left_sum,h]
  simp only [mul_sum (s := s),← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem mass_sum : mass n (fun u => ∑ i ∈ s, c i * x i u) a b d =
    ∑ i ∈ s, c i * mass n (x i) a b d := by
  have h (p : Prop) [Decidable p] : (if p then ∑ i ∈ s, c i * x i n else 0) =
      ∑ i ∈ s, c i * if p then x i n else 0 := by split <;> simp
  simp only [mass,h,← sum_add_distrib,mul_add]
  rw [sum_comm]
  simp only [sum_add_distrib,mul_sum]

end Linear

/-- Reporting one more name removes its weight from the later winners. -/
theorem left_insert {R : Type*} [CommSemiring R] {n : ℕ} {w : ℕ → R} (hw : ∀ u, n ≤ u → w u = 0)
    {S : Finset ℕ} {a : ℕ} (ha : a < n → a ∉ S) : w a + left n w (insert a S) = left n w S := by
  unfold left
  by_cases h : a < n
  · rw [sdiff_insert,add_sum_erase _ _ (mem_sdiff.mpr ⟨mem_range.mpr h,ha h⟩)]
  · rw [hw a (not_lt.mp h),zero_add,sdiff_insert,
      erase_eq_of_notMem fun hm => h (mem_range.mp (mem_sdiff.mp hm).1)]

theorem Hull.win_comm (H : Hull) (j k : ℕ) : H.win j k = H.win k j := by
  funext u; simp only [win,min_comm,max_comm]

theorem cost_cast {R : Type*} [CommSemiring R] (n : ℕ) (y w : ℕ → ℕ) (a b c : ℕ) :
    ((cost n y w a b c : ℕ) : R) = cost n (fun u => (y u : R)) (fun u => (w u : R)) a b c := by
  simp only [cost,left]
  push_cast
  rfl

theorem mass_cast {R : Type*} [CommSemiring R] (n : ℕ) (y : ℕ → ℕ) (a b c : ℕ) :
    ((mass n y a b c : ℕ) : R) = mass n (fun u => (y u : R)) a b c := by
  simp only [mass]
  push_cast
  rfl

/-- Rough bound that keeps the packed evaluation free of carries. -/
theorem cost_le {n : ℕ} {y w : ℕ → ℕ} {Y : ℕ} (hy : ∑ u ∈ range (n+1), y u ≤ Y) (blank : y (n+1) = 0)
    {a b c : ℕ} (h : a < n + 2 ∧ b < n + 2 ∧ c < n + 2) :
    cost n y w a b c ≤ 25 * (Y * ∑ u ∈ range n, w u) := by
  have hw (S : Finset ℕ) : left n w S ≤ ∑ u ∈ range n, w u := sum_le_sum_of_subset sdiff_subset
  have one {u : ℕ} (hu : u < n + 2) : y u ≤ Y := by
    rcases (by omega : u < n + 1 ∨ u = n + 1) with h|rfl
    · exact (single_le_sum (f := y) (fun _ _ => Nat.zero_le _) (mem_range.mpr h)).trans hy
    · omega
  have rest : ∑ u ∈ range n \ {a,b,c}, y u * left n w {a,b,c,u} ≤ Y * ∑ u ∈ range n, w u := by
    calc
      _ ≤ ∑ u ∈ range n \ {a,b,c}, y u * ∑ v ∈ range n, w v :=
        sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (hw _)
      _ ≤ _ := by
        rw [← sum_mul]
        refine Nat.mul_le_mul_right _ ((sum_le_sum_of_subset ?_).trans hy)
        exact sdiff_subset.trans (range_mono (Nat.le_succ n))
  have ha := Nat.mul_le_mul (one h.1) (hw {a})
  have hb := Nat.mul_le_mul (one h.2.1) (hw {a,b})
  have hc := Nat.mul_le_mul (one h.2.2) (hw {a,b,c})
  unfold cost
  omega

#print axioms cost_rival
#print axioms cost_win
#print axioms mass_sum
#print axioms cost_le
end FourRanks.Three
