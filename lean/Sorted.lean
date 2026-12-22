import Hull

/-! A checker need visit only nondecreasing triples, with repetitions. -/
open Finset
noncomputable section
namespace FourRanks
variable {A : Type} [LinearOrder A]

/-- An integer slack of one is required if at least two vertices
are different from Q. Here r is the indicator of that event per vertex. -/
def bonus (r : A → ℕ) (a b c : A) : ℕ :=
  max (r a * r b) (max (r a * r c) (r b * r c))

def triple (g : A → A → A → ℕ) (a b c : A) : ℕ :=
  g a b c + g b a c + g c a b

def Pass (M L : A → A → A → ℕ) (r : A → ℕ) (a b c : A) : Prop :=
  7 * triple L a b c + bonus r a b c ≤ 24 * triple M a b c

def SymPair (g : A → A → A → ℕ) : Prop :=
  ∀ a b c, g a b c = g a c b

def SortedTests (M L : A → A → A → ℕ) (r : A → ℕ) : Prop :=
  ∀ a b c, a ≤ b → b ≤ c → Pass M L r a b c

theorem all_tests {M L : A → A → A → ℕ} {r : A → ℕ}
    (hM : SymPair M) (hL : SymPair L) (h : SortedTests M L r) (a b c : A) :
    Pass M L r a b c := by
  have ab (i j k : A) : Pass M L r i j k → Pass M L r j i k := by
    have hb : bonus r i j k = bonus r j i k := by
      simp only [bonus, mul_comm, max_comm]
    unfold Pass triple
    rw [← hb, hM k j i, hL k j i, add_comm (L j i k), add_comm (M j i k)]
    exact id
  have bc (i j k : A) : Pass M L r i j k → Pass M L r i k j := by
    have hb : bonus r i j k = bonus r i k j := by
      simp only [bonus, mul_comm, max_left_comm]
    unfold Pass triple
    rw [← hb, hM i k j, hL i k j, add_assoc, add_assoc (M i j k),
      add_assoc (L i j k), add_assoc (M i j k), add_comm (L k i j), add_comm (M k i j)]
    exact id
  have sort (i j k : A) (hij : i ≤ j) : Pass M L r i j k := by
    rcases le_total j k with hjk | hkj
    · exact h i j k hij hjk
    apply bc
    rcases le_total i k with hik | hki
    · exact h i k j hik hkj
    exact ab _ _ _ (h k i j hki hij)
  rcases le_total a b with hab | hba
  · exact sort a b c hab
  · exact ab _ _ _ (sort b a c hba)

def realTerm (g : A → A → A → ℕ) (a b c : A) : ℝ := g a b c

theorem coefficient {M L : A → A → A → ℕ} {r : A → ℕ}
    (hM : SymPair M) (hL : SymPair L) (h : SortedTests M L r) (a b c : A) :
    7 * three (realTerm L) a b c + (r a : ℝ) * (r b : ℝ) ≤
      24 * three (realTerm M) a b c := by
  have h' : 7 * triple L a b c + r a * r b ≤ 24 * triple M a b c :=
    le_trans (Nat.add_le_add_left (le_max_left _ _) _) (all_tests hM hL h a b c)
  unfold triple at h'
  unfold three realTerm
  exact_mod_cast h'

#print axioms all_tests
#print axioms coefficient
end FourRanks
