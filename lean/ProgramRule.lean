import SparseRows

/-! The sparse program has a minimizer. Its optimum is the exact worst
loss, and every minimizer has the universal guarantee. -/
noncomputable section
namespace FourRanks.Core.Insert.Program
open Finset
variable {A V : Type} [Fintype A] [DecidableEq A] [Fintype V]
  (rank : V → A → ℕ) (display : V → Finset A) (v : V → ℝ)

def Feasible (p : A → ℝ) (z : ℝ) : Prop :=
  lottery p ∧ ∀ a, constraint rank display v p a ≤ z

def Optimal (p : A → ℝ) (z : ℝ) : Prop :=
  Feasible rank display v p z ∧ ∀ p' z', Feasible rank display v p' z' →
    objective display v p z ≤ objective display v p' z'

theorem feasible_iff (d : ∀ i, Listed (rank i) (display i)) (hv : lottery v)
    (p : A → ℝ) (z : ℝ) :
    Feasible rank display v p z ↔
      lottery p ∧ ∀ a, row (matrix rank v) a p ≤ objective display v p z := by
  apply and_congr_right
  intro hp
  apply forall_congr'
  intro a
  rw [← identity rank display v d hv hp,objective,add_le_add_iff_right]

theorem optimum [Nonempty A] (d : ∀ i, Listed (rank i) (display i)) (hv : lottery v) :
    ∃ p z, Optimal rank display v p z := by
  obtain ⟨p,q,hp,_,_,_,hu,hl⟩ := profile_program rank v hv
  let t := form (matrix rank v) q p
  let z := t - ∑ i, v i * base (display i) p
  have eq : objective display v p z = t := sub_add_cancel _ _
  refine ⟨p,z,(feasible_iff rank display v d hv p z).mpr ⟨hp,fun a => ?_⟩,?_⟩
  · rw [eq,← regret_eq rank v hp]
    exact hu a _ (fun i => level_ok (rank i) _)
  · intro p' z' hf
    obtain ⟨hp',r⟩ := (feasible_iff rank display v d hv p' z').mp hf
    obtain ⟨a,u,h,hh⟩ := hl p' hp'
    exact eq.le.trans (hh.trans ((regret_le rank v hp' hv u h a).trans (r a)))

theorem rule [Nonempty A] {w : ℝ} (hw : Sharp w)
    (d : ∀ i, Listed (rank i) (display i)) (hv : lottery v)
    {p : A → ℝ} {z : ℝ} (h : Optimal rank display v p z) :
    lottery p ∧ objective display v p z ≤ w ∧
      (∀ exactSum, Bounds rank v p (objective display v p z) exactSum) ∧
      ∃ a u, (∀ i, admissible (rank i) (u i) ∧ ∑ x, u i x = 1) ∧
        regret v p u a = objective display v p z := by
  obtain ⟨hp,r⟩ := (feasible_iff rank display v d hv p z).mp h.1
  have comp (p' : A → ℝ) (hp' : lottery p') (b : ℝ) (hh : ∀ a, row (matrix rank v) a p' ≤ b) :
      objective display v p z ≤ b := by
    let z' := b - ∑ i, v i * base (display i) p'
    have eq : objective display v p' z' = b := sub_add_cancel _ _
    exact (h.2 p' z' ((feasible_iff _ _ _ d hv _ _).mpr
      ⟨hp',fun a => (hh a).trans eq.symm.le⟩)).trans eq.le
  refine ⟨hp,?_,fun exactSum => (bounds_iff _ _ _ _ exactSum hv hp).mpr r,?_⟩
  · have pref (i) : Prefix 4 (rank i) :=
      ⟨display i,(d i).size,(d i).unique,(d i).first,(d i).tied⟩
    obtain ⟨p',hp',hh⟩ := (longer rank hw le_rfl pref).1 v hv
    apply comp p' hp'
    intro a
    rw [← regret_eq rank v hp']
    exact hh a _ (fun i => level_ok (rank i) a)
  · obtain ⟨a,_,ha⟩ := exists_max_image univ (fun a => row (matrix rank v) a p) univ_nonempty
    refine ⟨a,fun i => level (rank i) a,fun i => ⟨level_ok _ _,level_unit _ _⟩,?_⟩
    rw [regret_eq rank v hp]
    exact le_antisymm (r a) (comp p hp _ fun j => ha j (mem_univ j))

#print axioms feasible_iff
#print axioms optimum
#print axioms rule
end FourRanks.Core.Insert.Program
