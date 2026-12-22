import InsertRanks

/-! Charge the excess of each of the first four positions at most once.
All later rows are controlled at their original rank, even on ties. -/
noncomputable section
namespace FourRanks.Core.Insert
open Finset
variable {A : Type} [Fintype A] [DecidableEq A] {S : Finset A}
  {i j k x : A} {r : A → ℕ} {q p : A → ℝ} {g h : ℝ}

def out (S : Finset A) (r : A → ℕ) (q p : A → ℝ) (h : ℝ) :=
  ∑ x ∈ Sᶜ, q x * (rowMean (entry r) p x - h)

theorem Late.apart (hr : Late r) (l : List3 S i j k) (hx : x ∉ S)
    (hi : pos r i ≤ 4) : pos r x ≠ pos r i := by
  intro e
  have ne : i ≠ x := fun z => hx (z ▸ l.mem.1)
  have := hr _ _ ne e.symm
  omega

theorem Ready.charge (s : Ready S q p g) (l : List3 S i j k) (hr : Late r)
    (hh : 1/5 ≤ h) (f : ℕ → ℝ) (hf : ∀ d, 0 ≤ f d)
    (he : ∀ x ∉ S, pos r x ≤ 4 → rowMean (entry r) p x - h ≤ f (pos r x)) :
    out S r q p h ≤ 3/34 * (f 1 + f 2 + f 3 + f 4) := by
  let T := Sᶜ.filter (fun x => pos r x ≤ 4)
  let D : Finset ℕ := {1,2,3,4}
  have inj : Set.InjOn (pos r) ↑T := by
    intro a ha b _ e
    have le : pos r a ≤ 4 := (mem_filter.mp ha).2
    by_contra ne
    have := hr _ _ ne e
    omega
  have sub : T.image (pos r) ⊆ D := by
    intro d m
    obtain ⟨x,hx,rfl⟩ := mem_image.mp m
    have lo := pos_one r x
    have hi := (mem_filter.mp hx).2
    simp only [D,mem_insert,mem_singleton]
    omega
  calc
    _ ≤ ∑ x ∈ Sᶜ, if pos r x ≤ 4 then 3/34 * f (pos r x) else 0 := by
      refine sum_le_sum fun x hx => ?_
      split
      next h4 =>
        exact (mul_le_mul_of_nonneg_left (he x (mem_compl.mp hx) h4) (s.rival x)).trans
          (mul_le_mul_of_nonneg_right (s.tail x (mem_compl.mp hx)) (hf _))
      next h4 =>
        apply mul_nonpos_of_nonneg_of_nonpos (s.rival x)
        apply sub_nonpos.mpr
        have hd : (5:ℝ) ≤ pos r x := by exact_mod_cast Nat.lt_of_not_ge h4
        exact (s.bound l r x).trans ((div_le_div_of_nonneg_left (by norm_num) (by norm_num) hd).trans hh)
    _ = 3/34 * ∑ d ∈ T.image (pos r), f d := by
      rw [← sum_filter,sum_image inj,mul_sum]
    _ ≤ 3/34 * ∑ d ∈ D, f d :=
      mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg sub (fun d _ _ => hf d)) (by norm_num)
    _ = _ := by norm_num [D,add_assoc]

theorem Ready.cost244 (s : Ready S q p g) (l : List3 S i j k) (hr : Late r) :
    out S r q p (244/1000) ≤ 98/1000 := by
  apply le_trans (s.charge l hr (by norm_num) (fun d => max 0 (1/(d:ℝ) - 244/1000))
    (fun _ => le_max_left _ _) ?_) (by norm_num [max_def])
  exact fun x _ _ => (sub_le_sub (s.bound l r x) le_rfl).trans (le_max_right _ _)

theorem Ready.cost244_second (s : Ready S q p g) (l : List3 S i j k) (hr : Late r)
    (hi : pos r i = 2) : out S r q p (244/1000) ≤ 76/1000 := by
  apply le_trans (s.charge l hr (by norm_num)
    (fun d => if d = 2 then 0 else max 0 (1/(d:ℝ) - 244/1000))
    (fun _ => by split; exact le_rfl; exact le_max_left _ _) ?_) (by norm_num [max_def])
  intro x hx _
  have ne : pos r x ≠ 2 := hi ▸ hr.apart l hx (by omega)
  simp only [ne,↓reduceIte]
  exact (sub_le_sub (s.bound l r x) le_rfl).trans (le_max_right _ _)

theorem Ready.cost274 (s : Ready S q p g) (l : List3 S i j k) (hr : Late r) :
    out S r q p (274/1000) ≤ 9/100 := by
  apply le_trans (s.charge l hr (by norm_num) (fun d => max 0 (1/(d:ℝ) - 274/1000))
    (fun _ => le_max_left _ _) ?_) (by norm_num [max_def])
  exact fun x _ _ => (sub_le_sub (s.bound l r x) le_rfl).trans (le_max_right _ _)

theorem Ready.head (s : Ready S q p g) (l : List3 S i j k) (hr : Late r)
    (hi : pos r i = 1) (hh : 1/4 ≤ h) :
    out S r q p h ≤ extra (p j+p k) h := by
  let f := fun d : ℕ => if d = 2 ∨ d = 3 then max 0 ((p j+p k)/(d:ℝ) - h) else 0
  have hf (d) : 0 ≤ f d := by unfold f; split; exact le_max_left _ _;exact le_rfl
  apply le_trans (s.charge l hr (by linarith) f hf ?_)
  · norm_num [f,extra,mul_add]
  intro x hx h4
  have a := hr.apart l hx (by omega)
  have lo := pos_one r x
  unfold f
  split
  · exact (sub_le_sub (s.behind l (show pos r i < pos r x by omega)) le_rfl).trans
      (le_max_right _ _)
  · have e : pos r x = 4 := by omega
    apply sub_nonpos.mpr
    have b := s.bound l r x
    rw [e] at b
    norm_num at b
    linarith

#print axioms Ready.charge
end FourRanks.Core.Insert
