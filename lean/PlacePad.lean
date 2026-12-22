import PlaceSort
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Data.Fintype.Option

/-! One extra candidate of rival weight zero. A response to the enlarged game
gives a response to the original one, by moving the extra winning probability
to any original name. -/
open Finset
noncomputable section
namespace FourRanks.Three
variable {A : Type} [Fintype A] [DecidableEq A]

/-- The rival weights with the extra candidate. -/
def padded (q : A → ℝ) (x : Option A) : ℝ := x.elim 0 q

omit [DecidableEq A] in
theorem padded_lottery {q : A → ℝ} (hq : lottery q) : lottery (padded q) :=
  ⟨fun x => by cases x; exacts [le_rfl,hq.1 _],by
    rw [Fintype.sum_option]; exact (zero_add _).trans hq.2⟩

/-- Give the extra winning probability to a. -/
def unpad (a : A) (p : Option A → ℝ) (x : A) : ℝ := p (some x) + if x = a then p none else 0

theorem unpad_lottery (a : A) {p : Option A → ℝ} (hp : lottery p) : lottery (unpad a p) := by
  refine ⟨fun x => add_nonneg (hp.1 _) (by split; exacts [hp.1 _,le_rfl]),?_⟩
  have := hp.2
  rw [Fintype.sum_option] at this
  simp only [unpad,sum_add_distrib,sum_ite_eq',mem_univ,if_true]
  linarith

/-- The extra name is unreported, and last if everything else is reported. -/
theorem Reports.pad {r : A → ℕ} {e : Fin 3 → A} (h : Reports r e) :
    ∃ R, (∀ x, r x ≤ R) ∧ Reports (fun x : Option A => x.elim R r) (some ∘ e) := by
  have out (x : A) : some x ∉ Set.range (some ∘ e) ↔ x ∉ Set.range e := by simp
  by_cases all : ∃ y, y ∉ Set.range e
  · obtain ⟨y,hy⟩ := all
    have top (x) : r x ≤ r y := by
      by_cases hx : x ∈ Set.range e
      · obtain ⟨i,rfl⟩ := hx; exact (h.first y hy i).le
      · exact (h.tied x hx y hy).le
    refine ⟨r y,top,h.ordered,fun x hx i => ?_,fun x hx z hz => ?_⟩
    · cases x with
      | none => exact h.first y hy i
      | some x => exact h.first x ((out x).mp hx) i
    · cases x <;> cases z
      · rfl
      · next z => exact h.tied y hy z ((out z).mp hz)
      · next x => exact h.tied x ((out x).mp hx) y hy
      · next x z => exact h.tied x ((out x).mp hx) z ((out z).mp hz)
  · push Not at all
    have low (x) : r x ≤ univ.sup r := le_sup (f := r) (mem_univ x)
    refine ⟨univ.sup r + 1,fun x => (low x).trans (Nat.le_succ _),h.ordered,fun x hx i => ?_,
      fun x hx z hz => ?_⟩
    · cases x with
      | none => exact Nat.lt_succ_of_le (low _)
      | some x => exact absurd (all x) ((out x).mp hx)
    · cases x with
      | none => cases z with
        | none => rfl
        | some z => exact absurd (all z) ((out z).mp hz)
      | some x => exact absurd (all x) ((out x).mp hx)

theorem unpad_le {r : A → ℕ} {R : ℕ} (hR : ∀ x, r x ≤ R) {q : A → ℝ} (hq : lottery q) (a : A)
    {p : Option A → ℝ} (hp : lottery p) : form (entry r) q (unpad a p) ≤
      form (entry fun x : Option A => x.elim R r) (padded q) p := by
  have top (x : A) : FourRanks.top (fun y : Option A => y.elim R r) (some x) =
      (FourRanks.top r x).map Function.Embedding.some := by
    ext y
    cases y with
    | none => simp [mem_top,hR x]
    | some y => simp [mem_top]
  have same (x y : A) : entry (fun z : Option A => z.elim R r) (some x) (some y) = entry r x y := by
    simp [entry,top]
  have extra (x y : A) : entry r x y ≤ entry (fun z : Option A => z.elim R r) (some x) none := by
    simp only [entry,top,card_map]
    rw [if_neg (show none ∉ (FourRanks.top r x).map Function.Embedding.some by simp)]
    split
    · positivity
    · rfl
  rw [by_rows,by_rows,Fintype.sum_option]
  simp only [padded,Option.elim_none,Option.elim_some,zero_mul,zero_add]
  refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hq.1 x)
  simp only [row]
  rw [Fintype.sum_option]
  simp only [same,unpad,add_mul,sum_add_distrib,ite_mul,zero_mul,sum_ite_eq',mem_univ,if_true]
  linarith [mul_le_mul_of_nonneg_left (extra x a) (hp.1 none)]

#print axioms unpad_le
end FourRanks.Three
