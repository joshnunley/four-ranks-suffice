import Structure

/-! Fewer candidates. Deleting candidates raises regrets among the others,
since ranks move up. Appending candidates at the bottom cannot lower the loss.
Together these compare electorates with different numbers of candidates. -/
open Finset
noncomputable section
namespace FourRanks
open Core.Insert (Prefix)
variable {A B V : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype V]
  {K K' : A → A → ℝ}

omit [DecidableEq A] in
theorem value_mono [Nonempty A] (h : ∀ a b, K a b ≤ K' a b) : gameValue K ≤ gameValue K' := by
  obtain ⟨p,_,hp,_,hr,_⟩ := saddle K'
  exact value_le hp fun a =>
    (sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (h a b) (hp.1 b)).trans (hr a)

theorem top_restrict (e : B ↪ A) (r : A → ℕ) (a : B) : (top (r ∘ e) a).map e ⊆ top r (e a) := by
  intro x hx
  obtain ⟨b,hb,rfl⟩ := mem_map.mp hx
  simp only [mem_top,Function.comp_apply] at hb ⊢
  exact hb.imp_left (congrArg e)

theorem entry_restrict (e : B ↪ A) (r : A → ℕ) (a b : B) : entry r (e a) (e b) ≤ entry (r ∘ e) a b := by
  have same : e b ∈ top r (e a) ↔ b ∈ top (r ∘ e) a := by
    simp only [mem_top,Function.comp_apply,e.injective.eq_iff]
  simp only [entry,same]
  split
  · rfl
  · refine one_div_le_one_div_of_le (by exact_mod_cast card_pos (r ∘ e) a) ?_
    rw [← card_map e]
    exact_mod_cast card_le_card (top_restrict e r a)

/-- The ballot r' lists the names of r in the same order, before all others. -/
structure Appended (e : B ↪ A) (r : B → ℕ) (r' : A → ℕ) : Prop where
  same : ∀ a b, r' (e a) < r' (e b) ↔ r a < r b
  below : ∀ x ∉ Set.range e, ∀ a, r' (e a) < r' x

theorem Appended.top {e : B ↪ A} {r : B → ℕ} {r' : A → ℕ} (h : Appended e r r') (a : B) :
    top r' (e a) = (top r a).map e := by
  ext x
  by_cases hx : x ∈ Set.range e
  · obtain ⟨b,rfl⟩ := hx
    simp only [mem_top,mem_map',e.injective.eq_iff,h.same]
  · have n : x ∉ (FourRanks.top r a).map e := fun m => by
      obtain ⟨b,_,rfl⟩ := mem_map.mp m; exact hx (Set.mem_range_self b)
    simp only [n,iff_false,mem_top,not_or]
    exact ⟨fun k => hx (k ▸ Set.mem_range_self a),(h.below x hx a).asymm⟩

/-- Appending names at the bottom of every ballot does not reduce the loss. -/
theorem append_loss [Nonempty B] {e : B ↪ A} {rank : V → B → ℕ} {rank' : V → A → ℕ} {v : V → ℝ}
    (hv : lottery v) (h : ∀ i, Appended e (rank i) (rank' i)) : loss rank v ≤ loss rank' v := by
  have : Nonempty A := ⟨e (Classical.arbitrary B)⟩
  obtain ⟨p,_,hp,_,hr,_⟩ := saddle (matrix rank' v)
  rw [loss_value hv,loss_value hv]
  -- send the winning probability of the new names to one old name
  let b₀ := Classical.arbitrary B
  let P := ∑ x ∈ (univ.map e)ᶜ, p x
  let p' (b : B) : ℝ := p (e b) + if b = b₀ then P else 0
  have P0 : 0 ≤ P := sum_nonneg fun x _ => hp.1 x
  have split (f : A → ℝ) : ∑ x, f x = ∑ b, f (e b) + ∑ x ∈ (univ.map e)ᶜ, f x := by
    rw [← sum_add_sum_compl (univ.map e),sum_map]
  have total : lottery p' := by
    refine ⟨fun b => add_nonneg (hp.1 _) (by split; exacts [P0,le_rfl]),?_⟩
    simp only [p',sum_add_distrib,sum_ite_eq',mem_univ,if_true]
    rw [← hp.2,split]
  refine value_le total fun a => ?_
  refine le_trans ?_ (hr (e a))
  rw [row_average',row_average']
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hv.1 i)
  have old (b) : entry (rank' i) (e a) (e b) = entry (rank i) a b := by
    simp only [entry,(h i).top,card_map,mem_map']
  have new {x} (hx : x ∈ (univ.map e)ᶜ) : entry (rank i) a b₀ ≤ entry (rank' i) (e a) x := by
    have n : x ∉ (FourRanks.top (rank i) a).map e := fun m =>
      mem_compl.mp hx (map_subset_map.mpr (subset_univ _) m)
    simp only [entry,(h i).top,card_map,if_neg n]
    split
    · positivity
    · rfl
  simp only [row]
  rw [split]
  simp only [old,p',add_mul,sum_add_distrib,ite_mul,zero_mul,sum_ite_eq',mem_univ,if_true]
  refine add_le_add_right ?_ _
  rw [sum_mul]
  exact sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (new hx) (hp.1 x)

/-- The worst loss does not decrease with the number of candidates. -/
theorem worst_mono {m m' n : ℕ} (hm : 0 < m) (h : m ≤ m') (hn : 0 < n) :
    worst (m := m) Function.Injective n ≤ worst (m := m') Function.Injective n := by
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  refine worst_le hn ⟨Fin.val,Fin.val_injective⟩ fun rank inj => ?_
  let e : Fin m ↪ Fin m' := ⟨Fin.castLE h,Fin.castLE_injective h⟩
  let top (i : Fin n) := univ.sup (rank i)
  let rank' (i : Fin n) (x : Fin m') : ℕ :=
    if hx : x.val < m then rank i ⟨x,hx⟩ else top i + 1 + x.val
  have on (i a) : rank' i (e a) = rank i a := by simp [rank',e]
  have off (i) {x : Fin m'} (hx : ¬ x.val < m) : rank' i x = top i + 1 + x.val := dif_neg hx
  have le (i a) : rank i a ≤ top i := le_sup (f := rank i) (mem_univ a)
  refine (append_loss (rank' := rank') (e := e) (equal_lottery hn) fun i => ⟨fun a b => ?_,fun x hx a => ?_⟩).trans
    (loss_le_worst hn fun i x y k => ?_)
  · rw [on,on]
  · have : ¬ x.val < m := fun k => hx ⟨⟨x,k⟩,Fin.ext rfl⟩
    rw [on,off i this]; have := le i a; omega
  · by_cases hx : x.val < m <;> by_cases hy : y.val < m
    · simp only [rank',dif_pos hx,dif_pos hy] at k
      exact Fin.ext (congrArg (fun z : Fin m => z.val) (inj i k))
    · rw [off i hy] at k
      simp only [rank',dif_pos hx] at k
      have := le i ⟨x,hx⟩; omega
    · rw [off i hx] at k
      simp only [rank',dif_pos hy] at k
      have := le i ⟨y,hy⟩; omega
    · rw [off i hx,off i hy] at k
      exact Fin.ext (by omega)

namespace Solve
variable {rank : V → A → ℕ} {v : V → ℝ} {h : ℝ} {e : Fin 3 ↪ A}

/-- The loss is at most the loss of the profile restricted to the three names. -/
theorem Decided.restrict (hv : lottery v) (d : Decided rank v e) :
    loss rank v ≤ loss (fun i => rank i ∘ e) v := by
  rw [← d.value,loss_value hv]
  refine value_mono fun a b => sum_le_sum fun i _ => ?_
  exact mul_le_mul_of_nonneg_left (entry_restrict e (rank i) a b) (hv.1 i)

/-- Three names decide the profile. This is the common first step below. -/
theorem Setting.three [Nonempty A] (s : Setting rank v h) (big : h ≤ loss rank v) {g : ℝ}
    (hg : Core.Sharp g) : ∃ e : Fin 3 ↪ A, Few rank v g h (univ.map e) ∧ Decided rank v e := by
  obtain ⟨S,few⟩ := s.few hg big
  have eq := S.equivFinOfCardEq few.size
  let e : Fin 3 ↪ A := eq.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have : univ.map e = S := by
    ext x
    simp only [e,mem_map,mem_univ,true_and,Function.Embedding.trans_apply,Equiv.coe_toEmbedding,
      Function.Embedding.subtype_apply]
    exact ⟨fun ⟨a,h⟩ => h ▸ (eq.symm a).2,fun h => ⟨eq ⟨x,h⟩,by simp⟩⟩
  exact ⟨e,this ▸ few,s.decided hg big (this ▸ few)⟩

end Solve

/-- When three candidates already force a loss of 18/65, more candidates do not
increase the worst loss. -/
theorem worst_three {m n : ℕ} (hm : 3 ≤ m) (hn : 0 < n)
    (h : 18/65 ≤ worst (m := 3) Function.Injective n) :
    worst (m := m) Function.Injective n = worst (m := 3) Function.Injective n := by
  refine le_antisymm ?_ (worst_mono (by norm_num) hm hn)
  have : Nonempty (Fin m) := ⟨⟨0,by omega⟩⟩
  refine worst_le hn ⟨Fin.val,Fin.val_injective⟩ fun rank inj => ?_
  rcases le_or_gt (18/65) (loss rank (equal n)) with big|small
  · obtain ⟨g,hg⟩ := Core.sharp_exists
    have s : Solve.Setting rank (equal n) (18/65) :=
      ⟨equal_lottery hn,fun i => Or.inl (inj i),Or.inr ⟨rfl,inj⟩⟩
    obtain ⟨e,_,d⟩ := s.three big hg
    exact (d.restrict (equal_lottery hn)).trans
      (loss_le_worst hn fun i => (inj i).comp e.injective)
  · exact small.le.trans h

#print axioms append_loss
#print axioms worst_three
end FourRanks
