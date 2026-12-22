import Loss

/-! The payoff of one ballot, written with the reported names in order.
Everything not reported is tied, and could be placed first after the report. -/
open Finset
noncomputable section
namespace FourRanks
open Core.Insert (Prefix)
variable {A : Type} [Fintype A] {s : ℕ} {r : A → ℕ} {q p : A → ℝ}

/-- The ballot r reports e 0, e 1, ..., e (s-1) in this order. -/
structure Reports (r : A → ℕ) (e : Fin s → A) : Prop where
  ordered : StrictMono (r ∘ e)
  first : ∀ x, x ∉ Set.range e → ∀ i, r (e i) < r x
  tied : ∀ x, x ∉ Set.range e → ∀ y, y ∉ Set.range e → r x = r y

omit [Fintype A] in
theorem Reports.inj {e : Fin s → A} (h : Reports r e) : Function.Injective e :=
  fun _ _ he => h.ordered.injective (congrArg r he)

theorem Core.Insert.Prefix.reports (h : Prefix s r) (hs : s ≤ Fintype.card A) :
    ∃ e : Fin s → A, Reports r e := by
  classical
  obtain ⟨S,c,inj,first,tied⟩ := h
  rw [min_eq_left hs] at c
  have c' : (S.image r).card = s := by rw [card_image_of_injOn inj,c]
  let f := (S.image r).orderEmbOfFin c'
  have hf (i) : ∃ x ∈ S, r x = f i := mem_image.mp (orderEmbOfFin_mem _ c' i)
  choose e he hr using hf
  have mono : StrictMono (r ∘ e) := fun i j hij => by
    simpa only [Function.comp_apply,hr] using f.strictMono hij
  have ei : Function.Injective e := fun _ _ h => mono.injective (congrArg r h)
  have range : ∀ x, x ∈ S ↔ x ∈ Set.range e := by
    have : univ.image e = S := eq_of_subset_of_card_le
      (fun x hx => by obtain ⟨i,_,rfl⟩ := mem_image.mp hx; exact he i)
      (by rw [card_image_of_injective _ ei,card_univ,Fintype.card_fin,c])
    intro x
    rw [← this]; simp
  exact ⟨e,mono,fun x hx i => first _ (he i) _ (mt (range x).mp hx),
    fun x hx y hy => tied _ (mt (range x).mp hx) _ (mt (range y).mp hy)⟩

variable [DecidableEq A] {e : Fin s → A}

/-- Names reported in places 1 through i+1. -/
def shown (e : Fin s → A) (i : Fin s) : Finset A := (univ.filter fun j => j ≤ i).image e

theorem Reports.top_shown (h : Reports r e) (i : Fin s) : top r (e i) = shown e i := by
  ext x
  simp only [mem_top,shown,mem_image,mem_filter,mem_univ,true_and]
  constructor
  · rintro (rfl|lt)
    · exact ⟨i,le_rfl,rfl⟩
    · by_cases hx : x ∈ Set.range e
      · obtain ⟨j,rfl⟩ := hx
        exact ⟨j,(h.ordered.lt_iff_lt.mp lt).le,rfl⟩
      · exact absurd lt (not_lt.mpr (h.first x hx i).le)
  · rintro ⟨j,hj,rfl⟩
    rcases hj.eq_or_lt with rfl|lt
    · exact Or.inl rfl
    · exact Or.inr (h.ordered lt)

theorem Reports.top_other (h : Reports r e) {x : A} (hx : x ∉ Set.range e) :
    top r x = insert x (univ.image e) := by
  ext y
  simp only [mem_top,mem_insert,mem_image,mem_univ,true_and]
  refine or_congr_right ⟨fun lt => ?_,fun ⟨i,hi⟩ => hi ▸ h.first x hx i⟩
  by_contra hy
  exact lt.ne (h.tied y hy x hx)

theorem Reports.entry_shown (h : Reports r e) (i : Fin s) (x : A) :
    entry r (e i) x = if x ∈ shown e i then 0 else 1 / ((i : ℝ) + 1) := by
  have c : (shown e i).card = i + 1 := by
    rw [shown,card_image_of_injective _ h.inj]
    have : (univ.filter fun j : Fin s => j ≤ i) = Iic i := by ext; simp
    rw [this,Fin.card_Iic]
  simp only [entry,h.top_shown,c,Nat.cast_add,Nat.cast_one]

theorem Reports.entry_other (h : Reports r e) {x : A} (hx : x ∉ Set.range e) (y : A) :
    entry r x y = if y = x ∨ y ∈ Set.range e then 0 else 1 / ((s : ℝ) + 1) := by
  have n : x ∉ univ.image e := by simpa using hx
  have c : (top r x).card = s + 1 := by
    rw [h.top_other hx,card_insert_of_notMem n,card_image_of_injective _ h.inj,
      card_univ,Fintype.card_fin]
  have m : y ∈ top r x ↔ y = x ∨ y ∈ Set.range e := by simp [h.top_other hx]
  simp only [entry,c,m,Nat.cast_add,Nat.cast_one]

/-- Winning probability of the names that the ballot does not report. -/
def rest (e : Fin s → A) (p : A → ℝ) : ℝ := ∑ x ∈ (univ.image e)ᶜ, p x

theorem rest_eq (he : Function.Injective e) (hp : lottery p) :
    rest e p = 1 - ∑ i, p (e i) := by
  rw [rest,← hp.2,← sum_add_sum_compl (univ.image e) p,sum_image he.injOn]
  ring

theorem Reports.form_eq (h : Reports r e) (hp : lottery p) :
    form (entry r) q p =
      (∑ i, q (e i) * ((1 - ∑ j ∈ univ.filter (· ≤ i), p (e j)) / ((i : ℝ) + 1))) +
      ∑ x ∈ (univ.image e)ᶜ, q x * ((rest e p - p x) / ((s : ℝ) + 1)) := by
  rw [by_rows,← sum_add_sum_compl (univ.image e),sum_image h.inj.injOn]
  congr 1
  · refine sum_congr rfl fun i _ => congrArg (q (e i) * ·) ?_
    have : (∑ j ∈ univ.filter (· ≤ i), p (e j)) = ∑ x ∈ shown e i, p x :=
      (sum_image h.inj.injOn).symm
    have left : 1 - ∑ x ∈ shown e i, p x = ∑ x ∈ (shown e i)ᶜ, p x := by
      rw [sub_eq_iff_eq_add',sum_add_sum_compl,hp.2]
    rw [this,left,sum_div,row,← sum_add_sum_compl (shown e i)]
    rw [sum_eq_zero fun x hx => by rw [h.entry_shown,if_pos hx,mul_zero],zero_add]
    exact sum_congr rfl fun x hx => by
      rw [h.entry_shown,if_neg (mem_compl.mp hx),mul_one_div]
  · refine sum_congr rfl fun x hx => congrArg (q x * ·) ?_
    have hx' : x ∉ Set.range e := by simpa using hx
    rw [rest,← add_sum_erase _ p hx,add_sub_cancel_left,sum_div,row,
      ← sum_add_sum_compl (univ.image e)]
    rw [sum_eq_zero fun y hy => by
      rw [h.entry_other hx',if_pos (Or.inr (by simpa using hy)),mul_zero],zero_add,
      ← add_sum_erase _ _ hx,h.entry_other hx',if_pos (Or.inl rfl),mul_zero,zero_add]
    refine sum_congr rfl fun y hy => ?_
    obtain ⟨ne,hy⟩ := mem_erase.mp hy
    rw [h.entry_other hx',if_neg (not_or.mpr ⟨ne,by simpa using hy⟩),mul_one_div]

/-- A common answer to every ballot of one kind bounds every profile. -/
theorem loss_le_of_response {V : Type} [Fintype V] [Nonempty A] {rank : V → A → ℕ}
    {v : V → ℝ} {b : ℝ} (hv : lottery v) (h : response rank b) : loss rank v ≤ b := by
  obtain ⟨p,hp,hb⟩ := universal_of_response rank h v hv
  exact (loss_iff hv false).mpr ⟨p,hp,fun a u hu _ => hb a u hu⟩

#print axioms Core.Insert.Prefix.reports
#print axioms Reports.form_eq
#print axioms loss_le_of_response
end FourRanks
