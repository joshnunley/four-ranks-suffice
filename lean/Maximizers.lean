import Clean

/-! Which profiles are worst possible. For three voters, and for five or more,
a full profile is worst possible exactly when three fixed names fill the first
two places of every ballot and the profile of these three names is worst
possible. -/
open Finset
noncomputable section
namespace FourRanks.Solve
open Core.Insert (pos pos_one pos_lt pos_eq Late List3 arrange Permitted Prefix)
variable {A V : Type} [Fintype A] [DecidableEq A] [Fintype V] {rank rank' : V → A → ℕ} {v : V → ℝ}
  {S : Finset A} {r r' : A → ℕ} {e : Fin 3 ↪ A} {h g : ℝ}

omit [Fintype A] [DecidableEq A] in
theorem card_names (e : Fin 3 ↪ A) : (univ.map e).card = 3 := by simp

omit [Fintype V] in
theorem injective_late (h : ∀ i, Function.Injective (rank i)) (i : V) : Late (rank i) :=
  Core.Insert.strict_late (h i)

/-- If all ballots start with two of the three names, these names alone force the loss. -/
theorem clean_loss [Nonempty A] (hv : lottery v) (late : ∀ i, Late (rank i))
    (clean : ∀ i, Clean (univ.map e) (rank i)) {small : V → Fin 3 → ℕ}
    (inj : ∀ i, Function.Injective (small i))
    (same : ∀ i a b, entry (rank i) (e a) (e b) = entry (small i) a b)
    (big : 18/65 ≤ loss small v) (hg : Core.Sharp g) : loss small v ≤ loss rank v := by
  have eq : core (matrix rank v) e = matrix small v := by
    funext a b; exact sum_congr rfl fun i _ => by rw [same]
  have s : Setting small v (18/65) := ⟨hv,fun i => Or.inl (inj i),Or.inr ⟨rfl,inj⟩⟩
  obtain ⟨_,q,_,hq,_,hc⟩ := saddle (matrix small v)
  rw [← loss_value hv] at hc
  have self : core (matrix small v) (Function.Embedding.refl _) = matrix small v := rfl
  have balanced := s.balanced (e := Function.Embedding.refl _) hq fun b => by
    rw [self]; exact big.trans (hc b)
  have up : loss small v ≤ g := loss_le_of_response hv (Core.Insert.common small hg s.allowed)
  rw [loss_value (rank := rank) hv]
  refine le_value (lift_lottery (e := e) hq) fun x => ?_
  by_cases hx : x ∈ univ.map e
  · obtain ⟨b,_,rfl⟩ := mem_map.mp hx
    rw [lift_col]
    have : ∑ a, q a * matrix rank v (e a) (e b) = col (matrix small v) q b :=
      sum_congr rfl fun a _ => by rw [← eq]; rfl
    rw [this]; exact hc b
  · rw [col_average]
    have := sum_le_sum fun i (_ : i ∈ univ) => mul_le_mul_of_nonneg_left (outside_col (late i)
      (card_names e) (lift_lottery (e := e) hq).1 (fun x hx => lift_out hx) (fun x hx => by
        obtain ⟨a,_,rfl⟩ := mem_map.mp hx
        rw [lift_at]; exact (balanced a).1.le) hx) (hv.1 i)
    refine le_trans ?_ this
    simp only [early_clean (clean _),sub_zero,mul_one]
    rw [← sum_mul,hv.2]
    linarith [hg.high]

/-- Moving the names up strictly increases an entry when a ballot has an early outsider. -/
theorem strict_entry (inj : Function.Injective r) (n : ¬ Clean (univ.map e) r) :
    ∃ a b, entry r (e a) (e b) < entry (r ∘ e) a b := by
  have hr := Core.Insert.strict_late inj
  have hr' : Function.Injective (r ∘ e) := inj.comp e.injective
  obtain ⟨a,b,c,l,ab,bc⟩ := arrange (S := univ) (by simp) (pos (r ∘ e))
  have ab : pos (r ∘ e) a < pos (r ∘ e) b := lt_of_le_of_ne ab fun k => l.ij (hr' (pos_eq.mp k))
  have bc : pos (r ∘ e) b < pos (r ∘ e) c := lt_of_le_of_ne bc fun k => l.jk (hr' (pos_eq.mp k))
  have all (z) : z = a ∨ z = b ∨ z = c := by
    have := mem_univ z; rw [l.names] at this; simpa using this
  have lt {x y} (h : pos (r ∘ e) x < pos (r ∘ e) y) : r (e x) < r (e y) := (pos_lt (r := r ∘ e)).mp h
  have one : pos (r ∘ e) a = 1 := by
    unfold pos
    rw [card_eq_one]; refine ⟨a,?_⟩
    ext z; rw [mem_top,mem_singleton]
    refine ⟨fun h => h.elim id fun h => ?_,Or.inl⟩
    rcases all z with k|k|k
    · exact k
    · rw [k] at h; exact absurd (lt ab) (not_lt.mpr h.le)
    · rw [k] at h; exact absurd (lt (ab.trans bc)) (not_lt.mpr h.le)
  have two : pos (r ∘ e) b = 2 := by
    refine le_antisymm ?_ (by omega)
    unfold pos
    refine (card_le_card (t := {b,a}) fun z hz => ?_).trans card_le_two
    rw [mem_top] at hz; rw [mem_insert,mem_singleton]
    rcases all z with k|k|k
    · exact Or.inr k
    · exact Or.inl k
    · rcases hz with h|h
      · exact Or.inl h
      · rw [k] at h; exact absurd (lt bc) (not_lt.mpr h.le)
  have p₁ := pos_one r (e a)
  have p₂ := pos_lt.mpr (lt ab)
  have p₃ := pos_lt.mpr (lt bc)
  have below {x y} (ne : x ≠ y) (h : r (e x) < r (e y)) :
      entry r (e x) (e y) = 1 / (pos r (e x) : ℝ) ∧ entry (r ∘ e) x y = 1 / (pos (r ∘ e) x : ℝ) :=
    ⟨entry_below (e.injective.ne ne) (pos_lt.mpr h).le,entry_below ne ((pos_lt (r := r ∘ e)).mpr h).le⟩
  by_cases k : pos r (e a) = 1
  · refine ⟨b,c,?_⟩
    have three : 3 ≤ pos r (e b) := by
      by_contra! m
      exact n ⟨e a,mem_map_of_mem e (mem_univ a),e b,mem_map_of_mem e (mem_univ b),k,by omega⟩
    obtain ⟨h₁,h₂⟩ := below l.jk (lt bc)
    rw [h₁,h₂,two]
    exact one_div_lt_one_div_of_lt (by norm_num) (by exact_mod_cast three)
  · refine ⟨a,b,?_⟩
    obtain ⟨h₁,h₂⟩ := below l.ij (lt ab)
    rw [h₁,h₂,one]
    exact one_div_lt_one_div_of_lt (by norm_num) (by exact_mod_cast (by omega : 1 < pos r (e a)))

/-- If closing the gaps does not change the loss, no weighted ballot has an early outsider. -/
theorem Setting.tight [Nonempty A] (s : Setting rank v h) (big : h ≤ loss rank v)
    (inj : ∀ i, Function.Injective (rank i)) (d : Decided rank v e)
    (eq : loss (fun i => rank i ∘ e) v ≤ loss rank v) (i : V) (hi : 0 < v i) :
    Clean (univ.map e) (rank i) := by
  by_contra n
  obtain ⟨a,b,lt⟩ := strict_entry (inj i) n
  set small := fun i => rank i ∘ e with hs
  have inj' (i) : Function.Injective (small i) := (inj i).comp e.injective
  have eq : loss small v = loss rank v := le_antisymm eq (d.restrict s.weights)
  have le (a b) : core (matrix rank v) e a b ≤ matrix small v a b :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (entry_restrict e (rank i) a b) (s.weights.1 i)
  have strict : core (matrix rank v) e a b < matrix small v a b :=
    sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (entry_restrict e (rank i) a b) (s.weights.1 i))
      ⟨i,mem_univ i,mul_lt_mul_of_pos_left lt hi⟩
  -- positive optimal lotteries on both sides see the increase
  obtain ⟨_,q,_,hq,_,hc⟩ := saddle (core (matrix rank v) e)
  rw [d.value] at hc
  obtain ⟨p,_,hp,_,hr,_⟩ := saddle (matrix small v)
  rw [← loss_value s.weights,eq] at hr
  have big' : 18/65 ≤ loss small v := by rw [eq]; exact s.low.trans big
  have pp := (Rigid.solution (B := Matrix.of (matrix small v)) (L := loss small v)
    ⟨(loss_value s.weights).symm,by linarith,fun q hq hb =>
      three_rivals s.weights (injective_late inj') (by linarith) hq hb⟩ hp
      (fun a => (hr a).trans eq.ge)).2.2.2
  have qp (a) : 0 < q a := by linarith [(d.balanced q hq hc a).1]
  have lo := le_form hp hc
  have hi := form_le hq hr
  have : form (core (matrix rank v) e) q p < form (matrix small v) q p := by
    unfold form
    refine sum_lt_sum (fun x _ => sum_le_sum fun y _ => ?_) ⟨a,mem_univ a,sum_lt_sum (fun y _ => ?_) ⟨b,mem_univ b,?_⟩⟩
    · exact mul_le_mul_of_nonneg_left (le x y) (mul_nonneg (hq.1 x) (hp.1 y))
    · exact mul_le_mul_of_nonneg_left (le a y) (mul_nonneg (hq.1 a) (hp.1 y))
    · exact mul_lt_mul_of_pos_left strict (mul_pos (qp a) (pp b))
  linarith

variable {m n : ℕ}

/-- The paper's description of the worst full profiles. -/
theorem worst_profiles (hm : 3 ≤ m) (hn : n = 3 ∨ 5 ≤ n) {rank : Fin n → Fin m → ℕ}
    (inj : ∀ i, Function.Injective (rank i)) :
    loss rank (equal n) = worst (m := m) Function.Injective n ↔
      ∃ e : Fin 3 ↪ Fin m, (∀ i, Clean (univ.map e) (rank i)) ∧
        loss (fun i => rank i ∘ e) (equal n) = worst (m := 3) Function.Injective n := by
  have n0 : 0 < n := by omega
  have : Nonempty (Fin m) := ⟨⟨0,by omega⟩⟩
  have large := three_large hn
  have hv := equal_lottery n0
  obtain ⟨g,hg⟩ := Core.sharp_exists
  rw [same_worst hm hn]
  constructor
  · intro eq
    have s : Setting rank (equal n) (18/65) := ⟨hv,fun i => Or.inl (inj i),Or.inr ⟨rfl,inj⟩⟩
    obtain ⟨e,_,d⟩ := s.three (eq ▸ large) hg
    have up : loss (fun i => rank i ∘ e) (equal n) ≤ worst (m := 3) Function.Injective n :=
      loss_le_worst n0 fun i => (inj i).comp e.injective
    exact ⟨e,fun i => s.tight (eq ▸ large) inj d (eq ▸ up) i (by unfold equal; positivity),
      le_antisymm up (eq ▸ d.restrict hv)⟩
  · rintro ⟨e,clean,eq⟩
    refine le_antisymm ((loss_le_worst n0 inj).trans_eq (same_worst hm hn)) ?_
    rw [← eq] at large ⊢
    exact clean_loss hv (injective_late inj) clean (fun i => (inj i).comp e.injective)
      (fun i => ((clean i).project (injective_late inj i)).2) large hg

#print axioms worst_profiles
end FourRanks.Solve
