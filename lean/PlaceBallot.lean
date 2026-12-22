import PlaceEnds
import PrefixForm

/-! A certificate for weights on the retained names bounds the payoff of every
ballot that reports three names, whatever the number of candidates. -/
open Finset
noncomputable section
namespace FourRanks.Three
variable {A : Type} [Fintype A] [DecidableEq A] {n : ℕ} {f : ℕ → A} {q : A → ℝ}
  {y w : ℕ → ℝ} {σ d : ℝ}

/-- The names f 0, ..., f (n-1) are retained. Up to the scale σ they have rival
weights y 0, ..., y (n-1), and no other name has more than y n. -/
structure Retained (n : ℕ) (f : ℕ → A) (q : A → ℝ) (y : ℕ → ℝ) (σ : ℝ) : Prop where
  inj : ∀ u < n, ∀ v < n, f u = f v → u = v
  weight : ∀ u < n, y u = σ * q (f u)
  other : ∀ x, x ∉ (range n).image f → σ * q x ≤ y n
  blank : y (n + 1) = 0

/-- The position of a retained name, and n for every other name. -/
def sym (n : ℕ) (f : ℕ → A) (x : A) : ℕ := if h : ∃ u < n, f u = x then h.choose else n

omit [Fintype A] in
theorem sym_kept {x : A} (h : x ∈ (range n).image f) : sym n f x < n ∧ f (sym n f x) = x := by
  have h : ∃ u < n, f u = x := by simpa using h
  rw [sym,dif_pos h]
  exact h.choose_spec

omit [Fintype A] in
theorem sym_other {x : A} (h : x ∉ (range n).image f) : sym n f x = n :=
  dif_neg (by simpa using h)

omit [Fintype A] in
theorem sym_f (inj : ∀ u < n, ∀ v < n, f u = f v → u = v) {u : ℕ} (hu : u < n) : sym n f (f u) = u := by
  obtain ⟨h,e⟩ := sym_kept (mem_image_of_mem f (mem_range.mpr hu))
  exact inj _ h _ hu e

/-- The winner lottery with the given weights on the retained names. -/
def answer (n : ℕ) (f : ℕ → A) (w : ℕ → ℝ) (x : A) : ℝ := w (sym n f x) / ∑ u ∈ range n, w u

/-- A sum over names that vanishes outside the retained ones. -/
theorem sum_kept (inj : ∀ u < n, ∀ v < n, f u = f v → u = v) (g : A → ℝ)
    (h : ∀ x, x ∉ (range n).image f → g x = 0) : ∑ x, g x = ∑ u ∈ range n, g (f u) := by
  rw [← sum_subset (subset_univ _) fun x _ hx => h x hx]
  exact sum_image fun u hu v hv => inj u (mem_range.mp hu) v (mem_range.mp hv)

theorem answer_lottery (inj : ∀ u < n, ∀ v < n, f u = f v → u = v) (w0 : ∀ u, 0 ≤ w u)
    (inside : ∀ u, n ≤ u → w u = 0) (pos : 0 < ∑ u ∈ range n, w u) : lottery (answer n f w) := by
  refine ⟨fun x => div_nonneg (w0 _) pos.le,?_⟩
  rw [sum_kept inj _ fun x hx => by rw [answer,sym_other hx,inside n le_rfl,zero_div]]
  rw [sum_congr rfl fun u hu => by rw [answer,sym_f inj (mem_range.mp hu)],← sum_div]
  exact div_self pos.ne'

omit [Fintype A] in
/-- Words read off a ballot. -/
theorem word {e : Fin 3 → A} (he : Function.Injective e) :
    Word n (sym n f (e 0)) (sym n f (e 1)) (sym n f (e 2)) := by
  have le (x) : sym n f x ≤ n := by
    by_cases h : x ∈ (range n).image f
    · exact (sym_kept h).1.le
    · exact (sym_other h).le
  have ne {i j : Fin 3} (hij : i ≠ j) (h : sym n f (e i) < n) : sym n f (e i) ≠ sym n f (e j) := by
    intro k
    have lt (x) (h : sym n f x < n) : x ∈ (range n).image f := by_contra fun k => h.ne (sym_other k)
    have hi := (sym_kept (lt _ h)).2
    have hj := (sym_kept (lt _ (k ▸ h))).2
    exact hij (he (hi.symm.trans ((congrArg f k).trans hj)))
  exact ⟨⟨by have := le (e 0); omega,by have := le (e 1); omega,by have := le (e 2); omega⟩,
    fun h => ⟨ne (by decide) h,ne (by decide) h⟩,ne (by decide)⟩

theorem last (a b c u : ℕ) : ({a,b,c,u} : Finset ℕ) = insert u {a,b,c} := by ext; simp; tauto

/-- Twelve times the payoff of a ballot. The last sum is the rival weight of the
names that are neither retained nor reported. -/
theorem payoff {r : A → ℕ} {e : Fin 3 → A} (hr : Reports r e)
    (inj : ∀ u < n, ∀ v < n, f u = f v → u = v) (weight : ∀ u < n, y u = σ * q (f u))
    (w0 : ∀ u, 0 ≤ w u) (inside : ∀ u, n ≤ u → w u = 0) (pos : 0 < ∑ u ∈ range n, w u)
    {a b c : ℕ} (ha : a = sym n f (e 0)) (hb : b = sym n f (e 1)) (hc : c = sym n f (e 2)) :
    12 * (σ * ∑ u ∈ range n, w u) * form (entry r) q (answer n f w) =
      12 * (σ * q (e 0) * left n w {a}) + 6 * (σ * q (e 1) * left n w {a,b}) +
      4 * (σ * q (e 2) * left n w {a,b,c}) + 3 * (∑ u ∈ range n \ {a,b,c}, y u * left n w {a,b,c,u} +
        (∑ x ∈ ((range n).image f ∪ univ.image e)ᶜ, σ * q x) * left n w {a,b,c}) := by
  set W := ∑ u ∈ range n, w u with hW
  set K := (range n).image f with hK
  have lt (x) : sym n f x < n ↔ x ∈ K :=
    ⟨fun h => by_contra fun k => h.ne (sym_other k),fun h => (sym_kept h).1⟩
  obtain ⟨_,ab,bc⟩ : Word n a b c := by rw [ha,hb,hc]; exact word hr.inj
  have sep (h : b < n) : b ≠ a := fun k => (ab (k ▸ h)).1 k.symm
  have sep' (h : c < n) : c ≠ a ∧ c ≠ b := ⟨fun k => (ab (k ▸ h)).2 k.symm,fun k => bc (k ▸ h) k.symm⟩
  have hp := answer_lottery inj w0 inside pos
  have pw (x) : W * answer n f w x = w (sym n f x) := by
    rw [answer,mul_div_cancel₀ _ pos.ne']
  -- the four tails of winner weight
  have l₀ : left n w ∅ = W := by simp [left,hW]
  have l₁ : w a + left n w {a} = W := by
    rw [← insert_empty_eq,left_insert inside (by simp),l₀]
  have l₂ : w b + left n w {a,b} = left n w {a} := by
    rw [pair_comm,left_insert inside fun h => by simpa using sep h]
  have abc : ({a,b,c} : Finset ℕ) = insert c {a,b} := by simpa using last a a b c
  have l₃ : w c + left n w {a,b,c} = left n w {a,b} := by
    rw [abc,left_insert inside fun h => by simpa using sep' h]
  have l₄ (u) (hu : u ∉ ({a,b,c} : Finset ℕ)) : w u + left n w {a,b,c,u} = left n w {a,b,c} := by
    rw [last,left_insert inside fun _ => hu]
  have tail : W * rest e (answer n f w) = left n w {a,b,c} := by
    rw [rest_eq hr.inj hp,Fin.sum_univ_three,mul_sub,mul_add,mul_add,pw,pw,pw,← ha,← hb,← hc]
    linarith
  -- unreported names, retained or not
  have listed : (univ.image e)ᶜ.filter (· ∈ K) = (range n \ {a,b,c}).image f := by
    ext x
    simp only [mem_filter,mem_compl,mem_image,mem_univ,true_and,mem_sdiff,mem_range,mem_insert,
      mem_singleton,not_or]
    constructor
    · rintro ⟨h,hx⟩
      obtain ⟨h₁,h₂⟩ := sym_kept hx
      have sep (i) (k : sym n f x = sym n f (e i)) : False := by
        refine h ⟨i,?_⟩
        rw [← h₂,k,(sym_kept ((lt (e i)).mp (k ▸ h₁))).2]
      exact ⟨_,⟨h₁,ha ▸ sep 0,hb ▸ sep 1,hc ▸ sep 2⟩,h₂⟩
    · rintro ⟨u,⟨hu,h₁,h₂,h₃⟩,rfl⟩
      refine ⟨?_,mem_image_of_mem f (mem_range.mpr hu)⟩
      rintro ⟨i,hi⟩
      have : u = sym n f (e i) := by rw [hi,sym_f inj hu]
      fin_cases i
      · exact h₁ (this.trans ha.symm)
      · exact h₂ (this.trans hb.symm)
      · exact h₃ (this.trans hc.symm)
  have others : (univ.image e)ᶜ.filter (· ∉ K) = (K ∪ univ.image e)ᶜ := by
    ext x; simp only [mem_filter,mem_compl,mem_union,not_or]; tauto
  have finj : Set.InjOn f ↑(range n \ {a,b,c}) := fun u hu v hv =>
    inj u (mem_range.mp (mem_sdiff.mp hu).1) v (mem_range.mp (mem_sdiff.mp hv).1)
  have un : W * ∑ x ∈ (univ.image e)ᶜ, σ * q x * (rest e (answer n f w) - answer n f w x) =
      ∑ u ∈ range n \ {a,b,c}, y u * left n w {a,b,c,u} +
        (∑ x ∈ (K ∪ univ.image e)ᶜ, σ * q x) * left n w {a,b,c} := by
    rw [← sum_filter_add_sum_filter_not _ (· ∈ K),listed,others,sum_image finj,mul_add,mul_sum]
    refine congrArg₂ (· + ·) (sum_congr rfl fun u hu => ?_) ?_
    · obtain ⟨hu,hm⟩ := mem_sdiff.mp hu
      have hu := mem_range.mp hu
      rw [weight u hu]
      have := pw (f u)
      rw [sym_f inj hu] at this
      linear_combination (σ * q (f u)) * (tail - this - l₄ u hm)
    · rw [mul_sum,sum_mul]
      refine sum_congr rfl fun x hx => ?_
      have hx' : x ∉ K := fun h => (mem_compl.mp hx) (mem_union_left _ h)
      have := pw x
      rw [sym_other hx',inside n le_rfl] at this
      linear_combination (σ * q x) * (tail - this)
  have pay : σ * W * form (entry r) q (answer n f w) =
      σ * q (e 0) * left n w {a} + σ * q (e 1) * left n w {a,b} / 2 +
      σ * q (e 2) * left n w {a,b,c} / 3 +
      W * (∑ x ∈ (univ.image e)ᶜ, σ * q x * (rest e (answer n f w) - answer n f w x)) / 4 := by
    have s : ∑ x ∈ (univ.image e)ᶜ, q x * ((rest e (answer n f w) - answer n f w x) / (((3:ℕ):ℝ) + 1)) =
        (∑ x ∈ (univ.image e)ᶜ, q x * (rest e (answer n f w) - answer n f w x)) / 4 := by
      rw [sum_div]
      exact sum_congr rfl fun _ _ => by push_cast; ring
    have s' : ∑ x ∈ (univ.image e)ᶜ, σ * q x * (rest e (answer n f w) - answer n f w x) =
        σ * ∑ x ∈ (univ.image e)ᶜ, q x * (rest e (answer n f w) - answer n f w x) := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    have f0 : (univ.filter fun j : Fin 3 => j ≤ 0) = {0} := by decide
    have f1 : (univ.filter fun j : Fin 3 => j ≤ 1) = {0,1} := by decide
    have f2 : (univ.filter fun j : Fin 3 => j ≤ 2) = {0,1,2} := by decide
    have p0 := pw (e 0)
    have p1 := pw (e 1)
    have p2 := pw (e 2)
    rw [hr.form_eq hp,s,s']
    simp only [Fin.sum_univ_three,f0,f1,f2,sum_singleton]
    rw [sum_pair (by decide),sum_insert (by decide),sum_pair (by decide)]
    norm_num
    rw [← ha] at p0
    rw [← hb] at p1
    rw [← hc] at p2
    linear_combination (-(σ * q (e 0)) - σ * q (e 1) / 2 - σ * q (e 2) / 3) * (p0 + l₁) +
      (-(σ * q (e 1) / 2) - σ * q (e 2) / 3) * (p1 + l₂) - σ * q (e 2) / 3 * (p2 + l₃)
  rw [un] at pay
  linear_combination 12 * pay

/-- If every rival weight is on the retained names, the payoff is read off the word. -/
theorem payoff_inside {r : A → ℕ} {e : Fin 3 → A} (hr : Reports r e)
    (inj : ∀ u < n, ∀ v < n, f u = f v → u = v) (weight : ∀ u < n, y u = σ * q (f u))
    (zero : ∀ x, x ∉ (range n).image f → q x = 0) (yn : y n = 0)
    (w0 : ∀ u, 0 ≤ w u) (inside : ∀ u, n ≤ u → w u = 0) (pos : 0 < ∑ u ∈ range n, w u) :
    12 * (σ * ∑ u ∈ range n, w u) * form (entry r) q (answer n f w) =
      cost n y w (sym n f (e 0)) (sym n f (e 1)) (sym n f (e 2)) := by
  have s (x) : σ * q x = y (sym n f x) := by
    by_cases h : x ∈ (range n).image f
    · obtain ⟨h₁,h₂⟩ := sym_kept h
      rw [weight _ h₁,h₂]
    · rw [zero x h,sym_other h,yn,mul_zero]
  have none : ∑ x ∈ ((range n).image f ∪ univ.image e)ᶜ, σ * q x = 0 := sum_eq_zero fun x hx => by
    rw [zero x fun h => mem_compl.mp hx (mem_union_left _ h),mul_zero]
  rw [payoff hr inj weight w0 inside pos rfl rfl rfl,none,zero_mul,add_zero,s,s,s]
  rfl

/-- The certificate for one ballot. The last sum is the rival weight of the
names that are neither retained nor reported. -/
theorem ballot {r : A → ℕ} {e : Fin 3 → A} (hr : Reports r e) (hq : lottery q) (hσ : 0 < σ)
    (ret : Retained n f q y σ) (w0 : ∀ u, 0 ≤ w u) (inside : ∀ u, n ≤ u → w u = 0)
    (pos : 0 < ∑ u ∈ range n, w u)
    (cert : ∀ a b c, Word n a b c →
      7 * cost n y w a b c + d ≤ 24 * (mass n y a b c * ∑ u ∈ range n, w u)) :
    84 * (σ * ∑ u ∈ range n, w u) * form (entry r) q (answer n f w) + d +
      3 * (∑ x ∈ ((range n).image f ∪ univ.image e)ᶜ, σ * q x) * ∑ u ∈ range n, w u ≤
      24 * (σ * ∑ u ∈ range n, w u) := by
  set W := ∑ u ∈ range n, w u with hW
  set K := (range n).image f with hK
  set a := sym n f (e 0) with ha
  set b := sym n f (e 1) with hb
  set c := sym n f (e 2) with hc
  have lt (x) : sym n f x < n ↔ x ∈ K :=
    ⟨fun h => by_contra fun k => h.ne (sym_other k),fun h => (sym_kept h).1⟩
  have word : Word n a b c := word hr.inj
  have fits (x) : Fits n y (sym n f x) (σ * q x) := by
    by_cases h : x ∈ K
    · obtain ⟨h₁,h₂⟩ := sym_kept h
      exact Or.inl ⟨h₁,by rw [ret.weight _ h₁,h₂]⟩
    · exact Or.inr ⟨sym_other h,mul_nonneg hσ.le (hq.1 x),ret.other x h⟩
  have key := ends ret.blank cert word (fits (e 0)) (fits (e 1)) (fits (e 2))
  have pay := payoff hr ret.inj ret.weight w0 inside pos ha hb hc
  -- the total rival weight
  have total : σ = ∑ u ∈ range n, y u + ((if a < n then 0 else σ * q (e 0)) +
      (if b < n then 0 else σ * q (e 1)) + (if c < n then 0 else σ * q (e 2))) +
      ∑ x ∈ (K ∪ univ.image e)ᶜ, σ * q x := by
    have h₁ : ∑ x ∈ K, σ * q x = ∑ u ∈ range n, y u := by
      rw [hK,sum_image fun u hu v hv => ret.inj u (mem_range.mp hu) v (mem_range.mp hv)]
      exact sum_congr rfl fun u hu => (ret.weight u (mem_range.mp hu)).symm
    have h₂ : ∑ x ∈ univ.image e \ K, σ * q x = (if a < n then 0 else σ * q (e 0)) +
        (if b < n then 0 else σ * q (e 1)) + (if c < n then 0 else σ * q (e 2)) := by
      rw [sdiff_eq_filter,sum_filter,sum_image hr.inj.injOn,Fin.sum_univ_three]
      simp only [ha,hb,hc,lt,ite_not]
    calc
      σ = ∑ x, σ * q x := by rw [← mul_sum,hq.2,mul_one]
      _ = _ := by
        rw [← sum_add_sum_compl (K ∪ univ.image e),← union_sdiff_self_eq_union,
          sum_union disjoint_sdiff,h₁,h₂,union_sdiff_self_eq_union]
  have bound : left n w {a,b,c} ≤ W := by
    rw [hW,left]; exact sum_le_sum_of_subset_of_nonneg sdiff_subset fun u _ _ => w0 u
  have z0 : 0 ≤ ∑ x ∈ (K ∪ univ.image e)ᶜ, σ * q x :=
    sum_nonneg fun x _ => mul_nonneg hσ.le (hq.1 x)
  have un := mul_le_mul_of_nonneg_left bound z0
  unfold excess at key
  set Z := ∑ x ∈ (K ∪ univ.image e)ᶜ, σ * q x
  have split := congrArg (· * W) total
  nlinarith [pay,un,key,split]

#print axioms answer_lottery
#print axioms ballot
end FourRanks.Three
