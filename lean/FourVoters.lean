import EarlyBounds
import EarlyOutsiders
import FourVoterCheck
import Lift
import SmallRounding
import Mathlib.Data.Fin.Tuple.Sort

/-! Four voters with full rankings lose at most 3/11, for every number of
candidates. A larger loss would leave at most four names in the first two
places of the ballots, and the finite check covers four names. -/
open Finset
noncomputable section
namespace FourRanks.FourVoters
open Core.Insert (pos pos_one pos_lt pos_eq)
open Solve (lift lift_lottery lift_row place_exists)
variable {m : ℕ} {rank : Fin 4 → Fin m → ℕ}

/-! ### Four names -/

/-- Sorting a strict ballot on four names. -/
theorem sorted (s : Fin 4 → ℕ) (inj : Function.Injective s) :
    ∃ o : Equiv.Perm (Fin 4), StrictMono (s ∘ o) :=
  ⟨Tuple.sort s,(Tuple.monotone_sort s).strictMono_of_injective (inj.comp (Tuple.sort s).injective)⟩

theorem sorted_entry {s : Fin 4 → ℕ} {o : Equiv.Perm (Fin 4)} (h : StrictMono (s ∘ o)) (j k : Fin 4) :
    entry s (o j) (o k) = if k ≤ j then 0 else 1 / ((j.val : ℝ) + 1) := by
  have lt (x y : Fin 4) : s (o x) < s (o y) ↔ x < y := h.lt_iff_lt
  have eq : top s (o j) = (Iic j).map o.toEmbedding := by
    ext x
    obtain ⟨y,rfl⟩ := o.surjective x
    rw [mem_top,lt,o.injective.eq_iff,← Equiv.coe_toEmbedding,mem_map',mem_Iic]
    exact le_iff_eq_or_lt.symm
  have card : (top s (o j)).card = j.val + 1 := by rw [eq,card_map,Fin.card_Iic]
  have mem : o k ∈ top s (o j) ↔ k ≤ j := by
    rw [mem_top,lt,o.injective.eq_iff]; exact le_iff_eq_or_lt.symm
  simp only [entry,mem,card]
  push_cast; rfl

theorem gain_eq {s : Fin 4 → ℕ} {o : Equiv.Perm (Fin 4)} (h : StrictMono (s ∘ o)) (w : Fin 4 → ℕ) (a : Fin 4) :
    ∑ b, (w b : ℝ) * entry s a b = gain o w a / 6 := by
  obtain ⟨j,rfl⟩ := o.surjective a
  rw [← Equiv.sum_comp o]
  simp only [sorted_entry h,Fin.sum_univ_four,gain,o.injective.eq_iff]
  fin_cases j <;> simp <;> ring

theorem total_sum (w : Fin 4 → ℕ) : ∑ a, (w a : ℝ) = total w := by
  rw [Fin.sum_univ_four,total]; push_cast; rfl

/-- If four names fill the first two places, the loss is at most 3/11. -/
theorem four_names (hm : 2 ≤ m) (inj : ∀ i, Function.Injective (rank i)) {N : Finset (Fin m)} (hN : N.card = 4)
    (two : ∀ i x, pos (rank i) x ≤ 2 → x ∈ N) : loss rank (equal 4) ≤ 3/11 := by
  have : Nonempty (Fin m) := ⟨⟨0,by omega⟩⟩
  -- label the names in the order of the first ballot
  obtain ⟨e₀,he₀⟩ : ∃ e₀ : Fin 4 ↪ Fin m, univ.map e₀ = N := by
    have eq := N.equivFinOfCardEq hN
    refine ⟨eq.symm.toEmbedding.trans (Function.Embedding.subtype _),?_⟩
    ext x
    simp only [mem_map,mem_univ,true_and,Function.Embedding.trans_apply,Equiv.coe_toEmbedding,
      Function.Embedding.subtype_apply]
    exact ⟨fun ⟨a,h⟩ => h ▸ (eq.symm a).2,fun h => ⟨eq ⟨x,h⟩,by simp⟩⟩
  obtain ⟨σ,hσ⟩ := sorted (rank 0 ∘ e₀) ((inj 0).comp e₀.injective)
  let e : Fin 4 ↪ Fin m := σ.toEmbedding.trans e₀
  have he : univ.map e = N := by
    rw [← he₀,← map_map,map_univ_equiv]
  choose o' ho' using fun i => sorted (rank i ∘ e) ((inj i).comp e.injective)
  -- the first ballot is already in order
  obtain ⟨o,ho,first⟩ : ∃ o : Fin 4 → Equiv.Perm (Fin 4),
      (∀ i, StrictMono (rank i ∘ e ∘ o i)) ∧ o 0 = Equiv.refl _ := by
    refine ⟨fun i => if i = 0 then Equiv.refl _ else o' i,fun i => ?_,if_pos rfl⟩
    by_cases h : i = 0
    · subst h; simp only [if_true]; exact hσ
    · simp only [if_neg h]; exact ho' i
  obtain ⟨w,rows,out,some⟩ := all_checked (o 1).injective (o 2).injective (o 3).injective
  have tp : (0:ℝ) < total w := by exact_mod_cast some
  have hp : lottery fun a => (w a : ℝ) / total w :=
    ⟨fun a => by positivity,by rw [← sum_div,total_sum,div_self tp.ne']⟩
  -- a bound for the four ballots together, from bounds for the single ballots
  have join (x : Fin m) (f : Fin 4 → ℕ) (each : ∀ i, ∑ a, (w a : ℝ) * entry (rank i) x (e a) ≤ f i / 6)
      (h : 11 * (f 0 + f 1 + f 2 + f 3) ≤ 72 * total w) :
      row (matrix rank (equal 4)) x (lift e fun a => (w a : ℝ) / total w) ≤ 3/11 := by
    rw [row_average']
    have h : (11 * (f 0 + f 1 + f 2 + f 3) : ℝ) ≤ 72 * total w := by exact_mod_cast h
    have e (i) : row (entry (rank i)) x (lift e fun a => (w a : ℝ) / total w) ≤ f i / 6 / total w := by
      rw [lift_row]
      refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (each i) tp.le)
      rw [sum_div]; exact sum_congr rfl fun a _ => by ring
    have := sum_le_sum fun i (_ : i ∈ univ) => mul_le_mul_of_nonneg_left (e i) (show (0:ℝ) ≤ 1/4 by norm_num)
    have eq (i) : equal 4 i = 1/4 := by unfold equal; norm_num
    simp only [eq]
    refine this.trans ?_
    rw [Fin.sum_univ_four]
    have : 1/4 * ((f 0:ℝ) / 6 / total w) + 1/4 * ((f 1:ℝ) / 6 / total w) + 1/4 * ((f 2:ℝ) / 6 / total w) +
        1/4 * ((f 3:ℝ) / 6 / total w) = (f 0 + f 1 + f 2 + f 3) / 24 / total w := by ring
    rw [this,div_le_iff₀ tp]; linarith
  rw [loss_value (equal_lottery (by norm_num))]
  refine value_le (lift_lottery (e := e) hp) fun x => ?_
  by_cases hx : x ∈ univ.map e
  · obtain ⟨a,_,rfl⟩ := mem_map.mp hx
    refine join _ (fun i => gain (o i) w a) (fun i => ?_) (by simpa [first] using rows a)
    rw [← gain_eq (s := rank i ∘ e) (ho i) w a]
    exact sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (entry_restrict e (rank i) a b) (Nat.cast_nonneg _)
  · refine join x (fun i => miss (o i) w) (fun i => ?_) (by simpa [first] using out)
    -- the first two names of the ballot are among the four and above x
    obtain ⟨y,hy⟩ := place_exists (inj i) (k := 1) le_rfl (by omega)
    obtain ⟨z,hz⟩ := place_exists (inj i) (k := 2) (by norm_num) hm
    have far : 3 ≤ pos (rank i) x := by
      by_contra! n; exact hx (he ▸ two i x (by omega))
    obtain ⟨a,_,rfl⟩ := mem_map.mp (he ▸ two i y (by omega) : y ∈ univ.map e)
    obtain ⟨b,_,rfl⟩ := mem_map.mp (he ▸ two i z (by omega) : z ∈ univ.map e)
    obtain ⟨j,rfl⟩ := (o i).surjective a
    obtain ⟨k,rfl⟩ := (o i).surjective b
    have mono (u v : Fin 4) (h : u ≤ v) : rank i (e (o i u)) ≤ rank i (e (o i v)) := (ho i).monotone h
    have jk : j < k := (ho i).lt_iff_lt.mp
      (show rank i (e (o i j)) < rank i (e (o i k)) from pos_lt.mp (by omega))
    have kx : rank i (e (o i k)) < rank i x := pos_lt.mp (by omega)
    have zero (u : Fin 4) (h : u ≤ k) : entry (rank i) x (e (o i u)) = 0 :=
      Solve.entry_above (Or.inr (pos_lt.mpr ((mono u k h).trans_lt kx)))
    have third (u : Fin 4) : entry (rank i) x (e (o i u)) ≤ 1/3 :=
      (Solve.entry_pos _ _ _).trans (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast far))
    rw [← Equiv.sum_comp (o i),Fin.sum_univ_four,zero 0 (Fin.zero_le _),zero 1 (by omega)]
    have h₂ := mul_le_mul_of_nonneg_left (third 2) (Nat.cast_nonneg (α := ℝ) (w (o i 2)))
    have h₃ := mul_le_mul_of_nonneg_left (third 3) (Nat.cast_nonneg (α := ℝ) (w (o i 3)))
    unfold miss; push_cast; linarith

/-! ### At most four names in the first two places -/

theorem few_names (hm : 3 ≤ m) (inj : ∀ i, Function.Injective (rank i)) (big : 3/11 < loss rank (equal 4)) :
    ∃ N : Finset (Fin m), N.card ≤ 4 ∧ ∀ i x, pos (rank i) x ≤ 2 → x ∈ N := by
  have : Nonempty (Fin m) := ⟨⟨0,by omega⟩⟩
  have hv : lottery (equal 4) := equal_lottery (by norm_num)
  obtain ⟨_,q,_,hq,_,ge⟩ := saddle (matrix rank (equal 4))
  rw [← loss_value hv] at ge
  obtain ⟨t,⟨ht,hp⟩,_⟩ := scale_exists hq
  let pay (i : Fin 4) : ℝ := form (entry (rank i)) q (cut q t)
  have avg : loss rank (equal 4) ≤ ∑ i, equal 4 i * pay i :=
    (le_form hp ge).trans_eq form_average
  have sum : 12/11 < ∑ i, pay i := by
    have e : ∑ i, equal 4 i * pay i = 1/4 * ∑ i, pay i := by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by unfold equal; norm_num
    rw [e] at avg; linarith
  obtain ⟨i₀,_,h₀⟩ := Solve.some_term hv avg
  have count := Early.active_count (inj i₀) hq ht hp (big.trans_le h₀)
  have three : 3 ≤ (active q t).card := by omega
  -- one or two small payoffs contradict the average
  have one {M b : ℝ} (all : ∀ i, pay i ≤ M) (i) (hi : pay i ≤ b) (h : b + 3 * M ≤ 12/11) : False := by
    have := sum_erase_eq_sub (f := pay) (mem_univ i)
    have up := sum_le_card_nsmul (univ.erase i) pay M fun j _ => all j
    rw [card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,nsmul_eq_mul] at up
    norm_num at up; linarith
  have pair {M b : ℝ} (all : ∀ i, pay i ≤ M) {i j : Fin 4} (ne : i ≠ j) (hi : pay i ≤ b) (hj : pay j ≤ b)
      (h : 2 * b + 2 * M ≤ 12/11) : False := by
    have e₁ := sum_erase_eq_sub (f := pay) (mem_univ i)
    have mem : j ∈ univ.erase i := mem_erase.mpr ⟨ne.symm,mem_univ j⟩
    have e₂ := sum_erase_eq_sub (f := pay) mem
    have up := sum_le_card_nsmul ((univ.erase i).erase j) pay M fun j _ => all j
    rw [card_erase_of_mem mem,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,nsmul_eq_mul] at up
    norm_num at up; linarith
  have all (i) : pay i ≤ 1661/5950 := Early.any_ballot (inj i) hq ht hp three
  have zero {x} (hx : x ∉ active q t) : cut q t x = 0 :=
    le_antisymm (not_lt.mp fun h => hx (mem_filter.mpr ⟨mem_univ _,h⟩)) (hp.1 x)
  have early (i) {x} (hx : x ∉ active q t) (h : pos (rank i) x ≤ 2) :
      pos (rank i) x = 2 ∧ pay i ≤ 10833/40700 := by
    have p := pos_one (rank i) x
    rcases (by omega : pos (rank i) x = 1 ∨ pos (rank i) x = 2) with h|h
    · exact (one all i (Early.first_out (inj i) hq ht hp three (zero hx) h) (by norm_num)).elim
    · obtain ⟨y,hy⟩ := place_exists (inj i) (k := 1) le_rfl (by omega)
      exact ⟨h,Early.second_out (inj i) hq ht hp three (zero hx) h hy⟩
  rcases count with c|c
  · by_cases none : ∀ i x, pos (rank i) x ≤ 2 → x ∈ active q t
    · exact ⟨_,by omega,none⟩
    push Not at none
    obtain ⟨i,x,h,hx⟩ := none
    obtain ⟨hx2,small⟩ := early i hx h
    refine ⟨insert x (active q t),(card_insert_le _ _).trans (by omega),fun j y hy => ?_⟩
    by_contra n
    rw [mem_insert,not_or] at n
    obtain ⟨hy2,small'⟩ := early j n.2 hy
    by_cases e : i = j
    · subst e; exact n.1 (inj i (pos_eq.mp (hy2.trans hx2.symm)))
    · exact pair all e small small' (by norm_num)
  · refine ⟨_,c.le,fun i x h => ?_⟩
    by_contra hx
    exact one (fun i => Early.four_active (inj i) hq ht hp c.ge) i (early i hx h).2 (by norm_num)

/-- The worst loss with four voters is 3/11 for every field of three or more. -/
theorem four_voters (hm : 3 ≤ m) : worst (m := m) Function.Injective 4 = 3/11 := by
  apply le_antisymm
  · refine (worst_mono (m' := m + 1) (by omega) (by omega) (by norm_num)).trans ?_
    refine worst_le (by norm_num) ⟨Fin.val,Fin.val_injective⟩ fun rank inj => ?_
    by_contra! big
    obtain ⟨N,size,two⟩ := few_names (by omega) inj big
    obtain ⟨N',sub,card⟩ := exists_superset_card_eq size (by rw [Fintype.card_fin]; omega)
    exact absurd (four_names (by omega) inj card fun i x h => sub (two i x h)) (not_le.mpr big)
  · refine le_trans ?_ (worst_mono (by norm_num) hm (by norm_num))
    exact four_lower

#print axioms four_names
#print axioms few_names
#print axioms four_voters
end FourRanks.FourVoters
