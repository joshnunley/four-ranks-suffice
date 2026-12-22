import PlaceCost
import Mathlib.Data.List.GetD

/-! A fast evaluator for the certificate, and the proof that a successful run
establishes Certified. The proof is checked by Lean, so a reader who accepts
the statement of Certified need not study the evaluator.

The losses at all vertices are computed together, as the digits of one natural
number in base 2^64. Lean's kernel multiplies such numbers quickly. -/
open Finset
namespace FourRanks.Three

/-! ### Evaluator -/

def get {α : Type} (d : α) : List α → ℕ → α
  | [], _ => d
  | x :: _, 0 => x
  | _ :: l, i + 1 => get d l i

def total : List ℕ → ℕ
  | [] => 0
  | x :: l => Nat.add x (total l)

/-- Sum of u (T - z) over two parallel lists. -/
def tail (T : ℕ) : List ℕ → List ℕ → ℕ
  | [], _ => 0
  | u :: U, [] => Nat.add (Nat.mul u T) (tail T U [])
  | u :: U, z :: Z => Nat.add (Nat.mul u (Nat.sub T z)) (tail T U Z)

def base : ℕ := 0x10000000000000000

/-- The number whose digits are the weights of name u at the vertices. -/
def pack (u : ℕ) : List (List ℕ) → ℕ
  | [] => 0
  | v :: Q => Nat.add (get 0 v u) (Nat.mul base (pack u Q))

def digit (x i : ℕ) : ℕ := Nat.mod (Nat.div x (Nat.pow base i)) base

/-- Replace the entries at a, b and c by zero. The list starts at position i. -/
def clear (a b c : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | i, y :: Y => cond (or (Nat.beq i a) (or (Nat.beq i b) (Nat.beq i c))) 0 y ::
      clear a b c (Nat.succ i) Y

/-- The cost for packed rival weights Y. The list U is Y without a, b and c. -/
def packedCost (Y U : List ℕ) (a b c : ℕ) (z : List ℕ) : ℕ :=
  let R := Nat.sub (total z) (get 0 z a)
  let S := Nat.sub R (get 0 z b)
  let T := Nat.sub S (get 0 z c)
  Nat.add (Nat.add (Nat.add (Nat.mul 12 (Nat.mul (get 0 Y a) R)) (Nat.mul 6 (Nat.mul (get 0 Y b) S)))
    (Nat.mul 4 (Nat.mul (get 0 Y c) T))) (Nat.mul 3 (tail T U z))

/-- Mass at a vertex v. -/
def vertexMass (n a b c : ℕ) (v : List ℕ) : ℕ :=
  let h := get 0 v n
  Nat.add (total (v.take n)) (Nat.add (Nat.add (cond (Nat.beq a n) h 0) (cond (Nat.beq b n) h 0))
    (cond (Nat.beq c n) h 0))

/-- All triples of vertices i, i+d, i+d+e for one ballot. -/
def ballotTest (H : Hull) (Y : List ℕ) (Z : List (List ℕ)) (extremal : Bool) (a b c : ℕ) : Bool :=
  let m := H.vertex.length
  let U := clear a b c 0 (Y.take H.names)
  let L := H.weight.map (·.map (packedCost Y U a b c))
  let N := H.vertex.map (vertexMass H.names a b c)
  let loss := fun x y e => digit (get 0 (get [] L y) e) x
  let mass := fun x y e => Nat.mul (get 0 N x) (get 0 (get [] Z y) e)
  let r := fun i => cond (and extremal (Nat.beq i 0)) 0 1
  (List.range m).all fun i => (List.range (Nat.sub m i)).all fun d =>
    let j := Nat.add i d
    (List.range (Nat.sub m j)).all fun e =>
      let k := Nat.add j e
      Nat.ble (Nat.add (Nat.mul 7 (Nat.add (Nat.add (loss i j e) (loss j i (Nat.add d e))) (loss k i d)))
          (bonus r i j k))
        (Nat.mul 24 (Nat.add (Nat.add (mass i j e) (mass j i (Nat.add d e))) (mass k i d)))

/-- Conditions that do not depend on the ballot: list lengths, positive
weights, and room for every loss in one digit. -/
def shapeTest (H : Hull) : Bool :=
  let n := H.names
  H.vertex.all (fun v => and (Nat.ble v.length (n + 1)) (Nat.blt 0 (total (v.take n)))) &&
  H.weight.all (·.all fun z => Nat.ble z.length n) &&
  (List.range H.vertex.length).all (fun i => Nat.blt 0 (total (get [] (get [] H.weight i) 0))) &&
  H.weight.all (·.all fun z => H.vertex.all fun v => Nat.blt (Nat.mul 25 (Nat.mul (total v) (total z))) base)

/-- The ballots whose first reported name is a. -/
def firstTest (H : Hull) (extremal : Bool) (a : ℕ) : Bool :=
  let n := H.names
  let Y := (List.range (n + 1)).map fun u => pack u H.vertex
  let Z := H.weight.map (·.map total)
  (List.range (n + 2)).all fun b => (List.range (n + 2)).all fun c =>
    or (or (and (Nat.blt a n) (or (Nat.beq a b) (Nat.beq a c))) (and (Nat.blt b n) (Nat.beq b c)))
      (ballotTest H Y Z extremal a b c)

def run (H : Hull) (extremal : Bool) : Bool :=
  shapeTest H && (List.range (H.names + 2)).all (firstTest H extremal)

/-! ### Soundness -/

theorem get_eq {α : Type} (d : α) (l : List α) (i : ℕ) : get d l i = l.getD i d := by
  induction l generalizing i with
  | nil => simp [get]
  | cons x l ih => cases i with
    | zero => rfl
    | succ i => simpa [get] using ih i

theorem total_eq (l : List ℕ) {n : ℕ} (h : l.length ≤ n) : total l = ∑ u ∈ range n, l.getD u 0 := by
  induction l generalizing n with
  | nil => simp [total]
  | cons x l ih =>
    obtain ⟨n,rfl⟩ : ∃ k, n = k + 1 := ⟨n-1,by simp at h; omega⟩
    rw [sum_range_succ']
    simp only [total,List.getD_cons_succ,List.getD_cons_zero,ih (by simpa using h),Nat.add_eq]
    omega

theorem total_take (l : List ℕ) (n : ℕ) : total (l.take n) = ∑ u ∈ range n, l.getD u 0 := by
  rw [total_eq _ (List.length_take_le _ _)]
  refine sum_congr rfl fun u hu => ?_
  simp [List.getD_eq_getElem?_getD,mem_range.mp hu]

theorem tail_eq (T : ℕ) (U Z : List ℕ) :
    tail T U Z = ∑ u ∈ range U.length, U.getD u 0 * (T - Z.getD u 0) := by
  induction U generalizing Z with
  | nil => simp [tail]
  | cons u U ih =>
    rw [List.length_cons,sum_range_succ']
    cases Z with
    | nil => simp [tail,ih,add_comm]
    | cons z Z => simp [tail,ih,add_comm]

theorem beq_eq (i j : ℕ) : Nat.beq i j = decide (i = j) := by
  rw [Bool.eq_iff_iff,Nat.beq_eq,decide_eq_true_eq]

theorem clear_eq (a b c i : ℕ) (Y : List ℕ) (u : ℕ) :
    (clear a b c i Y).getD u 0 = if i + u ∈ ({a,b,c} : Finset ℕ) then 0 else Y.getD u 0 := by
  induction Y generalizing i u with
  | nil => simp [clear]
  | cons y Y ih =>
    cases u with
    | zero =>
      simp only [clear,beq_eq,List.getD_cons_zero,add_zero,mem_insert,mem_singleton,
        ← Bool.decide_or,Bool.cond_decide]
    | succ u =>
      simp only [clear,List.getD_cons_succ,ih]
      rw [Nat.succ_add_eq_add_succ]

theorem clear_length (a b c i : ℕ) (Y : List ℕ) : (clear a b c i Y).length = Y.length := by
  induction Y generalizing i with
  | nil => rfl
  | cons y Y ih => simp [clear,ih]

theorem left_sub {n : ℕ} {w : ℕ → ℕ} (hw : ∀ u, n ≤ u → w u = 0) {S : Finset ℕ} {a : ℕ}
    (ha : a < n → a ∉ S) : left n w (insert a S) = left n w S - w a := by
  rw [← left_insert hw ha,Nat.add_sub_cancel_left]

theorem packedCost_eq {n a b c : ℕ} (h : Word n a b c) (Y z : List ℕ) (hY : n ≤ Y.length)
    (hz : z.length ≤ n) : packedCost Y (clear a b c 0 (Y.take n)) a b c z =
      cost n (fun u => Y.getD u 0) (fun u => z.getD u 0) a b c := by
  have w0 : ∀ u, n ≤ u → z.getD u 0 = 0 := fun u hu => List.getD_eq_default _ _ (hz.trans hu)
  have h1 : left n (fun u => z.getD u 0) {a} = total z - z.getD a 0 := by
    rw [← insert_empty_eq,left_sub w0 (by simp),total_eq z hz]; simp [left]
  have h2 : left n (fun u => z.getD u 0) {a,b} = total z - z.getD a 0 - z.getD b 0 := by
    rw [pair_comm,left_sub w0 fun hb => ?_,h1]
    simp only [mem_singleton]
    exact fun e => (h.2.1 (e ▸ hb)).1 e.symm
  have h3 : left n (fun u => z.getD u 0) {a,b,c} =
      total z - z.getD a 0 - z.getD b 0 - z.getD c 0 := by
    have e : ({a,b,c} : Finset ℕ) = insert c {a,b} := by ext; simp; tauto
    rw [e,left_sub w0 fun hc => ?_,h2]
    simp only [mem_insert,mem_singleton,not_or]
    exact ⟨fun e => (h.2.1 (e ▸ hc)).2 e.symm,fun e => h.2.2 (e ▸ hc) e.symm⟩
  have h4 : ∑ u ∈ range n \ {a,b,c}, Y.getD u 0 * left n (fun u => z.getD u 0) {a,b,c,u} =
      tail (total z - z.getD a 0 - z.getD b 0 - z.getD c 0) (clear a b c 0 (Y.take n)) z := by
    rw [tail_eq,clear_length,List.length_take,min_eq_left hY,sdiff_eq_filter,sum_filter]
    refine sum_congr rfl fun u hu => ?_
    rw [clear_eq,zero_add]
    by_cases hm : u ∈ ({a,b,c} : Finset ℕ)
    · simp [hm]
    · have e : ({a,b,c,u} : Finset ℕ) = insert u {a,b,c} := by ext; simp; tauto
      rw [if_pos hm,if_neg hm,e,left_sub w0 fun _ => hm,h3]
      simp [List.getD_eq_getElem?_getD,mem_range.mp hu]
  simp only [packedCost,cost,get_eq,h1,h2,h3,h4]
  rfl

theorem vertexMass_eq (n a b c : ℕ) (v : List ℕ) :
    vertexMass n a b c v = mass n (fun u => v.getD u 0) a b c := by
  simp only [vertexMass,mass,total_take,get_eq,beq_eq,Bool.cond_decide,Nat.add_eq]

theorem pack_eq (u : ℕ) (Q : List (List ℕ)) :
    pack u Q = ∑ i ∈ range Q.length, base ^ i * (Q.getD i []).getD u 0 := by
  induction Q with
  | nil => simp [pack]
  | cons v Q ih =>
    rw [List.length_cons,sum_range_succ']
    simp only [pack,ih,get_eq,Nat.add_eq,Nat.mul_eq,mul_sum,List.getD_cons_succ,
      List.getD_cons_zero,pow_zero,one_mul,pow_succ]
    rw [add_comm]
    congr 1
    exact sum_congr rfl fun _ _ => by ring

theorem digit_eq {m : ℕ} {x : ℕ → ℕ} (h : ∀ i < m, x i < base) {i : ℕ} (hi : i < m) :
    digit (∑ j ∈ range m, base ^ j * x j) i = x i := by
  have b0 : 0 < base := by decide
  induction m generalizing x i with
  | zero => omega
  | succ m ih =>
    have e : ∑ j ∈ range (m+1), base ^ j * x j =
        x 0 + base * ∑ j ∈ range m, base ^ j * x (j+1) := by
      rw [sum_range_succ',mul_sum,add_comm]
      simp only [pow_zero,one_mul]
      congr 1
      exact sum_congr rfl fun _ _ => by ring
    have h0 := h 0 (Nat.succ_pos m)
    rw [e]
    cases i with
    | zero =>
      show (_ / base ^ 0) % base = _
      rw [pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h0]
    | succ i =>
      rw [← ih (x := fun j => x (j+1)) (fun j hj => h _ (by omega)) (by omega : i < m)]
      show (_ / base ^ (i+1)) % base = (_ / base ^ i) % base
      rw [pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ b0,
        Nat.div_eq_of_lt h0,zero_add]

variable {H : Hull}

theorem getD_mem {α : Type} (l : List α) (i : ℕ) (d : α) : l.getD i d ∈ l ∨ l.getD i d = d := by
  rcases lt_or_ge i l.length with h|h
  · exact Or.inl (by rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h)
  · exact Or.inr (List.getD_eq_default _ _ h)

theorem map_getD {β : Type} (f : List ℕ → β) (W : List (List (List ℕ))) (y e : ℕ) (d : β)
    (hf : f [] = d) :
    get d (get [] (W.map (·.map f)) y) e = f ((W.getD y []).getD e []) := by
  rw [get_eq,get_eq,← hf,← List.getD_map (f := f)]
  exact congrArg (List.getD · e (f [])) (List.getD_map (f := (List.map f)) (l := W) (d := []) (n := y))

theorem win_eq (j e u : ℕ) : H.win j (j+e) u = ((H.weight.getD j []).getD e []).getD u 0 := by
  simp [Hull.win]

/-- What shapeTest checks. -/
structure Shape (H : Hull) : Prop where
  short : ∀ i, (H.vertex.getD i []).length ≤ H.names + 1
  narrow : ∀ j e, ((H.weight.getD j []).getD e []).length ≤ H.names
  rivals : ∀ i < H.size, 0 < ∑ u ∈ range H.names, H.rival i u
  wins : ∀ i < H.size, 0 < ∑ u ∈ range H.names, H.win i i u
  room : ∀ i j e, 25 * ((∑ u ∈ range (H.names+1), H.rival i u) *
    ∑ u ∈ range H.names, H.win j (j+e) u) < base

theorem shape (h : shapeTest H = true) : Shape H := by
  simp only [shapeTest,Bool.and_eq_true,List.all_eq_true,Nat.ble_eq,Nat.blt_eq,List.mem_range] at h
  obtain ⟨⟨⟨hv,hz⟩,hw⟩,hb⟩ := h
  have short (i) : (H.vertex.getD i []).length ≤ H.names + 1 := by
    rcases getD_mem H.vertex i [] with h|h
    · exact (hv _ h).1
    · rw [h]; exact Nat.zero_le _
  have mem (j e) : ((H.weight.getD j []).getD e []) = [] ∨
      ∃ R ∈ H.weight, ((H.weight.getD j []).getD e []) ∈ R := by
    rcases getD_mem H.weight j [] with h|h
    · exact (getD_mem _ e []).symm.imp_right fun k => ⟨_,h,k⟩
    · exact Or.inl (by rw [h]; rfl)
  have narrow (j e) : ((H.weight.getD j []).getD e []).length ≤ H.names := by
    rcases mem j e with h|⟨R,hR,h⟩
    · rw [h]; exact Nat.zero_le _
    · exact hz _ hR _ h
  refine ⟨short,narrow,fun i hi => ?_,fun i hi => ?_,fun i j e => ?_⟩
  · have : H.vertex.getD i [] ∈ H.vertex := by
      rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
    simpa only [total_take,Hull.rival] using (hv _ this).2
  · have := hw i hi
    rw [get_eq,get_eq,total_eq _ (narrow i 0)] at this
    simpa [Hull.win] using this
  · simp only [win_eq,Hull.rival]
    rw [← total_eq _ (short i),← total_eq _ (narrow j e)]
    rcases mem j e with h|⟨R,hR,h⟩
    · rw [h]; exact (by decide : 0 < base)
    rcases getD_mem H.vertex i [] with k|k
    · exact hb _ hR _ h _ k
    · rw [k]; simp [total,base]

/-- The packed columns of the vertex table. -/
def columns (H : Hull) : List ℕ := (List.range (H.names + 1)).map fun u => pack u H.vertex

theorem columns_eq (s : Shape H) (u : ℕ) :
    (columns H).getD u 0 = ∑ i ∈ range H.size, base ^ i * H.rival i u := by
  rcases lt_or_ge u (H.names+1) with h|h
  · rw [columns,List.getD_eq_getElem _ _ (by simpa using h)]
    simp [pack_eq,Hull.rival,Hull.size]
  · rw [List.getD_eq_default _ _ (by simpa [columns] using h)]
    refine (sum_eq_zero fun i _ => ?_).symm
    rw [Hull.rival,List.getD_eq_default _ _ ((s.short i).trans h),mul_zero]

theorem loss_digit (s : Shape H) {a b c : ℕ} (h : Word H.names a b c) {i : ℕ} (hi : i < H.size)
    (j e : ℕ) : digit (get 0 (get [] (H.weight.map (·.map (packedCost (columns H)
        (clear a b c 0 ((columns H).take H.names)) a b c))) j) e) i =
      cost H.names (H.rival i) (H.win j (j+e)) a b c := by
  have long : H.names ≤ (columns H).length := by simp [columns]
  rw [map_getD]
  · rw [packedCost_eq h _ _ long (s.narrow j e)]
    simp only [columns_eq s,cost_rival,← win_eq]
    refine digit_eq (fun x _ => ?_) hi
    refine (cost_le le_rfl ?_ h.1).trans_lt (s.room x j e)
    rw [Hull.rival,List.getD_eq_default _ _ (s.short x)]
  · rw [packedCost_eq h _ _ long (Nat.zero_le _)]
    simp [cost,left]

theorem ballot_sound (s : Shape H) {extremal : Bool} {a b c : ℕ} (h : Word H.names a b c)
    (t : ballotTest H (columns H) (H.weight.map (·.map total)) extremal a b c = true)
    {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) (hk : k < H.size) :
    let L := fun x y z => cost H.names (H.rival x) (H.win y z) a b c
    let M := fun x y z => mass H.names (H.rival x) a b c * ∑ u ∈ range H.names, H.win y z u
    7 * (L i j k + L j i k + L k i j) + bonus (off extremal) i j k ≤
      24 * (M i j k + M j i k + M k i j) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hij
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le hjk
  have hr : (fun i => cond (and extremal (Nat.beq i 0)) 0 1) = off extremal := by
    funext i; cases extremal <;> simp [off,beq_eq]
  have hN {x} (hx : x < H.size) : get 0 (H.vertex.map (vertexMass H.names a b c)) x =
      mass H.names (H.rival x) a b c := by
    have hx' : x < (H.vertex.map (vertexMass H.names a b c)).length := by
      rw [List.length_map]; exact hx
    rw [get_eq,List.getD_eq_getElem _ _ hx',List.getElem_map,vertexMass_eq]
    simp only [mass,Hull.rival,List.getD_eq_getElem _ _ hx]
    rfl
  have hZ (y e) : get 0 (get [] (H.weight.map (·.map total)) y) e =
      ∑ u ∈ range H.names, H.win y (y+e) u := by
    rw [map_getD total _ _ _ 0 rfl,total_eq _ (s.narrow y e)]
    simp only [win_eq]
  have size : H.vertex.length = H.size := rfl
  simp only [ballotTest,hr,List.all_eq_true,List.mem_range,Nat.ble_eq,Nat.add_eq,Nat.mul_eq,
    Nat.sub_eq,size] at t
  have := t i (by omega) d (by omega) e (by omega)
  rw [loss_digit s h (by omega),loss_digit s h (by omega),loss_digit s h (by omega),
    hN (by omega),hN (by omega),hN hk,hZ,hZ,hZ] at this
  simpa only [← add_assoc] using this

/-- A successful run proves the certificate. -/
theorem certified {extremal : Bool} (h : run H extremal = true) : Certified H extremal := by
  simp only [run,Bool.and_eq_true,List.all_eq_true,List.mem_range] at h
  obtain ⟨hs,ht⟩ := h
  have s := shape hs
  refine ⟨s.rivals,s.wins,fun i => ?_,fun j k u hu => ?_,fun a b c hw i j k hij hjk hk => ?_⟩
  · rw [Hull.rival,List.getD_eq_default _ _ (s.short i)]
  · exact List.getD_eq_default _ _ ((s.narrow _ _).trans hu)
  refine ballot_sound s hw ?_ hij hjk hk
  have := ht a hw.1.1
  simp only [firstTest,List.all_eq_true,List.mem_range] at this
  have := this b hw.1.2.1 c hw.1.2.2
  simp only [Bool.or_eq_true,Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq] at this
  rcases this with (⟨ha,h⟩|⟨hb,h⟩)|h
  · exact absurd h (not_or.mpr (hw.2.1 ha))
  · exact absurd h (hw.2.2 hb)
  · exact h

#print axioms certified
end FourRanks.Three
