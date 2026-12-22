import ThreeFormula

/-! A short exact search for the worst loss with n voters and three candidates.

Let f₀, f₁, f₂ be the numbers of first places of A, B, C. Of these, u ballots
are ABC, v are BAC and w are CAB, so the other three orders have f₀ - u,
f₁ - v and f₂ - w ballots. The loss exceeds N/D only if the polynomial `gain`
is positive. For fixed f it is quadratic in (u,v,w), and completing squares
bounds it on every corner u ≥ u₀, v ≥ v₀, w ≥ w₀. If the bound is positive the
search splits the corner: one variable keeps its value or increases by one. -/
open Finset
namespace FourRanks.Table

/-- D times the cost minus N times the scale, with M = 2nN. -/
def gain (M D f₀ f₁ f₂ u v w : ℤ) : ℤ :=
  let ab := 2*f₀ + w
  let ac := 2*f₀ + v
  let ba := 2*f₁ + f₂ - w
  let bc := 2*f₁ + u
  let ca := 2*f₂ + f₁ - v
  let cb := 2*f₂ + f₀ - u
  D * (ab*bc*ca + ac*ba*cb) -
    M * (bc*ca + ba*cb - bc*cb + (ac*cb + ab*ca - ac*ca) + (ab*bc + ac*ba - ab*ba))

/-- The linear coefficients of `gain` around (u,v,w). -/
def slopeU (M D f₀ f₁ f₂ u v w : ℤ) : ℤ :=
  D * ((2*f₀ + w)*(2*f₂ + f₁ - v) - (2*f₀ + v)*(2*f₁ + f₂ - w)) - M * (2*(u - v + w) - f₀ + f₁ - f₂)
def slopeV (M D f₀ f₁ f₂ u v w : ℤ) : ℤ :=
  D * ((2*f₁ + f₂ - w)*(2*f₂ + f₀ - u) - (2*f₀ + w)*(2*f₁ + u)) + M * (2*(u - v + w) - f₀ + f₁ - f₂)
def slopeW (M D f₀ f₁ f₂ u v w : ℤ) : ℤ :=
  D * ((2*f₁ + u)*(2*f₂ + f₁ - v) - (2*f₀ + v)*(2*f₂ + f₀ - u)) - M * (2*(u - v + w) - f₀ + f₁ - f₂)

/-- An upper bound for 2ax - ex² over the integers x ≥ 0, when e > 0. -/
def peak (a e : ℤ) : ℤ := if a ≤ 0 then 0 else a * a / e

/-- Search all (u',v',w') ≥ (u,v,w). A variable whose flag is false is fixed.
The numbers d, e, f are the coefficients of the negative squares. -/
def search (M D f₀ f₁ f₂ d e f : ℤ) : ℕ → ℤ → ℤ → ℤ → Bool → Bool → Bool → Bool
  | 0, _, _, _, _, _, _ => false
  | k+1, u, v, w, i, j, l =>
    let x := if i then peak (slopeU M D f₀ f₁ f₂ u v w) d else 0
    let y := if j then peak (slopeV M D f₀ f₁ f₂ u v w) e else 0
    let z := if l then peak (slopeW M D f₀ f₁ f₂ u v w) f else 0
    if 2 * gain M D f₀ f₁ f₂ u v w + x + y + z ≤ 0 then true
    else if y ≤ x ∧ z ≤ x then
      i && search M D f₀ f₁ f₂ d e f k u v w false j l && search M D f₀ f₁ f₂ d e f k (u+1) v w i j l
    else if z ≤ y then
      j && search M D f₀ f₁ f₂ d e f k u v w i false l && search M D f₀ f₁ f₂ d e f k u (v+1) w i j l
    else
      l && search M D f₀ f₁ f₂ d e f k u v w i j false && search M D f₀ f₁ f₂ d e f k u v (w+1) i j l

/-- The search for given first places. -/
def start (n N D f₀ f₁ f₂ : ℤ) : Bool :=
  let M := 2*n*N
  let p := max 0 (2*M - D*(2*n - f₂))
  let q := max 0 (D*(2*n - f₁) - 2*M)
  let r := max 0 (2*M - D*(2*n - f₀))
  let d := 2*M - p - q
  let e := 2*M - p - r
  let f := 2*M - q - r
  decide (0 < d ∧ 0 < e ∧ 0 < f) && search M D f₀ f₁ f₂ d e f 100 0 0 0 true true true

/-- The search over all first places with f₀ ≥ f₁ ≥ f₂. -/
def covers (n N D : ℕ) : Bool :=
  (List.range (n/2 + 1)).all fun j => (List.range (j+1)).all fun k =>
    decide (n < 2*j + k) || start n N D (n - j - k : ℕ) j k

/-! ### Soundness -/

theorem gain_shift (M D f₀ f₁ f₂ u v w x y z : ℤ) :
    2 * gain M D f₀ f₁ f₂ (u+x) (v+y) (w+z) = 2 * gain M D f₀ f₁ f₂ u v w +
      2 * slopeU M D f₀ f₁ f₂ u v w * x + 2 * slopeV M D f₀ f₁ f₂ u v w * y + 2 * slopeW M D f₀ f₁ f₂ u v w * z -
      2*M*(x^2 + y^2 + z^2) + 2 * (2*M - D*(2*(f₀+f₁+f₂) - f₂)) * (x*y) +
      2 * (D*(2*(f₀+f₁+f₂) - f₁) - 2*M) * (x*z) + 2 * (2*M - D*(2*(f₀+f₁+f₂) - f₀)) * (y*z) := by
  unfold gain slopeU slopeV slopeW; ring

theorem peak_bound {a e : ℤ} (he : 0 < e) {x : ℤ} (hx : 0 ≤ x) : 2*a*x - e*x^2 ≤ peak a e := by
  unfold peak
  split
  · next h => nlinarith [mul_nonneg hx (neg_nonneg.mpr h),mul_nonneg he.le (sq_nonneg x)]
  · rw [Int.le_ediv_iff_mul_le he]; nlinarith [sq_nonneg (a - e*x)]

theorem pair_bound (k : ℤ) {x y : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 2*k*(x*y) ≤ max 0 k * (x^2 + y^2) := by
  have h₀ := le_max_left 0 k
  have h₁ := mul_le_mul_of_nonneg_right (le_max_right 0 k) (mul_nonneg hx hy)
  nlinarith [mul_nonneg h₀ (sq_nonneg (x - y))]

/-- The numbers d, e, f used by `start`. -/
structure Squares (n M D f₀ f₁ f₂ d e f : ℤ) : Prop where
  sum : f₀ + f₁ + f₂ = n
  d_pos : 0 < d
  e_pos : 0 < e
  f_pos : 0 < f
  d_eq : d = 2*M - max 0 (2*M - D*(2*n - f₂)) - max 0 (D*(2*n - f₁) - 2*M)
  e_eq : e = 2*M - max 0 (2*M - D*(2*n - f₂)) - max 0 (2*M - D*(2*n - f₀))
  f_eq : f = 2*M - max 0 (D*(2*n - f₁) - 2*M) - max 0 (2*M - D*(2*n - f₀))

theorem search_sound {n M D f₀ f₁ f₂ d e f : ℤ} (h : Squares n M D f₀ f₁ f₂ d e f) (k : ℕ) :
    ∀ (u v w : ℤ) (i j l : Bool), search M D f₀ f₁ f₂ d e f k u v w i j l = true →
      ∀ x y z : ℤ, 0 ≤ x → 0 ≤ y → 0 ≤ z → (i = false → x = 0) → (j = false → y = 0) → (l = false → z = 0) →
        gain M D f₀ f₁ f₂ (u+x) (v+y) (w+z) ≤ 0 := by
  induction k with
  | zero => intro _ _ _ _ _ _ h; exact absurd h (by simp [search])
  | succ k ih =>
    intro u v w i j l run x y z hx hy hz fi fj fl
    have bound {b : Bool} {a c t : ℤ} (hc : 0 < c) (ht : 0 ≤ t) (hb : b = false → t = 0) :
        2*a*t - c*t^2 ≤ if b then peak a c else 0 := by
      cases b
      · simp [hb rfl]
      · exact peak_bound hc ht
    have b₁ := bound (a := slopeU M D f₀ f₁ f₂ u v w) h.d_pos hx fi
    have b₂ := bound (a := slopeV M D f₀ f₁ f₂ u v w) h.e_pos hy fj
    have b₃ := bound (a := slopeW M D f₀ f₁ f₂ u v w) h.f_pos hz fl
    rw [search] at run
    generalize (if i then peak (slopeU M D f₀ f₁ f₂ u v w) d else 0) = X at run b₁
    generalize (if j then peak (slopeV M D f₀ f₁ f₂ u v w) e else 0) = Y at run b₂
    generalize (if l then peak (slopeW M D f₀ f₁ f₂ u v w) f else 0) = Z at run b₃
    split at run
    · next le =>
      have e₁ := pair_bound (2*M - D*(2*n - f₂)) hx hy
      have e₂ := pair_bound (D*(2*n - f₁) - 2*M) hx hz
      have e₃ := pair_bound (2*M - D*(2*n - f₀)) hy hz
      have shift := gain_shift M D f₀ f₁ f₂ u v w x y z
      rw [h.sum] at shift
      rw [h.d_eq] at b₁
      rw [h.e_eq] at b₂
      rw [h.f_eq] at b₃
      linarith
    · split at run
      · simp only [Bool.and_eq_true] at run
        obtain ⟨⟨hi,r₀⟩,r₁⟩ := run
        rcases hx.eq_or_lt with rfl|pos
        · exact ih _ _ _ _ _ _ r₀ 0 y z le_rfl hy hz (fun _ => rfl) fj fl
        · have := ih _ _ _ _ _ _ r₁ (x-1) y z (by omega) hy hz (fun e => absurd (hi.symm.trans e) (by simp)) fj fl
          rwa [show u + 1 + (x - 1) = u + x by ring] at this
      · split at run
        · simp only [Bool.and_eq_true] at run
          obtain ⟨⟨hj,r₀⟩,r₁⟩ := run
          rcases hy.eq_or_lt with rfl|pos
          · exact ih _ _ _ _ _ _ r₀ x 0 z hx le_rfl hz fi (fun _ => rfl) fl
          · have := ih _ _ _ _ _ _ r₁ x (y-1) z hx (by omega) hz fi (fun e => absurd (hj.symm.trans e) (by simp)) fl
            rwa [show v + 1 + (y - 1) = v + y by ring] at this
        · simp only [Bool.and_eq_true] at run
          obtain ⟨⟨hl,r₀⟩,r₁⟩ := run
          rcases hz.eq_or_lt with rfl|pos
          · exact ih _ _ _ _ _ _ r₀ x y 0 hx hy le_rfl fi fj (fun _ => rfl)
          · have := ih _ _ _ _ _ _ r₁ x y (z-1) hx hy (by omega) fi fj (fun e => absurd (hl.symm.trans e) (by simp))
            rwa [show w + 1 + (z - 1) = w + z by ring] at this

/-- No choice of u, v, w gives a positive value. -/
def Low (M D f₀ f₁ f₂ : ℤ) : Prop := ∀ u v w : ℤ, 0 ≤ u → u ≤ f₀ → 0 ≤ v → v ≤ f₁ → 0 ≤ w → w ≤ f₂ →
  gain M D f₀ f₁ f₂ u v w ≤ 0

theorem start_sound {n N D f₀ f₁ f₂ : ℤ} (sum : f₀ + f₁ + f₂ = n) (h : start n N D f₀ f₁ f₂ = true) :
    Low (2*n*N) D f₀ f₁ f₂ := by
  intro u v w hu _ hv _ hw _
  unfold start at h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  have := search_sound ⟨sum,h.1.1,h.1.2.1,h.1.2.2,rfl,rfl,rfl⟩ _ _ _ _ _ _ _ h.2 u v w hu hv hw
    (by simp) (by simp) (by simp)
  simpa only [zero_add] using this

/-- Exchanging A and B. -/
theorem Low.swap_ab {M D f₀ f₁ f₂ : ℤ} (h : Low M D f₁ f₀ f₂) : Low M D f₀ f₁ f₂ := by
  intro u v w hu hu' hv hv' hw hw'
  have := h v u (f₂ - w) hv hv' hu hu' (by omega) (by omega)
  refine le_trans (le_of_eq ?_) this
  unfold gain; ring

/-- Exchanging B and C. -/
theorem Low.swap_bc {M D f₀ f₁ f₂ : ℤ} (h : Low M D f₀ f₂ f₁) : Low M D f₀ f₁ f₂ := by
  intro u v w hu hu' hv hv' hw hw'
  have := h (f₀ - u) w v (by omega) (by omega) hw hw' hv hv'
  refine le_trans (le_of_eq ?_) this
  unfold gain; ring

theorem covers_sound {n N D : ℕ} (h : covers n N D = true) {f₀ f₁ f₂ : ℕ} (sum : f₀ + f₁ + f₂ = n) :
    Low (2*n*N) D f₀ f₁ f₂ := by
  have sorted {a b c : ℕ} (sum : a + b + c = n) (h₁ : b ≤ a) (h₂ : c ≤ b) : Low (2*n*N) D a b c := by
    unfold covers at h
    simp only [List.all_eq_true,List.mem_range,Bool.or_eq_true,decide_eq_true_eq] at h
    have := (h b (by omega) c (by omega)).resolve_left (by omega)
    rw [show n - b - c = a by omega] at this
    exact start_sound (by exact_mod_cast sum) this
  rcases le_total f₁ f₀ with a|a <;> rcases le_total f₂ f₁ with b|b <;> rcases le_total f₂ f₀ with c|c
  · exact sorted sum a b
  · exact sorted sum a b
  · exact (sorted (by omega) c b).swap_bc
  · exact (sorted (a := f₂) (b := f₀) (c := f₁) (by omega) c a).swap_ab.swap_bc
  · exact (sorted (by omega) a c).swap_ab
  · exact (sorted (a := f₁) (b := f₂) (c := f₀) (by omega) b c).swap_bc.swap_ab
  · exact (sorted (a := f₂) (b := f₁) (c := f₀) (by omega) b a).swap_ab.swap_bc.swap_ab
  · exact (sorted (a := f₂) (b := f₁) (c := f₀) (by omega) b a).swap_ab.swap_bc.swap_ab

/-- A successful search bounds the worst loss. -/
theorem worst_upper {n N D : ℕ} (hn : 0 < n) (hD : 0 < D) (quarter : D ≤ 4 * N) (h : covers n N D = true) :
    worst (m := 3) Function.Injective n ≤ (N : ℝ) / D := by
  obtain ⟨⟨c,hc,e⟩,_⟩ := worst_counts hn
  have D0 : (0:ℝ) < D := by exact_mod_cast hD
  have q : (1:ℝ)/4 ≤ N / D := by
    rw [le_div_iff₀ D0]
    have : (D:ℝ) ≤ 4 * N := by exact_mod_cast quarter
    linarith
  rw [← e]
  by_contra! big
  subst hc
  obtain ⟨_,pos,eq⟩ := formula_eq hn (q.trans_lt big)
  have low := covers_sound h (f₀ := c 0 + c 3) (f₁ := c 1 + c 4) (f₂ := c 2 + c 5)
    (by simp [voters3,Fin.sum_univ_succ]; ring) (c 3) (c 4) (c 5) (by positivity) (by push_cast; omega)
    (by positivity) (by push_cast; omega) (by positivity) (by push_cast; omega)
  have form : gain (2 * voters3 c * N) D (c 0 + c 3 : ℕ) (c 1 + c 4 : ℕ) (c 2 + c 5 : ℕ) (c 3) (c 4) (c 5) =
      D * cost3 c - N * scale3 c := by
    simp only [gain,cost3,scale3,rival,tally,Core.vec]
    simp
    ring
  rw [form] at low
  have low : (D * cost3 c : ℝ) ≤ N * scale3 c := by exact_mod_cast sub_nonpos.mp low
  have pos : (0:ℝ) < scale3 c := by exact_mod_cast pos
  rw [eq,lt_div_iff₀ pos] at big
  have : N / D * (scale3 c : ℝ) = N * scale3 c / D := by ring
  rw [this,div_lt_iff₀ D0] at big
  linarith

#print axioms worst_upper
end FourRanks.Table
