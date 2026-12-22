import ExtendedOrders

/-! Sharp threshold over all finite electorates, for each fixed field
size of at least three. The two choices of utility budget give the same
answer. All ballot menus and nonzero integer counts are quantified. -/
noncomputable section
namespace FourRanks.Core.Insert
open Finset

def Covers (m : ℕ) (kind : (Fin m → ℕ) → Prop) (exactSum : Bool) (b : ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] (rank : V → Fin m → ℕ), (∀ i, kind (rank i)) →
    ∀ k, 0 < volume (V := V) k → ∃ p, lottery p ∧ Bounds rank (shares k) p b exactSum

variable {m s : ℕ} {w b : ℝ} {exactSum : Bool}

theorem project (hm : 3 ≤ m) (hs : 3 ≤ s) (h : Covers m (Prefix s) exactSum b) :
    finiteGuarantee orders b := by
  intro k hk
  obtain ⟨p,hp,bp⟩ := h (Fin 6) (extend m s) (extend_prefix hs) k hk
  exact same_counts b (extend_front hm hs) exactSum k hk hp bp

theorem sharp_prefix (hw : Sharp w) (hm : 3 ≤ m) (hs : 4 ≤ s) :
    Covers m (Prefix s) exactSum b ↔ w ≤ b := by
  have p : 0 < w := by linarith [hw.low]
  constructor
  · intro h
    obtain ⟨z,hz,low⟩ := three_names
    have he : w = z := unique_root p (by linarith [hz.low]) hw.zero hz.zero
    have hb : finiteGuarantee orders (max b 0) := by
      intro k hk
      obtain ⟨a,ha,hu⟩ := project hm (by omega : 3 ≤ s) h k hk
      exact ⟨a,ha,fun i u ok => (hu i u ok).trans (le_max_left _ _)⟩
    have lb := (low _ (le_max_right _ _)).mp hb
    rw [← he] at lb
    exact (le_max_iff.mp lb).resolve_right p.not_ge
  · intro h V _ rank valid k hk
    have : Nonempty (Fin m) := ⟨⟨0,by omega⟩⟩
    obtain ⟨a,ha,hu⟩ := (longer rank hw hs valid).2 k hk
    exact ⟨a,ha,fun i u ok _ => (hu i u ok).trans h⟩

theorem sharp_full (hw : Sharp w) (hm : 3 ≤ m) :
    Covers m Function.Injective exactSum b ↔ w ≤ b := by
  have h : Prefix (max 4 m) = (Function.Injective : (Fin m → ℕ) → Prop) := by
    funext r
    exact propext (full (by rw [Fintype.card_fin]; exact le_max_right _ _))
  rw [← h]
  exact sharp_prefix hw hm (le_max_left _ _)

/-- Full rankings and every prefix of at least four places have exactly
the quintic threshold, even at each fixed number of candidates ≥ 3. -/
theorem sharp_formats : ∃ w, Sharp w ∧ ∀ (m : ℕ), 3 ≤ m → ∀ (exactSum : Bool) (b : ℝ),
    (Covers m Function.Injective exactSum b ↔ w ≤ b) ∧
    ∀ s : ℕ, 4 ≤ s → (Covers m (Prefix s) exactSum b ↔ w ≤ b) := by
  obtain ⟨w,hw⟩ := sharp_exists
  exact ⟨w,hw,fun _ hm _ _ => ⟨sharp_full hw hm,fun _ hs => sharp_prefix hw hm hs⟩⟩

#print axioms project
#print axioms sharp_prefix
#print axioms sharp_full
#print axioms sharp_formats
end FourRanks.Core.Insert
