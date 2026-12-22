import Hull
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FunProp

/-! A direct algebraic alternative to the discriminant argument.
Substitution of U makes both quartic values vanish modulo the quintic.
The polynomial quotients are witnesses, checked here by ring identities. -/
noncomputable section
namespace FourRanks.Core

def g (w : ℝ) := 5*w^5 + 42*w^4 + 5348*w^3 + 93960*w^2 - 1728*w - 6912

theorem unique_root {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : g x = 0) (k : g y = 0) :
    x = y := by
  let c := 6912 + x*y*(93960 + 5348*(x+y) + 42*(x^2+x*y+y^2) +
    5*(x^3+x^2*y+x*y^2+y^3))
  have hc : 0 < c := by unfold c; positivity
  have e : (x-y)*c = g x*y-g y*x := by unfold c g; ring
  rw [h,k,zero_mul,zero_mul,sub_zero] at e
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right hc.ne')

structure Sharp (w : ℝ) : Prop where
  zero : g w = 0
  low : 27830159364469009 / 10^17 ≤ w
  high : w ≤ 27830159364469010 / 10^17

theorem sharp_exists : ∃ w, Sharp w := by
  have hc : Continuous g := by unfold g; fun_prop
  obtain ⟨w, hw, hz⟩ := intermediate_value_Icc
    (show (27830159364469009:ℝ) / 10^17 ≤ 27830159364469010 / 10^17 by norm_num)
    hc.continuousOn (show (0:ℝ) ∈ Set.Icc _ _ from
      ⟨by norm_num [g], by norm_num [g]⟩)
  exact ⟨w,hz,hw.1,hw.2⟩

def H (w u : ℝ) := 8*u^4+4*(w+2)*u^3+(w^2+28*w-24)*u^2+
  (6*w^2+28*w-8)*u+9*w^2-60*w+16

def slope (w u : ℝ) := 32*u^3+12*(w+2)*u^2+2*(w^2+28*w-24)*u+6*w^2+28*w-8

def U (w : ℝ) : ℝ :=
  (130115 * w ^ 4 + 944226 * w ^ 3 + 142625888 * w ^ 2 + 2205896736 * w - 619210656) / 717842016

set_option maxHeartbeats 2000000 in
theorem tangent {w : ℝ} (hw : Sharp w) : H w (U w) = 0 ∧ slope w (U w) = 0 := by
  constructor
  · calc
      _ = g w * ((57324392361205980125 * w ^ 11 +
          1182454866734430741150 * w ^ 10 +
          198211218435784044978360 * w ^ 9 +
          5598098657448420775455648 * w ^ 8 +
          259203355179463811546876544 * w ^ 7 +
          8130543701871149552078044992 * w ^ 6 +
          172173175439202120487372878848 * w ^ 5 +
          3945240458582795295074178788352 * w ^ 4 +
          55625593451134483373156929732608 * w ^ 3 +
          273941061710336519830473994518528 * w ^ 2 - 131778191735859494807925844082688 * w - 20828133474870274710865465835520) / 33191395379627439969307271228424192) := by
            unfold H U g; ring
      _ = 0 := by rw [hw.zero, zero_mul]
  · calc
      _ = g w * ((440567131854175 * w ^ 7 +
          5890634639298240 * w ^ 6 +
          997677820762734728 * w ^ 5 +
          21554244516291257940 * w ^ 4 +
          639646709306480395888 * w ^ 3 +
          16636618842027475259520 * w ^ 2 +
          124238010302422994036736 * w - 51381523696493730244608) / 11559436003961712924208128) := by
            unfold slope U g; ring
      _ = 0 := by rw [hw.zero, zero_mul]

theorem U_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : U x ≤ U y := by
  unfold U
  linarith only [h, pow_le_pow_left₀ hx h 2, pow_le_pow_left₀ hx h 3, pow_le_pow_left₀ hx h 4]

theorem u_region {w : ℝ} (hw : Sharp w) : 8/1000 ≤ U w ∧ U w ≤ 81/10000 := by
  constructor
  · exact le_trans (by norm_num [U]) (U_mono (by norm_num) hw.low)
  · exact le_trans (U_mono (by linarith [hw.low]) hw.high) (by norm_num [U])

#print axioms unique_root
#print axioms sharp_exists
#print axioms tangent
#print axioms u_region
end FourRanks.Core
