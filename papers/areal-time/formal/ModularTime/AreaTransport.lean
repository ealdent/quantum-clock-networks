import ModularTime.AreaSlab
import ModularTime.AreaTrack

/-! Nearly constant distance to the comparison polynomial. -/
noncomputable section
namespace ModularTime.Gowdy.Moments
open Real Set Filter
open scoped Topology
variable {h z s t a : ℝ} (m : Moments h)

def control (a : ℝ) := 1/a^2 + 1/a^7 + 9/a^6
def change (s t : ℝ) := control (min s t)*|t-s|

theorem control_nonneg (ha : 0 < a) : 0 ≤ control a := by unfold control; positivity
theorem change_nonneg (hs : 0 < s) (ht : 0 < t) : 0 ≤ change s t :=
  mul_nonneg (control_nonneg (lt_min hs ht)) (abs_nonneg _)

theorem drift_bound (ha : 0 < a) (hz : a ≤ z) (hh : h ≤ 1) :
    ‖m.drift z‖ ≤ control a*h*m.track z := by
  have hp := m.hp
  have hz0 := ha.trans_le hz
  have b1 : |(m.dP z+m.dQ z)*m.dR z| ≤ m.track z := by
    unfold track
    apply abs_le.mpr
    constructor <;> nlinarith only [sq_nonneg (m.dP z + m.dR z),sq_nonneg (m.dP z-m.dR z),
      sq_nonneg (m.dQ z + m.dR z),sq_nonneg (m.dQ z-m.dR z),sq_nonneg (h^4),
      sq_nonneg (m.dP z),sq_nonneg (m.dQ z), sq_nonneg (m.dR z)]
  have b2 : |h^4*m.dQ z| ≤ m.track z := by
    unfold track
    apply abs_le.mpr
    constructor <;> nlinarith only [sq_nonneg (h^4 + m.dQ z),sq_nonneg (h^4 - m.dQ z),
      sq_nonneg (m.dP z),sq_nonneg (m.dQ z),sq_nonneg (m.dR z),sq_nonneg (h^4)]
  have b3 : |h^4*m.dR z| ≤ m.track z := by
    unfold track
    apply abs_le.mpr
    constructor <;> nlinarith only [sq_nonneg (h^4 + m.dR z),sq_nonneg (h^4 - m.dR z),
      sq_nonneg (m.dP z),sq_nonneg (m.dQ z),sq_nonneg (m.dR z),sq_nonneg (h^4)]
  have e : m.drift z = -(1/z^2*h)*((m.dP z+m.dQ z)*m.dR z) +
      (27/64*h/z^7*h)*(h^4*m.dQ z) - (1107/128/z^6*h)*(h^4*m.dR z) := by
    unfold drift; ring
  rw [e,Real.norm_eq_abs,control]
  conv_rhs => rw [add_mul,add_mul,add_mul,add_mul]
  refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [abs_mul,abs_neg,abs_of_pos (by positivity)]
    gcongr
  · rw [abs_mul,abs_of_pos (by positivity)]
    have hc : 27/64*h ≤ 1 := by linarith
    gcongr
  · rw [abs_mul,abs_of_pos (by positivity)]
    have hc : (1107:ℝ)/128 ≤ 9 := by norm_num
    gcongr

theorem move (hs : 0 < s) (ht : 0 < t) (hh : h ≤ 1)
    (hsmall : change s t*h ≤ 1/2) :
    |m.track t-m.track s| ≤ 2*change s t*h*m.track s := by
  have lo := lt_min hs ht
  have hp := m.hp
  have hc := control_nonneg lo
  have hv := slab_variation (s:=s) (t:=t)
    (fun z hz => m.track_deriv (lo.trans_le hz.1))
    (fun z _ => (m.track_pos z).le)
    (fun z hz => m.drift_bound lo hz.1 hh) (mul_nonneg hc hp.le)
    (by unfold change at hsmall;linarith only [hsmall])
  exact hv.trans_eq (by unfold change;ring)

end ModularTime.Gowdy.Moments
