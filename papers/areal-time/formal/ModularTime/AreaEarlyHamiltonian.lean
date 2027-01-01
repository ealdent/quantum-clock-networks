import ModularTime.AreaEarlyFuture

/-! Evolution of instantaneous excitation in the transported ground. -/
noncomputable section
namespace ModularTime.Gowdy.Early
open Real Filter Topology Cov
set_option maxHeartbeats 1200000

def oscillatorSum (x : ℝ) := momPower x+q 1 x*posPower x
def density (x : ℝ) := x*rate 1 x/2 * transported.excess x
def surface (x : ℝ) := x*density x

variable {x : ℝ}

theorem density_nonneg (hx : 0 < x) : 0 ≤ density x :=
  mul_nonneg (div_nonneg (mul_pos hx (rate_pos _ _)).le (by norm_num))
    (transported.nonnegative hx)

theorem density_eq (x : ℝ) : density x = x/2*(oscillatorSum x-2*rate 1 x) := by
  change x*rate 1 x/2*(rate 1 x*posPower x+momPower x/rate 1 x-2) = _
  unfold oscillatorSum
  rw [← rate_sq]
  have hp := rate_pos 1 x
  field_simp
  ring

theorem rate_width (x : ℝ) : rate 1 x = width (1/(2*x)) := by
  unfold rate q width
  congr 1
  ring

theorem oscillatorSum_deriv (hx : 0 < x) :
    HasDerivAt oscillatorSum (-posPower x/(2*x^3)) x := by
  convert (momentum_deriv hx).add ((q_deriv 1 hx).mul (position_deriv hx)) using 1
  ring

theorem density_deriv (hx : 0 < x) :
    HasDerivAt density ((density x-mismatch x/4)/x) x := by
  have hd := ((hasDerivAt_id' x).div_const 2).mul
    ((oscillatorSum_deriv hx).sub ((rate_deriv 1 hx).const_mul 2))
  rw [funext density_eq]
  convert hd using 1
  simp only [Pi.sub_apply,mismatch,atten,← rate_width,posPower]
  have hp := rate_pos 1 x
  field_simp
  ring

theorem surface_deriv (hx : 0 < x) :
    HasDerivAt surface (2*density x-mismatch x/4) x := by
  convert (hasDerivAt_id' x).mul (density_deriv hx) using 1
  field_simp
  ring

theorem surface_expansion (hx : 0 < x) : surface x =
    x^2*posPower x+posPower x/4+(x*rawSlope x-x*response (log x))/2-x^2*rate 1 x := by
  rw [surface,density_eq,oscillatorSum,momPower,q]
  field_simp
  ring

end ModularTime.Gowdy.Early
