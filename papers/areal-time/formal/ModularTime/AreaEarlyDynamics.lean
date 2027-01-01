import ModularTime.AreaEarlyConservation
import ModularTime.AreaLocal

/-! Build an actual solution of the reduced covariance equations. The
independent variable x is the product of frequency and area. -/
noncomputable section
namespace ModularTime.Gowdy.Early
open Real Filter Topology Cov
set_option maxHeartbeats 1400000

def posPower (x : ℝ) := power (log x)
def crossPower (x : ℝ) := posPower x/(2*x)-response (log x)
def momPower (x : ℝ) := q 1 x*posPower x+(rawSlope x-response (log x))/x

variable {x : ℝ}

theorem normalised (hx : 0 < x) :
    posPower x*momPower x-(crossPower x)^2 = 1 := by
  have h := invariant_one (log x)
  rw [invariant,exp_log hx] at h
  unfold momPower crossPower posPower q
  linear_combination h

theorem position_deriv (hx : 0 < x) : HasDerivAt posPower (2*crossPower x) x := by
  have h := (power_deriv (log x)).comp x (hasDerivAt_log hx.ne')
  rw [exp_log hx] at h
  convert h using 1
  unfold crossPower posPower
  field_simp

theorem response_at (hx : 0 < x) :
    HasDerivAt (fun t => response (log t)) (-rawSlope x/x) x := by
  have h := (response_deriv (log x)).comp x (hasDerivAt_log hx.ne')
  rw [exp_log hx,← div_eq_mul_inv] at h
  exact h

theorem slope_at (hx : 0 < x) :
    HasDerivAt rawSlope (-2*(posPower x-2*x*response (log x))) x := by
  have h := (slope_deriv (log x)).comp x (hasDerivAt_log hx.ne')
  rw [exp_log hx] at h
  convert h.congr_of_eventuallyEq (f₁:=rawSlope) (by
    filter_upwards [lt_mem_nhds hx] with y hy
    simp only [Function.comp_apply,exp_log hy]) using 1
  unfold posPower
  field_simp

theorem cross_deriv_at (hx : 0 < x) :
    HasDerivAt crossPower (momPower x-q 1 x*posPower x) x := by
  convert ((position_deriv hx).div ((hasDerivAt_id' x).const_mul 2) (by positivity)).sub
    (response_at hx) using 1
  unfold momPower crossPower
  field_simp
  ring

theorem momentum_deriv (hx : 0 < x) :
    HasDerivAt momPower (-2*q 1 x*crossPower x) x := by
  convert ((q_deriv 1 hx).mul (position_deriv hx)).add
    (((slope_at hx).sub (response_at hx)).div (hasDerivAt_id' x) hx.ne') using 1
  simp only [Pi.sub_apply,crossPower,q]
  field_simp
  ring

def transported : Moments 1 where
  P := posPower
  R := crossPower
  Q := momPower
  hp := one_pos
  pos _ _ := power_pos _
  heis _ hx := by linarith only [normalised hx]
  dp _ hx := by rw [div_one];exact position_deriv hx
  dr _ hx := by rw [div_one];exact cross_deriv_at hx
  dq _ hx := by rw [div_one];exact momentum_deriv hx

theorem transported_ground (hx : 0 < x) : (WKB.moment transported x).ground :=
  ⟨power_pos _,normalised hx⟩

end ModularTime.Gowdy.Early
