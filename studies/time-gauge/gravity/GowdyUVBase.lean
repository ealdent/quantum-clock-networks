import GowdyMode
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Rescaled coordinates on exact polarized Gowdy modes

The physical canonical coordinates are (q,p) with p = t q′. The scaled
pair is (y,π) = (√t q, (p+q/2)/√t). For frequency k > 0 use the
dimensionless plane (y,v) with v = π/k. Both q and p are taken from the
actual fundamental solutions of the logarithmic-time wave equation.
-/

noncomputable section
namespace ADM.Gowdy.UV
open Real Set
set_option maxHeartbeats 740000

variable {k t s : ℝ}

def y (f : Mode k) (t : ℝ) := √t * f.q t
def momentum (f : Mode k) (t : ℝ) := (f.p t + f.q t / 2) / √t
def v (f : Mode k) (t : ℝ) := momentum f t / k

theorem canonical (f g : Mode k) (ht : 0 < t) :
    y f t * momentum g t - momentum f t * y g t = f.q t * g.p t - f.p t * g.q t := by
  unfold y momentum
  field_simp
  ring

theorem y_deriv (f : Mode k) (ht : 0 < t) : HasDerivAt (y f) (momentum f t) t := by
  convert (Real.hasDerivAt_sqrt ht.ne').mul (f.dq ht) using 1
  unfold momentum
  field_simp
  rw [Real.sq_sqrt ht.le]
  ring

theorem momentum_deriv (f : Mode k) (ht : 0 < t) :
    HasDerivAt (momentum f) (-(k^2 + 1/(4*t^2)) * y f t) t := by
  convert ((f.dp ht).add ((f.dq ht).div_const 2)).div
    (Real.hasDerivAt_sqrt ht.ne') (Real.sqrt_pos.2 ht).ne' using 1
  simp only [y, Pi.add_apply]
  field_simp
  ring_nf
  rw [show (√t)^4 = t^2 from (show (√t)^4 = ((√t)^2)^2 by ring).trans
    (by rw [Real.sq_sqrt ht.le]), Real.sq_sqrt ht.le]
  ring

theorem y_deriv_k (f : Mode k) (hk : 0 < k) (ht : 0 < t) :
    HasDerivAt (y f) (k * v f t) t := by
  rw [v, mul_div_cancel₀ _ hk.ne']
  exact y_deriv f ht

theorem v_deriv (f : Mode k) (hk : 0 < k) (ht : 0 < t) :
    HasDerivAt (v f) (-k * y f t - y f t / (4*k*t^2)) t := by
  convert (momentum_deriv f ht).div_const k using 1
  field_simp
  ring

/-- Exact solution with the given unscaled canonical data at arbitrary s > 0. -/
def start (k s a b : ℝ) : Mode k :=
  mode k (a * (mode k 0 1).p s - b * (mode k 0 1).q s)
    (b * (mode k 1 0).q s - a * (mode k 1 0).p s)

theorem start_data (k a b : ℝ) (hs : 0 < s) :
    (start k s a b).q s = a ∧ (start k s a b).p s = b := by
  rw [((start k s a b).transfer hs).1, ((start k s a b).transfer hs).2]
  simp only [start, mode_q_one, mode_p_one]
  constructor
  · linear_combination a * mode_det k hs
  · linear_combination b * mode_det k hs

/-- The solution with (y,v) = (a,b) at the reference time. -/
def launch (k s a b : ℝ) : Mode k := start k s (a/√s) (k*b*√s - a/(2*√s))

theorem launch_data (hk : 0 < k) (hs : 0 < s) (a b : ℝ) :
    y (launch k s a b) s = a ∧ v (launch k s a b) s = b := by
  unfold y v momentum launch
  rw [(start_data k _ _ hs).1, (start_data k _ _ hs).2]
  constructor <;> field_simp
  ring

theorem area_preserved (f g : Mode k) (hs : 0 < s) (ht : 0 < t) :
    y f t * v g t - v f t * y g t = y f s * v g s - v f s * y g s := by
  have e := (canonical f g ht).trans (((f.wronskian g ht).trans (f.wronskian g hs).symm).trans
    (canonical f g hs).symm)
  unfold v
  linear_combination e / k

#print axioms canonical
#print axioms y_deriv
#print axioms momentum_deriv
#print axioms y_deriv_k
#print axioms v_deriv
#print axioms start_data
#print axioms launch_data
#print axioms area_preserved

end ADM.Gowdy.UV
