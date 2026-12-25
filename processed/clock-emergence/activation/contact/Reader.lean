import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace ClockReader

/-- Twelve times the Rayleigh numerator, for coordinates center, left, right. -/
def form (x y z : ℝ) := 4*(x^2+y^2+z^2)+4*x*(y+z)+2*y*z

/-- d = (1 + √33)/2, so 4 + d is the top eigenvalue of 12 R.
    The second square also rules out the antisymmetric mode. -/
theorem split (x y z d : ℝ) (eq : d^2 = d+8) :
    2*d*((4+d)*(x^2+y^2+z^2) - form x y z) =
    2*(d*x-2*(y+z))^2 + d*(1+d)*(y-z)^2 := by
  unfold form
  have h := congrArg (fun a => a * (y+z)^2) eq
  dsimp only at h
  linarith only [h]

theorem ceiling (x y z d : ℝ) (eq : d^2 = d+8) (pos : 0 < d) :
    form x y z ≤ (4+d)*(x^2+y^2+z^2) := by
  have g : 0 ≤ d*(1+d)*(y-z)^2 :=
    mul_nonneg (mul_nonneg pos.le (by linarith)) (sq_nonneg _)
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (show 0 < 2*d by linarith)
  rw [split _ _ _ _ eq]
  linarith only [g, sq_nonneg (d*x-2*(y+z))]

theorem attained (d : ℝ) (eq : d^2 = d+8) (pos : 0 < d) :
    form 4 d d = (4+d)*(4^2+d^2+d^2) := by
  have t := split 4 d d d eq
  have h : d * 4 - 2*(d+d) = 0 := by ring
  rw [h, sub_self d, zero_pow (by decide : 2 ≠ 0), mul_zero, mul_zero, add_zero] at t
  exact (sub_eq_zero.mp ((mul_eq_zero.mp t).resolve_left (by linarith))).symm

/-- Good and wrong amplitudes need not be orthogonal after recombination. -/
theorem approximate (leak good wrong bound penalty : ℝ)
    (nn : 0 ≤ leak) (g : bound ≤ good) (w : wrong ≤ penalty)
    (triangle : good ≤ leak + wrong) :
    (max 0 (bound-penalty))^2 ≤ leak^2 := by
  have h : max 0 (bound-penalty) ≤ leak := max_le nn (by linarith)
  exact pow_le_pow_left₀ (le_max_left _ _) h 2

/-- An isometry cannot give two nonorthogonal undisturbed
    rays different unit tags (real part of the tag inner product). -/
theorem tags (c overlap sqdist : ℝ) (nz : c ≠ 0) (fix : c*overlap = c)
    (dist : sqdist = 2-2*overlap) : sqdist = 0 := by
  have t : overlap = 1 := mul_left_cancel₀ nz (fix.trans (mul_one c).symm)
  linarith

#print axioms split
#print axioms ceiling
#print axioms attained
#print axioms approximate
#print axioms tags
end ClockReader
