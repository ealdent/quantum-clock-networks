import TorusMotionIdentityAverage
import TorusMotionIdentityDenom
import TorusMotionIdentityVector

/-! # Exact wave Hamiltonian above any moving homogeneous state in the chart

The trace factor is positive throughout the atlas ball. Neither neutrality
nor the vanishing of the homogeneous momentum is imposed. -/
noncomputable section
namespace ADM.Quantum.Motion
open Filter Set
open scoped Topology ContDiff
open TorusSpace Wheeler
open LatticeLift (kin)
open TorusAtlas (Atlas Ball Coord frame)
open Real (exp)
variable {s c t : ℝ} {u : Atlas s c} {d : TorusAtlas.State} {z : Q}
  {X A B P : Tensor R}
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 560000

/-- Explicit solution for the spherical part of the mean momentum. -/
theorem meanP_eq (hd : Ball s u.t d) :
    meanP u d = (alpha c d.1 * waveTerms u d - avg (pair (waveQ d) (waveP u d))) /
      denom u d := by
  rw [← trace_balance hd,mul_div_cancel_left₀ _ (denom_pos hd).ne']

theorem theta_denom (hd : Ball s u.t d) : theta u d * denom u d = 3 :=
  div_mul_cancel₀ _ (denom_pos hd).ne'

/-- Remove the reciprocal clock factor before estimating the mixed error.
The remaining coefficient visibly vanishes with the homogeneous momentum. -/
theorem theta_coupling (hd : Ball s u.t d) :
    (1-theta u d) / alpha c d.1 = -(2/3) * theta u d *
      avg (kappa (u.core (low d)) (u.P (low d)) delta) := by
  apply (div_eq_iff (alpha_ne_zero u.branch d.1)).mpr
  have h := theta_denom hd
  unfold denom at h
  linear_combination -(1/3) * h

theorem excess_waveTerms (hd : Ball s u.t d) :
    excess u d = exp d.1 * (theta u d * waveTerms u d +
      (1-theta u d) / alpha c d.1 * avg (pair (waveQ d) (waveP u d))) := by
  rw [excess_rescaled hd,theta_coupling hd]
  apply congrArg (exp d.1 * ·)
  have h := congrArg (theta u d * ·) (reduced_balance hd)
  dsimp only at h
  rw [← mul_assoc,theta_denom hd] at h
  linear_combination (1/3) * h

/-- Exact expansion at all states in the atlas. The comparison state has
the same scale and both homogeneous shear coordinates of the full input. -/
theorem excess_identity (hd : Ball s u.t d) :
    let z := u.core d
    let z₀ := u.core (low d)
    let P := u.P (low d)
    let X := waveQ d
    let B := waveP u d
    excess u d = exp d.1 * (theta u d *
      (avg (kappa z₀ B B) - EinsteinVertex.action z + avg (diffK z z₀ B B)
        + 2 * avg (diffK z z₀ P B) + avg (restK z z₀ X P)) +
      (1-theta u d) / alpha c d.1 * avg (pair X B)) :=
  excess_waveTerms hd

/-- A convenient alternative entirely in terms of the background kinetic
coefficients and the first-gradient curvature expression. -/
theorem excess_factored (hd : Ball s u.t d) :
    let z := u.core d
    let z₀ := u.core (low d)
    let P := u.P (low d)
    let X := waveQ d
    let B := waveP u d
    excess u d = exp d.1 * theta u d *
      (avg (kappa z₀ B B) - TorusStaticCurv.coeff z X + avg (diffK z z₀ B B)
        + 2 * avg (diffK z z₀ P B) + avg (restK z z₀ X P)
        - 2/3 * avg (kappa z₀ P delta) * avg (pair X B)) := by
  dsimp only
  rw [excess_identity hd,theta_coupling hd,curvature_wave hd]
  ring

#print axioms meanP_eq
#print axioms theta_denom
#print axioms theta_coupling
#print axioms excess_waveTerms
#print axioms excess_identity
#print axioms excess_factored
end ADM.Quantum.Motion
