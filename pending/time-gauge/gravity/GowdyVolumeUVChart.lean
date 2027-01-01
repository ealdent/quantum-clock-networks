import GowdyVolumeUVChartADM
import GowdyVolumeUVChartPair

/-! # The logarithmic vacuum terms of the sheared chart

For each sine-cosine pair the sum of the squared-position vacuum
coefficients equals one. Its coefficient in the momentum shear's
scale displacement is alpha/2, while the extra Hamiltonian term
carries k*alpha/4. The latter integrates to the signed phase theta.
All equalities below hold at finite cutoff and for oriented intervals. -/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Scale
open Real Back Cross.VolumeMovingForm
open scoped Interval
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 920000
set_option maxRecDepth 3000


def vacuumEnergy (k : ℝ) (J : ℕ) (b : ℝ) : ℝ :=
  ∑ n ∈ Finset.range J, (pairHamiltonian k n b (embed ground.val) (0,0)).re

def vacuumShift (J : ℕ) (b : ℝ) : ℝ :=
  ∑ n ∈ Finset.range J, alpha (n+1) b / 2 * (positionPair (embed ground.val) (0,0)).re

theorem vacuumEnergy_eq (k : ℝ) (J : ℕ) (b : ℝ) :
    vacuumEnergy k J b = k * (exp (-b)/(32*π) * «partial» J) := by
  unfold vacuumEnergy «partial»
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [vacuum_pair, Complex.ofReal_re, correction_eq, g, alpha, Nat.cast_succ]
  simp only [div_eq_mul_inv, mul_inv]
  ring

theorem vacuumShift_eq (J : ℕ) (b : ℝ) :
    vacuumShift J b = exp (-b)/(16*π) * «partial» J := by
  unfold vacuumShift «partial»
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [positionPair_vacuum, Complex.one_re, alpha, Nat.cast_succ]
  simp only [div_eq_mul_inv, mul_inv]
  ring

theorem vacuumEnergy_delta (k a b : ℝ) (J : ℕ) :
    vacuumEnergy k J a - vacuumEnergy k J b = k * (delta a b * «partial» J) := by
  rw [vacuumEnergy_eq, vacuumEnergy_eq, delta]
  ring

theorem vacuumShift_delta (a b : ℝ) (J : ℕ) :
    vacuumShift J a - vacuumShift J b = 2 * (delta a b * «partial» J) := by
  rw [vacuumShift_eq, vacuumShift_eq, delta]
  ring

theorem vacuum_pair_integral (k a b : ℝ) (n : ℕ) :
    (∫ t in a..b, (pairHamiltonian k n t (embed ground.val) (0,0)).re) =
      theta (omega k n) a b := by
  simp only [vacuum_pair, Complex.ofReal_re]
  have h : Continuous (correction k n) := by unfold correction; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => theta_rate k a t n) (h.intervalIntegrable a b)]
  simp [theta]

theorem vacuumEnergy_integral (k a b : ℝ) (J : ℕ) :
    (∫ t in a..b, vacuumEnergy k J t) = k * (delta a b * «partial» J) := by
  rw [← vacuumEnergy_delta]
  unfold vacuumEnergy
  rw [intervalIntegral.integral_finset_sum, ← Finset.sum_sub_distrib]
  · apply Finset.sum_congr rfl
    intro n _
    rw [vacuum_pair_integral, vacuum_pair, vacuum_pair, Complex.ofReal_re,
      Complex.ofReal_re, correction_eq, correction_eq, g_omega, g_omega,
      ← sub_div, shearRate_theta]
    ring
  · intro n _
    simp only [vacuum_pair, Complex.ofReal_re]
    exact (show Continuous (correction k n) by unfold correction; fun_prop).intervalIntegrable _ _

/-- The difference of the two endpoint shift terms minus the integrated
vacuum energy has precisely the harmonic coefficient of the original
phase correction. -/
theorem endpoint_balance (k a b : ℝ) (J : ℕ) :
    k * (vacuumShift J a - vacuumShift J b) - (∫ t in a..b, vacuumEnergy k J t) =
      k * (delta a b * «partial» J) := by
  rw [vacuumShift_delta, vacuumEnergy_integral]
  ring

#print axioms vacuumEnergy
#print axioms vacuumShift
#print axioms vacuumEnergy_eq
#print axioms vacuumShift_eq
#print axioms vacuumEnergy_delta
#print axioms vacuumShift_delta
#print axioms vacuum_pair_integral
#print axioms vacuumEnergy_integral
#print axioms endpoint_balance

end ADM.Gowdy.VolumeUV.Scale
