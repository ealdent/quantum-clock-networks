import GowdyVolumeUVSum
import GowdyVolumeUVScaleQuantum

/-! # The time-dependent momentum shear and its oscillator spinor -/
noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Product (Op Vacuum Space cutoff)
open VolumeUVProduct (Admissible implement implement_tendsto)
open Weyl (phase phase_add phase_norm phase_zero phase_cont)
open scoped InnerProductSpace ComplexConjugate

def shearRate (w b : ℝ) : ℝ := Real.exp (-b) / w

def kick (g : ℝ) (x : ℂ × ℂ) : ℂ × ℂ :=
  (x.1 - Complex.I * (g:ℂ)/2 * (x.1+x.2), x.2 + Complex.I * (g:ℂ)/2 * (x.1+x.2))

theorem shearRate_omega (k b : ℝ) (n : ℕ) :
    shearRate (omega k n) b = k * (Real.exp (-b) / (8*Real.pi*((n:ℝ)+1))) := by
  rw [shearRate,omega,div_div_eq_mul_div,mul_comm k]
  ring

theorem shearRate_mul {w : ℝ} (hw : w ≠ 0) (b : ℝ) :
    shearRate w b * (w * Real.exp b) = 1 := by
  rw [shearRate,Real.exp_neg]
  field_simp

theorem shearRate_deriv (w b : ℝ) :
    HasDerivAt (shearRate w) (-shearRate w b) b := by
  refine (((hasDerivAt_id' b).neg.exp).div_const w).congr_deriv ?_
  simp only [Pi.neg_apply,shearRate]
  ring

theorem shearRate_theta (w a b : ℝ) :
    shearRate w a - shearRate w b = 4 * theta w a b := by
  unfold shearRate theta
  ring

#print axioms shearRate
#print axioms kick
#print axioms shearRate_omega
#print axioms shearRate_mul
#print axioms shearRate_deriv
#print axioms shearRate_theta

end ADM.Gowdy.VolumeUV
