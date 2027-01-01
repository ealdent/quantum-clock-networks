import GowdyCrossVolumeForm
import GowdyCrossConvex
import GowdyCrossVolume

/-! # Match the geometric speed to the ADM wave term -/
noncomputable section
namespace ADM.Gowdy.Cross.VolumeForm
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Real Canonical
open ArealForm (u)
variable {ε L t : ℝ} {φ ψ γ : Field}

theorem wave_excess (hε : ε^2 = 1) (hL : 0 < L) (ht : 0 < t)
    (φ ψ : Field) (x : ℝ) :
    waveTerm ε L φ ψ t x = L^2 * Convex.excess φ ψ (t,x) := by
  rw [waveTerm,radiation,shiftedQ,shiftedP,M,u,v,Convex.excess_eq,weight]
  dsimp only
  rw [mul_add (2:ℝ) (φ (t,x)) (log L),exp_neg,exp_add,two_mul (log L),exp_add,exp_log hL]
  simp only [mul_pow,hε]
  field_simp
  ring

theorem positive_excess (hε : ε^2 = 1) (hL : 0 < L) (ht : 0 < t)
    (φ ψ : Field) :
    positiveTerm ε L φ ψ t = 2*π*(L^2 * Noether.circle (Convex.excess φ ψ) t) := by
  unfold positiveTerm Noether.circle
  simp_rw [wave_excess hε hL ht]
  rw [intervalIntegral.integral_const_mul]

theorem momentum_ne (hε : ε^2 = 1) (hL : 0 < L) : 4*π*ε*L ≠ 0 := by
  have h : ε ≠ 0 := fun hz => by simp [hz] at hε
  exact mul_ne_zero (mul_ne_zero (by positivity) h) hL.ne'

theorem slope_from_ADM (hε : ε^2 = 1) (hL : 0 < L) (hφ : Smooth2 φ)
    (hψ : Smooth2 ψ) (hγ : Smooth2 γ) (he : Equations φ ψ γ) (τ : ℝ) :
    deriv (Convex.logVolume L φ ψ γ) τ =
      3/4 + positiveTerm ε L φ ψ (exp τ) / (4*π*ε*L)^2 := by
  rw [Convex.slope_eq hL hφ hψ hγ he,positive_excess hε hL (exp_pos _)]
  simp only [mul_pow,hε]
  field_simp
  ring

#print axioms wave_excess
#print axioms positive_excess
#print axioms momentum_ne
#print axioms slope_from_ADM

end ADM.Gowdy.Cross.VolumeForm
