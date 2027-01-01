import GowdyVolumeSizeEnergy
import GowdyVolumeJoinedComparison

/-! # Intensive energy after the canonical field shift -/
noncomputable section
namespace ADM.Gowdy.VolumeSize
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open VolumeJoined VolumeSeam
variable {N M : ℕ} [NeZero N] [NeZero M]

open VolumeGraph VolumeProp VolumePhase VolumeTrial VolumeRotor VolumeConcentration
open scoped InnerProductSpace
variable {m : ℕ} [NeZero m] (δ η hbar : ℝ)

theorem movingIntensive (N m : ℕ) [NeZero N] [NeZero m] (t : ℝ) :
    movingEnergy N m δ η hbar t / N =
      μ (VolumeMoving.physical (lattice N m δ η hbar)) (state N m δ η hbar) N t := by
  let A := lattice N m δ η hbar
  let v := state N m δ η hbar
  let w := U (VolumeMoving.physical A) N 0 t v
  have he : movingOrbit N m δ η hbar t = (w : Space N m) := (VolumeMoving.physical_U A _ _ _ _).symm
  rw [movingEnergy,he,ContinuousLinearMap.smul_apply,← Complex.coe_smul,inner_smul_right,
    Complex.re_ofReal_mul]
  change _ = (⟪(w : Space N m),((VolumeMoving.physical A).C t w : Space N m)⟫_ℂ).re / (N:ℝ)^2
  rw [VolumeMoving.physical_C A]
  dsimp only [A]
  rw [div_eq_mul_inv,div_eq_mul_inv,← inv_pow]
  ring

theorem movingEnergy_continuous (N m : ℕ) [NeZero N] [NeZero m] :
    Continuous (movingEnergy N m δ η hbar) := by
  have h := (μ_continuous (VolumeMoving.physical (lattice N m δ η hbar)) (state N m δ η hbar) N).mul
    (continuous_const (y := (N:ℝ)))
  refine h.congr fun t => ?_
  rw [← movingIntensive,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne N))]

def movingImpulse (N m : ℕ) [NeZero N] [NeZero m] (δ η hbar : ℝ) :=
  VolumePhase.action (VolumeMoving.physical (lattice N m δ η hbar)) (state N m δ η hbar) N

theorem movingIntegrated (N m : ℕ) [NeZero N] [NeZero m] (t : ℝ) :
    (∫ r in (0:ℝ)..t, movingEnergy N m δ η hbar r / N) = movingImpulse N m δ η hbar t := by
  simp only [movingIntensive,movingImpulse,VolumePhase.action]

#print axioms movingIntensive
#print axioms movingEnergy_continuous
#print axioms movingImpulse
#print axioms movingIntegrated

end ADM.Gowdy.VolumeSize
