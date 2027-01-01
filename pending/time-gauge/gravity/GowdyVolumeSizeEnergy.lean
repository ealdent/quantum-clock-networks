import GowdyVolumeSizeBlocks
import GowdyVolumeConcentration

/-! # Identifying the intensive energy and displacement of the physical cyclic model -/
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

theorem intensive (N m : ℕ) [NeZero N] [NeZero m] (t : ℝ) :
    VolumeJoined.energy N m δ η hbar t / N =
      μ (regulator N m δ η hbar) (state N m δ η hbar) N t := by
  let A := lattice N m δ η hbar
  let v := state N m δ η hbar
  let w := U (physical A) N 0 t v
  have he : orbit N m δ η hbar t = (w : Space N m) := (physical_U A _ _ _ _).symm
  rw [VolumeJoined.energy,he,ContinuousLinearMap.smul_apply,← Complex.coe_smul,inner_smul_right,
    Complex.re_ofReal_mul]
  change _ = (⟪(w : Space N m),((physical A).C t w : Space N m)⟫_ℂ).re / (N:ℝ)^2
  rw [physical_C A]
  dsimp only [A]
  rw [div_eq_mul_inv,div_eq_mul_inv,← inv_pow]
  ring

theorem energy_continuous (N m : ℕ) [NeZero N] [NeZero m] :
    Continuous (VolumeJoined.energy N m δ η hbar) := by
  have h := (μ_continuous (regulator N m δ η hbar) (state N m δ η hbar) N).mul
    (continuous_const (y := (N:ℝ)))
  refine h.congr fun t => ?_
  rw [← intensive,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne N))]

theorem integrated (N m : ℕ) [NeZero N] [NeZero m] (t : ℝ) :
    (∫ r in (0:ℝ)..t, VolumeJoined.energy N m δ η hbar r / N) = impulse N m δ η hbar t := by
  simp only [intensive,impulse,VolumePhase.action]

#print axioms intensive
#print axioms energy_continuous
#print axioms integrated

end ADM.Gowdy.VolumeSize
