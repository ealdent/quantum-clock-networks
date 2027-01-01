import GowdyVolumeJoinedMovingCell
import GowdyVolumeJoinedMovingBase

/-! # Additive extensive energy in moving coordinates -/

noncomputable section
namespace ADM.Gowdy.VolumeJoined
open VolumeRotor VolumeTrial VolumeSeam VolumeJoin VolumeProp
open VolumeGraph (P C model)
open scoped InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000

variable {N M m : ℕ} [NeZero N] [NeZero M] [NeZero m]
  (e : (ZMod N ⊕ ZMod M) ≃ ZMod (N+M))
  (δ η hbar : ℝ)
local notation "A" => lattice (N+M) m δ η hbar
local notation "B" => lattice N m δ η hbar
local notation "D" => lattice M m δ η hbar
local notation "G" => generators (N+M) m δ η hbar
local notation "L" => generators N m δ η hbar
local notation "R" => generators M m δ η hbar

theorem movingJoined_deriv (t : ℝ) : HasDerivAt (movingJoined (m := m) e δ η hbar)
    ((-Complex.I) • movingTotal G (next e) t (movingJoined e δ η hbar t)) t := by
  unfold movingJoined
  rw [movingTotal_tensor,← VolumeMoving.model_ham,← VolumeMoving.model_ham]
  exact tensor_derivative e (movingOrbit_deriv N m δ η hbar t) (movingOrbit_deriv M m δ η hbar t)

theorem movingJoined_energy (t : ℝ) :
    (⟪movingJoined e δ η hbar t,movingTotal G (next e) t (movingJoined e δ η hbar t)⟫_ℂ).re =
      movingEnergy N m δ η hbar t + movingEnergy M m δ η hbar t :=
  tensor_expectation e (movingOrbit_norm N m δ η hbar t) (movingOrbit_norm M m δ η hbar t)
    (movingTotal_tensor e δ η hbar t _ _)

#print axioms movingJoined_deriv
#print axioms movingJoined_energy

end ADM.Gowdy.VolumeJoined
