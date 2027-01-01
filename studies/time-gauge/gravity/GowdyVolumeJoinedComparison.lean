import GowdyVolumeJoined
import GowdyVolumeJoinedMoving
import GowdyVolumeSeam
import GowdyVolumeSeamMoving

/-! # A two-link seam bounds the error in extensivity in either chart -/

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
  {t h : ℝ}

theorem energy_join (hf : Few (next e)) (ht : |t| ≤ h) :
    |energy (N+M) m δ η hbar t - (energy N m δ η hbar t + energy M m δ η hbar t)| ≤
      VolumeSeam.bound m δ η hbar h := by
  rw [← joined_energy e]
  exact comparison (v := (state (N+M) m δ η hbar).val) (u := joined (m := m) e δ η hbar)
    hf (state_norm (N+M) m δ η hbar) (joined_zero e δ η hbar)
    (joined_deriv e δ η hbar) ht

theorem movingEnergy_join (hf : Few (next e)) (ht : |t| ≤ h) :
    |movingEnergy (N+M) m δ η hbar t -
      (movingEnergy N m δ η hbar t + movingEnergy M m δ η hbar t)| ≤
      movingBound m δ η hbar h := by
  rw [← movingJoined_energy e]
  exact movingComparison (v := (state (N+M) m δ η hbar).val)
    (u := movingJoined (m := m) e δ η hbar) hf (state_norm (N+M) m δ η hbar) (movingJoined_zero e δ η hbar)
    (movingJoined_deriv e δ η hbar) ht

#print axioms energy_join
#print axioms movingEnergy_join

end ADM.Gowdy.VolumeJoined
