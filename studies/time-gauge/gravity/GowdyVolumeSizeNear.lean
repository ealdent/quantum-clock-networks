import GowdyVolumeSizeMoving
import GowdyVolumeAdditive

/-! # Near additivity of the two evolving energies on cyclic physical states -/
noncomputable section
namespace ADM.Gowdy.VolumeSize
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open VolumeJoined VolumeSeam VolumeAdditive
open VolumeRotor VolumeTrial VolumeConcentration VolumePhase
variable (m : ℕ) [NeZero m] (δ η hbar : ℝ)

def original : Family := fun n _ => VolumeJoined.energy n m δ η hbar
def shifted : Family := fun n _ => movingEnergy n m δ η hbar

theorem near : Near (original m δ η hbar) (VolumeSeam.bound m δ η hbar) where
  cont n _ := energy_continuous δ η hbar n m
  defect n k _ _ _ _ ht := by
    rw [sub_sub]
    exact energy_join (m := m) (join n k) δ η hbar (few n k) ht

theorem movingNear : Near (shifted m δ η hbar) (movingBound m δ η hbar) where
  cont n _ := movingEnergy_continuous δ η hbar n m
  defect n k _ _ _ _ ht := by
    rw [sub_sub]
    exact movingEnergy_join (m := m) (join n k) δ η hbar (few n k) ht

variable (n : ℕ) [NeZero n]

theorem finite : finiteAction (original m δ η hbar) n = impulse n m δ η hbar :=
  funext (integrated δ η hbar n m)

theorem movingFinite : finiteAction (shifted m δ η hbar) n = movingImpulse n m δ η hbar :=
  funext (movingIntegrated δ η hbar n m)

#print axioms original
#print axioms shifted
#print axioms near
#print axioms movingNear
#print axioms finite
#print axioms movingFinite

end ADM.Gowdy.VolumeSize
