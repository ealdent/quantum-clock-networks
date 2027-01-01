import GowdyVolumeSplitMinForm
import GowdyVolumeJoinedCell
import GowdyVolumeJoinedMovingCell
import GowdyVolumeMovingModel

/-! # The full-space ground values on two disconnected rings

Both charts give exact additivity of the extensive ground energy
for every identification of the disjoint sites. The cyclic projection
of the connected ring is outside this calculation. -/
noncomputable section
namespace ADM.Gowdy.VolumeSplitMin
open VolumeRotor VolumeJoin VolumeProp
open scoped InnerProductSpace
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000
open VolumeSubtract (ground)
open VolumeSeam (total generators movingTotal)
open VolumeJoined (next total_tensor movingTotal_tensor)

variable {N M m : ℕ} [NeZero N] [NeZero M] [NeZero m]
  (e : (ZMod N ⊕ ZMod M) ≃ ZMod (N+M)) (δ η hbar b : ℝ)
local notation "G" => generators (N+M) m δ η hbar
local notation "B" => lattice N m δ η hbar
local notation "D" => lattice M m δ η hbar

theorem lower (z : Space (N+M) m) (hz : ‖z‖ = 1) :
    ground (VolumeGraph.model B) b / (N:ℝ) + ground (VolumeGraph.model D) b / (M:ℝ) ≤
      (⟪z,total G (next e) b z⟫_ℂ).re :=
  model_lower e (total G (next e) b) (VolumeGraph.model B) (VolumeGraph.model D)
    b (total_tensor e δ η hbar b) z hz

theorem attain :
    ∃ z : Space (N+M) m, ‖z‖ = 1 ∧ (⟪z,total G (next e) b z⟫_ℂ).re =
      ground (VolumeGraph.model B) b / (N:ℝ) + ground (VolumeGraph.model D) b / (M:ℝ) :=
  model_attain e (total G (next e) b) (VolumeGraph.model B) (VolumeGraph.model D)
    b (total_tensor e δ η hbar b)

theorem moving_lower (z : Space (N+M) m) (hz : ‖z‖ = 1) :
    ground (VolumeMoving.model B) b / (N:ℝ) + ground (VolumeMoving.model D) b / (M:ℝ) ≤
      (⟪z,movingTotal G (next e) b z⟫_ℂ).re :=
  model_lower e (movingTotal G (next e) b) (VolumeMoving.model B) (VolumeMoving.model D)
    b (movingTotal_tensor e δ η hbar b) z hz

theorem moving_attain :
    ∃ z : Space (N+M) m, ‖z‖ = 1 ∧ (⟪z,movingTotal G (next e) b z⟫_ℂ).re =
      ground (VolumeMoving.model B) b / (N:ℝ) + ground (VolumeMoving.model D) b / (M:ℝ) :=
  model_attain e (movingTotal G (next e) b) (VolumeMoving.model B) (VolumeMoving.model D)
    b (movingTotal_tensor e δ η hbar b)

#print axioms lower
#print axioms attain
#print axioms moving_lower
#print axioms moving_attain
end ADM.Gowdy.VolumeSplitMin
