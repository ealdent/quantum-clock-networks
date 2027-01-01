import GowdyVolumeRejoinPhysical
import GowdyVolumeMovFloorRotor
import GowdyVolumeFloor
import GowdyVolumeSequence
import GowdyVolumeCutTrack

/-! # The maximal admissible actions have unique spatial limits -/
noncomputable section
namespace ADM.Gowdy.VolumeMaxTrack
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Set VolumeProp VolumeSequence VolumeStrong VolumeChannel
open VolumeRotor VolumeTrial VolumeAdditive VolumeRejoin
variable {N : ℕ → ℕ} [∀ i, NeZero (N i)] (m : ℕ) [NeZero m] (δ η hbar : ℝ)
local notation "D₀" => fun i => VolumeGraph.fixed (lattice (N i) m δ η hbar)
local notation "v₀" => fun i => state (N i) m δ η hbar
local notation "s₀" => fun i => (N i:ℝ)
local notation "A₀" => fun i => regulator (N i) m δ η hbar
local notation "B₀" => fun i => VolumeMoving.physical (lattice (N i) m δ η hbar)
local notation "L₀" => fun i => VolumeSubtract.rotorCut (N i) m δ η hbar
local notation "M₀" => fun i => VolumeMovFloor.rotorCut (N i) m δ η hbar
local notation "f₀" => action (physical m δ η hbar)
local notation "g₀" => action (movingPhysical m δ η hbar)
local notation "d₀" => action (VolumeSize.original m δ η hbar)
local notation "e₀" => action (VolumeSize.shifted m δ η hbar)
local notation "Ag" => fun i => inferInstanceAs (NormedAddCommGroup (D₀ i))
local notation "Ip" => fun i => inferInstanceAs (InnerProductSpace ℂ (D₀ i))
local notation "Cp" => fun i => inferInstanceAs (CompleteSpace (D₀ i))


theorem original_action (n : ℕ) [NeZero n] :
    VolumeFloor.scaled n m δ η hbar = finiteAction (physical m δ η hbar) n := by
  funext t
  rw [VolumeFloor.scaled_eq]
  simp only [finiteAction,physical,VolumeFloor.rate_eq,div_div,sq]

theorem moving_action (n : ℕ) [NeZero n] :
    VolumeMovFloor.scaled n m δ η hbar = finiteAction (movingPhysical m δ η hbar) n := by
  rw [VolumeMovFloor.scaled_eq]
  funext t
  simp only [VolumeFloor.primitive,finiteAction,movingPhysical,VolumeMovFloor.rate_eq,div_div,sq]

theorem original_limit (hN : Tendsto N atTop atTop) :
    TendstoLocallyUniformly (fun i b => (L₀ i).action 0 b / (N i:ℝ)^2) f₀ atTop := by
  change TendstoLocallyUniformly (fun i => VolumeFloor.scaled (N i) m δ η hbar) _ _
  simp_rw [original_action]
  exact (physicalNear m δ η hbar).action_locally hN

theorem moving_limit (hN : Tendsto N atTop atTop) :
    TendstoLocallyUniformly (fun i b => (M₀ i).action 0 b / (N i:ℝ)^2) g₀ atTop := by
  change TendstoLocallyUniformly (fun i => VolumeMovFloor.scaled (N i) m δ η hbar) _ _
  simp_rw [moving_action]
  exact (movingPhysicalNear m δ η hbar).action_locally hN

#print axioms original_action
#print axioms moving_action
#print axioms original_limit
#print axioms moving_limit

end ADM.Gowdy.VolumeMaxTrack
