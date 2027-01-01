import GowdyVolumeKickLimitModel

/-! # Uniform second derivatives on the physical cyclic subspace

The bounds hold for every unit physical vector. They do not require a
product ansatz or a fixed site count. -/
noncomputable section
namespace ADM.Gowdy.VolumeKickLimit
open Filter Set VolumeProp VolumeAccel
open VolumePhase (μ)
open VolumeSites (Control CellControl Distant)
open VolumeInfluence (comm)
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1100000
set_option maxRecDepth 3300
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 3400

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {A : Model E} {N : ℕ} [NeZero N]
open VolumeGraph (fixed)
open VolumeRotor (regulator lattice)

private theorem physical_eq (B : VolumeGraph.Lattice N E) (v : fixed B) :
    μ (VolumeGraph.physical B) v N = μ (VolumeGraph.model B) v.val N := by
  funext t
  let w := U (VolumeGraph.physical B) N 0 t v
  change (⟪(w : E),((VolumeGraph.physical B).C t w : E)⟫_ℂ).re / (N:ℝ)^2 = _
  rw [VolumeGraph.physical_C]
  unfold w
  rw [VolumeGraph.physical_U]
  rfl

private theorem moving_eq (B : VolumeGraph.Lattice N E) (v : fixed B) :
    μ (VolumeMoving.physical B) v N = μ (VolumeMoving.model B) v.val N := by
  funext t
  let w := U (VolumeMoving.physical B) N 0 t v
  change (⟪(w : E),((VolumeMoving.physical B).C t w : E)⟫_ℂ).re / (N:ℝ)^2 = _
  rw [VolumeMoving.physical_C]
  unfold w
  rw [VolumeMoving.physical_U]
  rfl

def originalBound (m : ℕ) (δ η hbar : ℝ) :=
  let K := VolumeSites.size m δ η hbar
  let B := VolumeSites.cellBound K 1
  accelerationBound B (8*K*B) (8*K*(K+B))

def movingBound (m : ℕ) (δ η hbar : ℝ) :=
  let K := VolumeSites.size m δ η hbar
  let B := VolumeMoving.cellBound K 1
  accelerationBound B (8*K*B) (8*K*B)

variable {m : ℕ} [NeZero m] (δ η hbar : ℝ)
local notation "L" => lattice N m δ η hbar

theorem original_second (v : fixed L) (hv : ‖v‖ = 1) :
    Second (μ (regulator N m δ η hbar) v N) (originalBound m δ η hbar) := by
  rw [regulator,physical_eq]
  exact (original_bounds δ η hbar).second (modelExpansion L) v.val hv

theorem moving_second (v : fixed L) (hv : ‖v‖ = 1) :
    Second (μ (VolumeMoving.physical L) v N) (movingBound m δ η hbar) := by
  rw [moving_eq]
  exact (moving_bounds δ η hbar).second (VolumeMoving.modelSplit L).expansion v.val hv

#print axioms originalBound
#print axioms movingBound
#print axioms original_second
#print axioms moving_second

end ADM.Gowdy.VolumeKickLimit
