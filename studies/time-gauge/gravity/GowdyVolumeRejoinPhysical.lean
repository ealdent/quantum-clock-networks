import GowdyVolumeRejoin
import GowdyVolumeMin

/-! # Common ground-density limits before and after cyclic projection

The cyclic and full ground values agree at each finite site count.
Consequently the projected models inherit the same two-link cost and
the same limiting density as their respective full-space models. -/
noncomputable section
namespace ADM.Gowdy.VolumeRejoin
open VolumeRotor VolumeProp VolumeSeam
open VolumeSubtract (ground ground_cont ground_lower ground_vector)
open scoped InnerProductSpace
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000
open VolumeAdditive
open Filter
variable (m : ℕ) [NeZero m] (δ η hbar : ℝ)
local notation "A" n => lattice n m δ η hbar
local notation "O" => original m δ η hbar
local notation "M" => shifted m δ η hbar
local notation "D" => changeCost m δ η hbar
local notation "F" => movingChangeCost m δ η hbar

def physical : Family := fun n _ b => ground (VolumeGraph.physical (A n)) b / n
def movingPhysical : Family := fun n _ b => ground (VolumeMoving.physical (A n)) b / n

theorem physical_eq : physical m δ η hbar = O := by
  funext n _ b
  exact congrArg (fun g : ℝ => g / n) (VolumeMin.ground_eq n m δ η hbar b).symm

theorem movingPhysical_eq : movingPhysical m δ η hbar = M := by
  funext n _ b
  exact congrArg (fun g : ℝ => g / n) (VolumeMin.moving_ground_eq n m δ η hbar b).symm

theorem physicalNear : Near (physical m δ η hbar) D := by
  rw [physical_eq]
  exact near m δ η hbar

theorem movingPhysicalNear : Near (movingPhysical m δ η hbar) F := by
  rw [movingPhysical_eq]
  exact movingNear m δ η hbar

theorem physicalErrors (n : ℕ) [NeZero n] {b h : ℝ} (hb : |b| ≤ h) :
    |ground (VolumeGraph.physical (A n)) b / (n:ℝ)^2 - limit O b| ≤ D h / n ∧
    |ground (VolumeMoving.physical (A n)) b / (n:ℝ)^2 - limit M b| ≤ F h / n := by
  rw [← VolumeMin.ground_eq,← VolumeMin.moving_ground_eq]
  exact errors m δ η hbar n hb

variable {ι : Type*} {u : Filter ι} {N : ι → ℕ} [∀ i, NeZero (N i)]

theorem physicalLimits (hN : Tendsto N u atTop) :
    TendstoLocallyUniformly
      (fun i b => ground (VolumeGraph.physical (A (N i))) b / (N i:ℝ)^2) (limit O) u ∧
    TendstoLocallyUniformly
      (fun i b => ground (VolumeMoving.physical (A (N i))) b / (N i:ℝ)^2) (limit M) u := by
  simpa only [VolumeMin.ground_eq,VolumeMin.moving_ground_eq] using limits m δ η hbar hN

#print axioms physical
#print axioms movingPhysical
#print axioms physical_eq
#print axioms movingPhysical_eq
#print axioms physicalNear
#print axioms movingPhysicalNear
#print axioms physicalErrors
#print axioms physicalLimits
end ADM.Gowdy.VolumeRejoin
