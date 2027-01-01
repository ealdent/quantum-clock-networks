import GowdyVolumeRejoinCost
import GowdyVolumeSizeBlocks
import GowdyVolumeAdditive

/-! # Near additivity of the full spectral floors

The lowest eigenvalues of C divided by the site count are extensive.
Closing two disjoint rings into one changes their sum by a bounded
amount at fixed field grid, uniformly on each bounded time interval.
The density, which divides C by the square of the site count, then has
a unique locally uniform limit. -/
noncomputable section
namespace ADM.Gowdy.VolumeRejoin
open VolumeRotor VolumeProp VolumeSeam
open VolumeSubtract (ground ground_cont ground_lower ground_vector)
open scoped InnerProductSpace
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000
open VolumeSize (join few)
open VolumeAdditive
open Filter
variable (m : ℕ) [NeZero m] (δ η hbar : ℝ)
local notation "A" n => lattice n m δ η hbar
local notation "D" => changeCost m δ η hbar
local notation "F" => movingChangeCost m δ η hbar

def original : Family := fun n _ b => ground (VolumeGraph.model (A n)) b / n
def shifted : Family := fun n _ b => ground (VolumeMoving.model (A n)) b / n

local notation "O" => original m δ η hbar
local notation "M" => shifted m δ η hbar

theorem near : Near O D where
  cont n _ := (ground_cont (VolumeGraph.model (A n))).div_const _
  defect n k _ _ b h hb := by
    rw [sub_sub]
    exact min_dist (VolumeGraph.model (A (n+k))) b (n+k)
      (total (generators (n+k) m δ η hbar) (VolumeJoined.next (join n k)) b)
      (VolumeSplitMin.lower (join n k) δ η hbar b)
      (VolumeSplitMin.attain (join n k) δ η hbar b)
      (cost δ η hbar (few n k) ((le_abs_self b).trans hb))

theorem movingNear : Near M F where
  cont n _ := (ground_cont (VolumeMoving.model (A n))).div_const _
  defect n k _ _ b h hb := by
    rw [sub_sub]
    exact min_dist (VolumeMoving.model (A (n+k))) b (n+k)
      (movingTotal (generators (n+k) m δ η hbar) (VolumeJoined.next (join n k)) b)
      (VolumeSplitMin.moving_lower (join n k) δ η hbar b)
      (VolumeSplitMin.moving_attain (join n k) δ η hbar b)
      (movingCost δ η hbar (few n k) ((le_abs_self b).trans hb))

theorem errors (n : ℕ) [NeZero n] {b h : ℝ} (hb : |b| ≤ h) :
    |ground (VolumeGraph.model (A n)) b / (n:ℝ)^2 - limit O b| ≤ D h / n ∧
    |ground (VolumeMoving.model (A n)) b / (n:ℝ)^2 - limit M b| ≤ F h / n := by
  simpa only [original,shifted,div_div,sq] using
    And.intro ((near m δ η hbar).error n hb) ((movingNear m δ η hbar).error n hb)

variable {ι : Type*} {u : Filter ι} {N : ι → ℕ} [∀ i, NeZero (N i)]

theorem limits (hN : Tendsto N u atTop) :
    TendstoLocallyUniformly
      (fun i b => ground (VolumeGraph.model (A (N i))) b / (N i:ℝ)^2) (limit O) u ∧
    TendstoLocallyUniformly
      (fun i b => ground (VolumeMoving.model (A (N i))) b / (N i:ℝ)^2) (limit M) u := by
  simpa only [original,shifted,div_div,sq] using
    And.intro ((near m δ η hbar).locally hN) ((movingNear m δ η hbar).locally hN)

#print axioms original
#print axioms shifted
#print axioms near
#print axioms movingNear
#print axioms errors
#print axioms limits
end ADM.Gowdy.VolumeRejoin
