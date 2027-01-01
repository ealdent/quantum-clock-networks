import TorusClipProject
import TorusClipPlane
import TorusQuantumSelection

/-! # Residual torus rotations commute with the extension of the data -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open TensorForm (Index)
open LatticeAtlas (Sequence envelope loss lighter site)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {d : State} {u : Atlas s c}

open TorusQuantum (action orbit)
variable {S : Finset Site}

theorem compress_spin (a θ : ℝ) (i : Site) (v : Plane) :
    compress a i (spin θ v) = spin θ (compress a i v) := by
  have h (x : Plane) : normalize i x = (envelope (LatticeCharge.idx i 0))⁻¹ • x :=
    funext fun j => div_eq_inv_mul _ _
  rw [compress,compress,h,h,← spin_scale θ (envelope (LatticeCharge.idx i 0))⁻¹,spin_length,spin_scale]

theorem coordinate_orbit (a : ℝ) (v : Point) (x : TorusModuli.Coord S) :
    localCoord a (orbit v x) = orbit v (localCoord a x) := by
  refine Prod.ext rfl (funext fun i => ?_)
  change compress a _ (LatticeChart.orbit v x.2 i) =
    LatticeChart.orbit v (localCoord a x).2 i
  rw [spin_decode,spin_decode,compress_spin]
  rfl

theorem restrict_action (a : ℝ) (v : Point) (x : TorusModuli.Input S) :
    restrict a (action v x) = action v (restrict a x) :=
  Prod.ext rfl (Prod.ext (coordinate_orbit a v _) (coordinate_orbit a v _))

#print axioms compress_spin
#print axioms restrict_action

end ADM.Quantum.TorusAtlas.Clip
