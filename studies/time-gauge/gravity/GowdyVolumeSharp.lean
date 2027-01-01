import GowdyVolumeSharpControl
import GowdyVolumeTrial

/-! # Critical signed-momentum packets on the cyclic two-field lattices -/
noncomputable section
namespace ADM.Gowdy.VolumeSharp
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory Set VolumeFlow VolumeProp VolumeTrace VolumeEscape
open VolumePack VolumeTravel VolumeGraph VolumeRotor VolumeTrial
open scoped InnerProductSpace ENNReal

variable (N m : ℕ) [NeZero N] [NeZero m] {δ η : ℝ} (hbar : ℝ)

def input (δ η hbar : ℝ) : Kin (fixed (lattice N m δ η hbar)) :=
  X (state N m δ η hbar) N

def reading (δ η hbar : ℝ) : Plane → ℝ :=
  law (regulator N m δ η hbar) (input N m δ η hbar)

theorem normalized (δ η hbar : ℝ) : ‖input N m δ η hbar‖ = 1 :=
  X_unit (state_norm N m δ η hbar) _

theorem carrier (δ η hbar : ℝ) : OnInterval N (input N m δ η hbar) :=
  X_support _ _

theorem critical (hδ : 0 < δ) (hη : 0 < η) :
    Profile (cost hbar 0) (reading N m δ η hbar) :=
  profile (lattice N m δ η hbar) (cost_pos _ _).le
    (Nat.cast_pos.mpr (NeZero.pos N)) (state N m δ η hbar)
    (state_norm N m δ η hbar) (state_bound N m hbar 0 hδ hη)

#print axioms input
#print axioms reading
#print axioms normalized
#print axioms carrier
#print axioms critical

end ADM.Gowdy.VolumeSharp
