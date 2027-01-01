import GowdyVolumeRotorPhysical
import GowdyVolumeRotorEntangle

/-! # Entanglement in the spatially invariant two-field model

The initial field state is the normalized constant wave. The scale
packet is arbitrary and may have support approaching zero from both
sides. The time neighborhood can depend on the initial state.
-/
noncomputable section
namespace ADM.Gowdy.VolumeRotor
open History MeasureTheory Filter ArealFourier VolumeProp
open scoped InnerProductSpace Topology
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3200
set_option maxRecDepth 3300

variable {N m : ℕ} [NeZero N] [NeZero m] {η : ℝ}

theorem ready_ne (N m : ℕ) [NeZero N] [NeZero m] (δ η hbar : ℝ) :
    ready N m δ η hbar ≠ 0 :=
  norm_ne_zero_iff.mp ((ready_norm N m δ η hbar).trans_ne one_ne_zero)

theorem ready_entangles (hN : 2 ≤ N) (hm : 3 ≤ m) (hη : 0 < η) (δ hbar : ℝ) :
    Entangles (regulator N m δ η hbar) (ready N m δ η hbar) :=
  entangles_of_nonscalar (regulator N m δ η hbar) (ready_ne N m δ η hbar) (ready_C hN hm hη)


#print axioms ready_ne
#print axioms ready_entangles
end ADM.Gowdy.VolumeRotor
