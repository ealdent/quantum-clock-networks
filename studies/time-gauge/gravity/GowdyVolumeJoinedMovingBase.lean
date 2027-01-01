import GowdyVolumeJoinedBase
import GowdyVolumeMovingModel

/-! # Product evolution for the moving-coordinate dynamics -/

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

section Orbit

variable (N m)

def movingOrbit (δ η hbar t : ℝ) : Space N m :=
  U (VolumeMoving.model (lattice N m δ η hbar)) (N:ℝ) 0 t (state N m δ η hbar).val

def movingEnergy (δ η hbar t : ℝ) : ℝ :=
  (⟪movingOrbit N m δ η hbar t,((N:ℝ)⁻¹ • VolumeMoving.C (lattice N m δ η hbar) t)
    (movingOrbit N m δ η hbar t)⟫_ℂ).re

theorem movingOrbit_zero : movingOrbit N m δ η hbar 0 = (state N m δ η hbar).val :=
  VolumeProp.self _ _ _ _

theorem movingOrbit_norm (t : ℝ) : ‖movingOrbit N m δ η hbar t‖ = 1 := by
  rw [movingOrbit,LinearIsometryEquiv.norm_map]
  exact state_norm _ _ _ _ _

theorem movingOrbit_deriv (t : ℝ) : HasDerivAt (movingOrbit N m δ η hbar)
    ((-Complex.I) • ham (VolumeMoving.model (lattice N m δ η hbar)) (N:ℝ) t (movingOrbit N m δ η hbar t)) t :=
  VolumeProp.derivative _ _ _ _ _

end Orbit

def movingJoined (t : ℝ) : Space (N+M) m :=
  tensor e (movingOrbit N m δ η hbar t) (movingOrbit M m δ η hbar t)

theorem movingJoined_zero :
    movingJoined (m := m) e δ η hbar 0 = (state (N+M) m δ η hbar).val := by
  rw [movingJoined,movingOrbit_zero,movingOrbit_zero,tensor_state]

theorem movingJoined_norm (t : ℝ) : ‖movingJoined (m := m) e δ η hbar t‖ = 1 := by
  rw [movingJoined,tensor_norm,movingOrbit_norm,movingOrbit_norm,one_mul]

#print axioms movingOrbit
#print axioms movingEnergy
#print axioms movingOrbit_zero
#print axioms movingOrbit_norm
#print axioms movingOrbit_deriv
#print axioms movingJoined
#print axioms movingJoined_zero
#print axioms movingJoined_norm

end ADM.Gowdy.VolumeJoined
