import GowdyVolumeJoin

/-! # Two periodic dynamics embedded in a longer ring

The map of sites can be arbitrary. The successor below always closes
each component separately, regardless of the ordering of joined sites. -/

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

def next (i : ZMod (N+M)) : ZMod (N+M) :=
  e (Sum.map (·+1) (·+1) (e.symm i))

omit [NeZero N] [NeZero M] in
theorem next_left (i : ZMod N) : next e (e (.inl i)) = e (.inl (i+1)) := by
  simp [next]

omit [NeZero N] [NeZero M] in
theorem next_right (j : ZMod M) : next e (e (.inr j)) = e (.inr (j+1)) := by
  simp [next]

section Orbit

variable (N m)

def orbit (δ η hbar t : ℝ) : Space N m :=
  U (model (lattice N m δ η hbar)) (N:ℝ) 0 t (state N m δ η hbar).val

def energy (δ η hbar t : ℝ) : ℝ :=
  (⟪orbit N m δ η hbar t,((N:ℝ)⁻¹ • C (lattice N m δ η hbar) t)
    (orbit N m δ η hbar t)⟫_ℂ).re

theorem orbit_zero : orbit N m δ η hbar 0 = (state N m δ η hbar).val :=
  VolumeProp.self _ _ _ _

theorem orbit_norm (t : ℝ) : ‖orbit N m δ η hbar t‖ = 1 := by
  rw [orbit,LinearIsometryEquiv.norm_map]
  exact state_norm _ _ _ _ _

theorem orbit_deriv (t : ℝ) : HasDerivAt (orbit N m δ η hbar)
    ((-Complex.I) • ham (model (lattice N m δ η hbar)) (N:ℝ) t (orbit N m δ η hbar t)) t :=
  VolumeProp.derivative _ _ _ _ _

end Orbit

def joined (t : ℝ) : Space (N+M) m :=
  tensor e (orbit N m δ η hbar t) (orbit M m δ η hbar t)

theorem joined_zero :
    joined (m := m) e δ η hbar 0 = (state (N+M) m δ η hbar).val := by
  rw [joined,orbit_zero,orbit_zero,tensor_state]

theorem joined_norm (t : ℝ) : ‖joined (m := m) e δ η hbar t‖ = 1 := by
  rw [joined,tensor_norm,orbit_norm,orbit_norm,one_mul]

#print axioms next
#print axioms next_left
#print axioms next_right
#print axioms orbit
#print axioms energy
#print axioms orbit_zero
#print axioms orbit_norm
#print axioms orbit_deriv
#print axioms joined
#print axioms joined_zero
#print axioms joined_norm

end ADM.Gowdy.VolumeJoined
