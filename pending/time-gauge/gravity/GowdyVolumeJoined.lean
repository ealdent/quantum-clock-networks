import GowdyVolumeJoinedCell

/-! # Product dynamics and additive extensive energy for two closed rings -/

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
local notation "A" => lattice (N+M) m δ η hbar
local notation "B" => lattice N m δ η hbar
local notation "D" => lattice M m δ η hbar
local notation "G" => generators (N+M) m δ η hbar
local notation "L" => generators N m δ η hbar
local notation "R" => generators M m δ η hbar

theorem joined_deriv (t : ℝ) : HasDerivAt (joined (m := m) e δ η hbar)
    ((-Complex.I) • ((P A + total G (next e) t) (joined e δ η hbar t))) t := by
  unfold joined
  rw [ham_tensor]
  exact tensor_derivative e (orbit_deriv N m δ η hbar t) (orbit_deriv M m δ η hbar t)

theorem joined_energy (t : ℝ) :
    (⟪joined e δ η hbar t,total G (next e) t (joined e δ η hbar t)⟫_ℂ).re =
      energy N m δ η hbar t + energy M m δ η hbar t :=
  tensor_expectation e (orbit_norm N m δ η hbar t) (orbit_norm M m δ η hbar t)
    (total_tensor e δ η hbar t _ _)

#print axioms joined_deriv
#print axioms joined_energy

end ADM.Gowdy.VolumeJoined
