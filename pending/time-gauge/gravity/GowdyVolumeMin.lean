import GowdyVolumeMinEigen
import GowdyVolumeMinInequality

/-! # Restricting to cyclically invariant states preserves the exact spectral floor

At every finite resolution the assertion holds in both coordinate
systems and for arbitrary constant shifts of the exponential weights.
No strict positivity of the parameters or uniqueness of a ground
state is required. -/

noncomputable section
namespace ADM.Gowdy.VolumeMin
open VolumeProp VolumeGraph VolumeRotor VolumeSubtract
open scoped InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 330000
set_option maxRecDepth 3000

private theorem match_shift {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {n : ℕ} [NeZero n] (A : Lattice n E) (b : ℝ)
    (h : ground (model (VolumeMoving.adjust A b)) b =
      ground (physical (VolumeMoving.adjust A b)) b) :
    ground (VolumeMoving.model A) b = ground (VolumeMoving.physical A) b := by
  unfold ground at h ⊢
  exact h

variable (N m : ℕ) [NeZero N] [NeZero m] (δ η hbar : ℝ)
local notation "A" => lattice N m δ η hbar

theorem adjusted_ground_eq (a b : ℝ) :
    ground (model (VolumeMoving.adjust (A) a)) b =
      ground (physical (VolumeMoving.adjust (A) a)) b :=
  ground_eq_of_modulus (VolumeMoving.adjust (A) a) b
    (by rw [VolumeMoving.adjust_fixed]; exact uniform_fixed δ η hbar)
    (diamagnetic δ η hbar a b)

theorem ground_eq (b : ℝ) :
    ground (model (A)) b = ground (physical (A)) b := by
  let Q := fun L : Lattice N (Space N m) => ground (model L) b = ground (physical L) b
  exact Eq.mp (congrArg Q (VolumeMoving.adjust_zero (A)))
    (adjusted_ground_eq N m δ η hbar 0 b)

theorem moving_ground_eq (b : ℝ) :
    ground (VolumeMoving.model (A)) b = ground (VolumeMoving.physical (A)) b :=
  match_shift (A) b (adjusted_ground_eq N m δ η hbar b b)

#print axioms adjusted_ground_eq
#print axioms ground_eq
#print axioms moving_ground_eq

end ADM.Gowdy.VolumeMin
