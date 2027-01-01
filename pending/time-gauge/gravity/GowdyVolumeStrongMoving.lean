import GowdyVolumeStrongTracks
import GowdyVolumeSize

/-! # Energy variance in the moving field coordinate -/
noncomputable section
namespace ADM.Gowdy.VolumeStrong
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Set VolumeProp VolumeInfluence VolumePhase
open scoped InnerProductSpace ComplexConjugate
variable {s t h : ℝ}

open VolumeGraph VolumeRotor VolumeTrial VolumeVariance VolumeSites
variable {N m : ℕ} [NeZero N] [NeZero m] (δ η hbar : ℝ)
local notation "A₀" => lattice N m δ η hbar
local notation "v₀" => state N m δ η hbar
local notation "Q₀" => Q N m δ η

open VolumeConcentration (restrict_residual transport valid)
open VolumeMoving

def envelope (m : ℕ) (δ η hbar h : ℝ) : ℝ :=
  VolumeMoving.bound m δ η hbar h * Real.exp (VolumeMoving.bound m δ η hbar h * h)

theorem restrict (t : ℝ) :
    residual (VolumeMoving.physical A₀) v₀ N t =
      residual (VolumeMoving.model A₀) (v₀).val N t :=
  restrict_residual (VolumeMoving.physical A₀) (VolumeMoving.model A₀)
    (fixed A₀).subtypeₗᵢ v₀ (N:ℝ) t
    (VolumeMoving.physical_U A₀ N 0 t v₀) (VolumeMoving.physical_C A₀ t)

theorem variance_bound (ht : |t| ≤ h) :
    residual (VolumeMoving.physical A₀) v₀ N t ^ 2 ≤
      envelope m δ η hbar h ^ 2 / N := by
  have ht' := (le_abs_self t).trans ht
  have hh := (abs_nonneg t).trans ht
  have hb := VolumeMoving.bound_nonneg m δ η hbar h
  have hq := valid (N := N) (m := m) δ η hbar
  rw [restrict]
  refine le_trans (transport δ η hbar (VolumeMoving.model A₀)
    (B := VolumeMoving.bound m δ η hbar h) (L := VolumeMoving.bound m δ η hbar h)
    ?_ (VolumeMoving.estimates hq ht').1) ?_
  · intro r hr
    exact (VolumeMoving.estimates hq (hr.2.trans (max_le hh ht'))).2
  · unfold envelope
    gcongr

theorem moving_residual (ht : |t| ≤ h) :
    residual (VolumeMoving.physical A₀) v₀ N t ≤
      Real.sqrt (envelope m δ η hbar h ^ 2 / N) :=
  le_trans (le_abs_self _) ((Real.sqrt_sq_eq_abs _).symm.le.trans
    (Real.sqrt_le_sqrt (variance_bound δ η hbar ht)))

#print axioms envelope
#print axioms restrict
#print axioms variance_bound
#print axioms moving_residual

end ADM.Gowdy.VolumeStrong
