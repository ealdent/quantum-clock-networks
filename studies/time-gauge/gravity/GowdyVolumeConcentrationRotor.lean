import GowdyVolumeConcentrationVariance

/-! # A finite concentration inequality for the interacting two-field vacuum -/
noncomputable section
namespace ADM.Gowdy.VolumeConcentration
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

def envelope (m : ℕ) (δ η hbar h : ℝ) : ℝ :=
  waveBound m δ η hbar h * Real.exp (forceBound m δ η hbar h * h)

theorem scale_residual (t : ℝ) :
    residual (regulator N m δ η hbar) v₀ N t =
      residual (model A₀) (v₀).val N t :=
  restrict_residual (physical A₀) (model A₀) (fixed A₀).subtypeₗᵢ v₀ (N:ℝ) t
    (physical_U A₀ N 0 t v₀) (physical_C A₀ t)

theorem variance_bound (ht : |t| ≤ h) :
    residual (regulator N m δ η hbar) v₀ N t ^ 2 ≤
      envelope m δ η hbar h ^ 2 / N := by
  have ht' := (le_abs_self t).trans ht
  have hh := (abs_nonneg t).trans ht
  have hb := bounds_nonneg m δ η hbar h
  have hq := valid (N := N) (m := m) δ η hbar
  rw [scale_residual]
  refine le_trans (transport δ η hbar (model A₀) (B := waveBound m δ η hbar h)
    (L := forceBound m δ η hbar h) ?_ (hq.estimates ht').1) ?_
  · intro r hr
    exact (hq.estimates (hr.2.trans (max_le hh ht'))).2
  · have hw := hb.1
    have hf := hb.2
    unfold envelope
    gcongr

theorem residual_le (ht : |t| ≤ h) :
    residual (regulator N m δ η hbar) v₀ N t ≤
      Real.sqrt (envelope m δ η hbar h ^ 2 / N) :=
  le_trans (le_abs_self _) ((Real.sqrt_sq_eq_abs _).symm.le.trans
    (Real.sqrt_le_sqrt (variance_bound δ η hbar ht)))

#print axioms envelope
#print axioms scale_residual
#print axioms variance_bound
#print axioms residual_le

end ADM.Gowdy.VolumeConcentration
