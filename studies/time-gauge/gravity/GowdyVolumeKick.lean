import GowdyVolumeKickReturn

/-! # Exact difference between the two initial acceleration laws

The physical velocities agree at log area zero. On a tent narrow enough
to occupy just one field configuration their derivatives differ by a
strictly positive constant independent of the spatial lattice size. -/
noncomputable section
namespace ADM.Gowdy.VolumeKick
open VolumeRotor VolumeGraph VolumeAccel VolumeTrial
open VolumeProp (U)
open VolumePhase (μ)
open scoped InnerProductSpace
set_option maxHeartbeats 500000
set_option maxRecDepth 3250
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 3400

variable {N m : ℕ} [NeZero N] [NeZero m] {δ η : ℝ} (hbar : ℝ)
local notation "A" => lattice N m δ η hbar
local notation "v₀" => state N m δ η hbar

section Abstract
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (B : VolumeGraph.Lattice N E) (v : fixed B)

theorem initial_eq (k : ℝ) :
    μ (physical B) v k 0 = μ (VolumeMoving.physical B) v k 0 := by
  rw [μ,μ,VolumeProp.self,VolumeProp.self,VolumeMoving.physical_zero]

private theorem rate_of_drift
    (h : ⟪(v : E),P B (C B 0 v) - C B 0 (P B v)⟫_ℂ = 0) :
    HasDerivAt (μ (physical B) v N) (2 * mean (growing B) v.val / (N:ℝ)^2) 0 := by
  have he : mean (numerator (physical B) 0) v = 2 * mean (growing B) v.val := by
    change (⟪(v : E),(numerator (physical B) 0 v : E)⟫_ℂ).re = _
    rw [physical_acceleration,Real.exp_zero,one_pow,mul_one,inner_add_right,
      inner_smul_right,h,mul_zero,add_zero,← Complex.coe_smul,inner_smul_right,
      Complex.re_ofReal_mul,mean]
  have hv := (fibre_rate (physical B) N 0 0 v
    ((physicalExpansion B).derivative 0).differentiableAt).div_const ((N:ℝ)^2)
  rw [VolumeProp.self,he] at hv
  exact hv

end Abstract

private theorem scale_cancel (N : ℕ) [NeZero N] (hη : 0 < η) :
    2 * (2 * Real.pi * spacing N * (N * (2 * factor N η hbar ^ 2))) / (N:ℝ)^2 =
      hbar^2 / η^2 := by
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hp := Real.pi_pos
  rw [factor,spacing]
  field_simp

theorem original_rate (hm : 3 ≤ m) (hδ : 2 ≤ δ) (hη : 2 ≤ η) :
    HasDerivAt (μ (regulator N m δ η hbar) v₀ N) (hbar^2 / η^2) 0 := by
  have hp := state_pinned (N := N) (m := m) hbar hδ hη
  have he : mean (growing A) (v₀).val = mean (bare A) (v₀).val := by
    rw [mean,hp.growing hbar,mean]
  have hh := rate_of_drift A v₀ (hp.drift hbar)
  rw [he,hp.bare_mean hbar hm (state_norm N m δ η hbar),
    scale_cancel hbar N (by linarith)] at hh
  exact hh

theorem strict (hm : 3 ≤ m) (hδ : 2 ≤ δ) (hη : 2 ≤ η) (hℏ : 0 < hbar) :
    deriv (μ (VolumeMoving.physical A) v₀ N) 0 <
    deriv (μ (regulator N m δ η hbar) v₀ N) 0 := by
  rw [(moving_rate (N := N) (m := m) hbar hδ hη).deriv,
    (original_rate (N := N) hbar hm hδ hη).deriv]
  have he : 0 < η := by linarith
  positivity

#print axioms initial_eq
#print axioms original_rate
#print axioms strict

end ADM.Gowdy.VolumeKick
