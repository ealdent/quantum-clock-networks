import GowdyVolumeForceUncertainty

/-! # A gradient lower bound from a cap on the kinetic form

The displacement radius is limited by the available first-field span
and by the kinetic cap. It is fixed independently of both lattice sizes,
the second-field step and log area.
-/
noncomputable section
namespace ADM.Gowdy.VolumeForce
open VolumeRotor (lattice Space)
open VolumeGraph (fixed meshGap Refines)
open VolumeMoving (T V physicalT physicalV)
open Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 340000
set_option synthInstance.maxSize 3400
set_option maxRecDepth 3300

def radius (w u D : ℝ) := min (w/8) (u / (4 * Real.sqrt (2*D)))

def coefficient (w u D : ℝ) := radius w u D ^ 2 / 6

variable {w u D a : ℝ}

theorem radius_pos (hw : 0 < w) (hu : 0 < u) (hD : 0 < D) : 0 < radius w u D := by
  unfold radius
  positivity

theorem coefficient_pos (hw : 0 < w) (hu : 0 < u) (hD : 0 < D) :
    0 < coefficient w u D := by
  have h := radius_pos hw hu hD
  unfold coefficient
  positivity

theorem radius_span (w u D : ℝ) : 8 * radius w u D ≤ w := by
  have h : radius w u D ≤ w/8 := min_le_left _ _
  linarith only [h]

theorem radius_cap (hw : 0 < w) (hu : 0 < u) (hD : 0 < D) :
    32 * radius w u D ^ 2 * D ≤ u^2 := by
  have h : radius w u D ≤ u / (4 * Real.sqrt (2*D)) := min_le_right _ _
  have he := (le_div_iff₀ (by positivity)).mp h
  have hr := radius_pos hw hu hD
  have hs := pow_le_pow_left₀ (by positivity) he 2
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity : 0 ≤ 2*D)] at hs
  linarith only [hs]

theorem cap_form {τ ν X : ℝ} (hu : 0 < u) (hX : 0 ≤ X)
    (ha : 32*a^2*D ≤ u^2) (ht : τ ≤ D * X)
    (h : u^2 * a^2 * X ≤ 16*a^4*τ + 3*u^2*ν) : a^2/6 * X ≤ ν := by
  have h₁ := mul_le_mul_of_nonneg_right ha (mul_nonneg (sq_nonneg a) hX)
  have h₂ := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 16*a^4)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 3*u^2)
  linarith only [h,h₁,h₂]

variable {N m : ℕ} [NeZero N] [NeZero m] (δ η hbar : ℝ)
local notation "A" => lattice N m δ η hbar

theorem full_finite (hw : 0 < w) (hu : 0 < u) (hD : 0 < D) (hh : u ≤ |hbar|)
    (hN : 2 ≤ N) (hd : 0 < δ) (hsmall : δ ≤ radius w u D)
    (hspan : w ≤ (m:ℝ)*δ) (x : Space N m)
    (ht : (⟪x,T A x⟫_ℂ).re ≤ D * (N:ℝ)^2 * ‖x‖^2) :
    coefficient w u D * (N:ℝ)^2 * ‖x‖^2 ≤ (⟪x,V A x⟫_ℂ).re := by
  have he := uncertainty δ η hbar (radius_pos hw hu hD) hu hh hN hd hsmall
    ((radius_span _ _ _).trans hspan) x
  rw [mul_assoc (u^2 * _)] at he
  rw [mul_assoc] at ht ⊢
  exact cap_form hu (by positivity) (radius_cap hw hu hD) ht he

theorem physical_finite (hw : 0 < w) (hu : 0 < u) (hD : 0 < D) (hh : u ≤ |hbar|)
    (hN : 2 ≤ N) (hd : 0 < δ) (hsmall : δ ≤ radius w u D)
    (hspan : w ≤ (m:ℝ)*δ) (x : fixed A)
    (ht : (⟪x,physicalT A x⟫_ℂ).re ≤ D * (N:ℝ)^2 * ‖x‖^2) :
    coefficient w u D * (N:ℝ)^2 * ‖x‖^2 ≤ (⟪x,physicalV A x⟫_ℂ).re := by
  have he := physical_uncertainty δ η hbar (radius_pos hw hu hD) hu hh hN hd hsmall
    ((radius_span _ _ _).trans hspan) x
  rw [mul_assoc (u^2 * _)] at he
  rw [mul_assoc] at ht ⊢
  exact cap_form hu (by positivity) (radius_cap hw hu hD) ht he


#print axioms radius
#print axioms coefficient
#print axioms radius_pos
#print axioms coefficient_pos
#print axioms radius_span
#print axioms radius_cap
#print axioms cap_form
#print axioms full_finite
#print axioms physical_finite
end ADM.Gowdy.VolumeForce
