import HJMiniTangents

/-!
# The exact canonical one-form on the normalized tensor chart

Projection removes dilation momentum. The remaining dual still needs the
factor 1 / (1 + u ρ'(u)) to pair to one with the normalized shape tangent.
-/

noncomputable section
namespace ADM.Quantum.HJ.Mini
open TorusSpace Wheeler Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 850000

def covector (α : ℝ) (v : Fields J) (u : ℝ) : Fields J :=
  Real.exp (-(factor α v u)) • v

def shapeMomentum (α : ℝ) (v : Fields J) (u : ℝ) : Fields J :=
  (jac v u)⁻¹ • horizontal (point α v u) (covector α v u)

def momentum (α P : ℝ) (v : Fields J) (u p : ℝ) : Fields J :=
  scaleMomentum P (point α v u) + p • shapeMomentum α v u

variable (α : ℝ) {v : Fields J} (hv : UnitTensor v)

theorem shapeMomentum_scale (v : Fields J) (u : ℝ) :
    pairing (shapeMomentum α v u) (scaleVector (point α v u)) = 0 := by
  rw [shapeMomentum, map_smul, LinearMap.smul_apply, horizontal_scale, smul_zero]

theorem scaleMomentum_shape (P : ℝ) (v : Fields J) (u : ℝ) :
    pairing (scaleMomentum P (point α v u)) (shapeVector α v u) = 0 := by
  rw [scaleMomentum, map_smul, LinearMap.smul_apply, shape_volume, smul_zero]

include hv

theorem covector_dilation :
    ∀ᶠ u : ℝ in 𝓝 0, pairing (covector α v u) (metricDilation.X (point α v u)) = u := by
  filter_upwards [raw_near hv] with u hu
  rw [covector, point_metric α hv, point_field α hv, hu, map_smul pairing, LinearMap.smul_apply,
    map_smul, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul,
    map_add, map_smul, hv.centered, hv.norm, zero_add, smul_eq_mul, mul_one]

theorem covector_stretch (u : ℝ) :
    pairing (covector α v u) (stretch (factor α v u) v) = 1 := by
  rw [covector, pure_stretch _ hv.pure, map_smul pairing, LinearMap.smul_apply, map_smul,
    smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul, hv.norm]

theorem shapeMomentum_shape :
    ∀ᶠ u : ℝ in 𝓝 0, pairing (shapeMomentum α v u) (shapeVector α v u) = 1 := by
  filter_upwards [covector_dilation α hv, jac_ne v] with u hd hj
  rw [shapeMomentum, map_smul, LinearMap.smul_apply, horizontal, map_sub,
    LinearMap.sub_apply, scaleMomentum_shape, sub_zero, shapeVector, map_add,
    covector_stretch α hv, map_smul, hd, smul_eq_mul, smul_eq_mul,
    mul_comm (rate v u), ← jac, inv_mul_cancel₀ hj]

/-- The pullback of the ADM canonical one-form is exactly P dα + p du for
small u. No relation among P, p, the scale, or the cosmological constant is used. -/
theorem canonical :
    ∀ᶠ u : ℝ in 𝓝 0, ∀ P p dα du : ℝ,
      pairing (momentum α P v u p)
        (dα • scaleVector (point α v u) + du • shapeVector α v u) = P*dα + p*du := by
  filter_upwards [shapeMomentum_shape α hv] with u hu P p dα du
  simp only [momentum, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    scale_canonical, shapeMomentum_scale, scaleMomentum_shape, hu, smul_eq_mul]
  ring

theorem shapeMomentum_zero :
    shapeMomentum α v 0 = Real.exp (-(2*α)) • v := by
  have h := (covector_dilation α hv).self_of_nhds
  rw [shapeMomentum, show jac v 0 = 1 by rw [jac, zero_mul, add_zero], inv_one,
    one_smul, horizontal, scaleVector, map_smul, h, smul_zero, scaleMomentum,
    zero_div, zero_smul, sub_zero, covector, factor_zero]

#print axioms shapeMomentum_scale
#print axioms scaleMomentum_shape
#print axioms covector_dilation
#print axioms covector_stretch
#print axioms shapeMomentum_shape
#print axioms canonical
#print axioms shapeMomentum_zero

end ADM.Quantum.HJ.Mini
