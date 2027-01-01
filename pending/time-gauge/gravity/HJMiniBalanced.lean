import HJMiniLongitudinal

/-!
# A canonical momentum satisfying every spatial constraint

Before the volume projection and canonical normalization, add u times
the mean-zero longitudinal profile to the mode covector. The new term is
orthogonal to both coordinate tangents. Its response to any shift cancels
the entire quadratic source, including at nonzero position and momentum.
-/

noncomputable section
namespace ADM.Quantum.HJ.Mini
open TorusSpace Wheeler Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 950000

def balancedCovector (α : ℝ) (k : ℕ) (b d u : ℝ) : Fields J :=
  let v := polarizedMode k b d
  Real.exp (-(factor α v u)) • (v + u • longitudinal k)

def balancedShape (α : ℝ) (k : ℕ) (b d u : ℝ) : Fields J :=
  let v := polarizedMode k b d
  (jac v u)⁻¹ • horizontal (point α v u) (balancedCovector α k b d u)

def balancedMomentum (α P : ℝ) (k : ℕ) (b d u p : ℝ) : Fields J :=
  scaleMomentum P (point α (polarizedMode k b d) u) + p • balancedShape α k b d u

variable (α : ℝ) (k : ℕ) (b d : ℝ)

theorem balanced_pair (u : ℝ) (w : Fields J) :
    let v := polarizedMode k b d
    pairing (balancedCovector α k b d u) (Real.exp (factor α v u) • w) =
      pairing v w + u * pairing (longitudinal k) w := by
  dsimp only [balancedCovector]
  rw [map_smul pairing, LinearMap.smul_apply, map_smul, smul_smul,
    ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul, map_add,
    LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]

theorem balanced_scale (u : ℝ) :
    pairing (balancedShape α k b d u) (scaleVector (point α (polarizedMode k b d) u)) = 0 := by
  dsimp only [balancedShape]
  rw [map_smul, LinearMap.smul_apply, horizontal_scale, smul_zero]

theorem balanced_zero :
    balancedShape α k b d 0 = shapeMomentum α (polarizedMode k b d) 0 := by
  simp only [balancedShape, balancedCovector, zero_smul, add_zero, shapeMomentum, covector]

variable (hk : 0 < k) (hu : b^2+d^2 = 1)
include hk hu

theorem balanced_dilation :
    ∀ᶠ u : ℝ in 𝓝 0, pairing (balancedCovector α k b d u)
      (metricDilation.X (point α (polarizedMode k b d) u)) = u := by
  have hv := polarized_unit k b d hk hu
  filter_upwards [raw_near hv] with u h
  rw [point_metric α hv, point_field α hv, h, balanced_pair]
  simp only [map_add, map_smul, hv.centered, hv.norm, longitudinal_centered k hk,
    longitudinal_mode, smul_eq_mul, mul_one, mul_zero, zero_add, add_zero]

theorem balanced_stretch (u : ℝ) :
    let v := polarizedMode k b d
    pairing (balancedCovector α k b d u) (stretch (factor α v u) v) = 1 := by
  dsimp only
  rw [stretch_polarized, balanced_pair, longitudinal_mode, mul_zero, add_zero,
    (polarized_unit k b d hk hu).norm]

theorem balanced_shape :
    ∀ᶠ u : ℝ in 𝓝 0, pairing (balancedShape α k b d u)
      (shapeVector α (polarizedMode k b d) u) = 1 := by
  filter_upwards [balanced_dilation α k b d hk hu, jac_ne (polarizedMode k b d)] with u hd hj
  dsimp only [balancedShape]
  rw [map_smul, LinearMap.smul_apply, horizontal, map_sub, LinearMap.sub_apply,
    scaleMomentum_shape, sub_zero, shapeVector, map_add, balanced_stretch α k b d hk hu,
    map_smul, hd, smul_eq_mul, smul_eq_mul, mul_comm (rate _ u), ← jac, inv_mul_cancel₀ hj]

theorem balanced_canonical :
    let v := polarizedMode k b d
    ∀ᶠ u : ℝ in 𝓝 0, ∀ P p dα du : ℝ,
      pairing (balancedMomentum α P k b d u p)
        (dα • scaleVector (point α v u) + du • shapeVector α v u) = P*dα + p*du := by
  dsimp only
  filter_upwards [balanced_shape α k b d hk hu] with u he P p dα du
  simp only [balancedMomentum, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    scale_canonical, balanced_scale, scaleMomentum_shape, he, smul_eq_mul]
  ring

theorem balanced_covector_spatial :
    ∀ᶠ u : ℝ in 𝓝 0, ∀ X : Vec R,
      pairing (balancedCovector α k b d u) ((tangent X).X (point α (polarizedMode k b d) u)) = 0 := by
  have hv := polarized_unit k b d hk hu
  filter_upwards [raw_near hv] with u h X
  rw [← liePacked_point, point_field α hv, h, map_smul (liePacked X),
    balanced_pair, map_add (liePacked X), map_smul (liePacked X), liePacked_point,
    map_add, map_add, map_smul, map_smul, longitudinal_lie_mode,
    longitudinal_lie_background, shift_source k b d hu]
  rw [background, polarizedMode_shift, smul_zero, add_zero, zero_add, smul_eq_mul, mul_neg,
    neg_add_cancel]

/-- Exactly zero on every spatial shift, with no truncation of this equation. -/
theorem balanced_spatial :
    ∀ᶠ u : ℝ in 𝓝 0, ∀ (P p : ℝ) (X : Vec R),
      pairing (balancedMomentum α P k b d u p)
        ((tangent X).X (point α (polarizedMode k b d) u)) = 0 := by
  filter_upwards [balanced_covector_spatial α k b d hk hu] with u he P p X
  simp only [balancedMomentum, balancedShape, horizontal, map_add, map_sub, map_smul,
    LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    scaleMomentum_spatial, he X, sub_zero, smul_zero, add_zero]

#print axioms balanced_pair
#print axioms balanced_scale
#print axioms balanced_zero
#print axioms balanced_dilation
#print axioms balanced_stretch
#print axioms balanced_shape
#print axioms balanced_canonical
#print axioms balanced_covector_spatial
#print axioms balanced_spatial

end ADM.Quantum.HJ.Mini
