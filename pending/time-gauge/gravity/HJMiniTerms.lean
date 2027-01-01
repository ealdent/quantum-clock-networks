import HJMiniCanonical

/-!
# Kinetic and potential limits on the exact volume slice
-/

noncomputable section
namespace ADM.Quantum.HJ.Mini
open TorusSpace Wheeler Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 850000

theorem kinetic_smul (z : Q) (c : ℝ) (v : Fields J) :
    kinetic z (c • v) = c^2 * kinetic z v := by
  simp only [kinetic, map_smul, LinearMap.smul_apply, smul_eq_mul, ← mul_assoc, ← pow_two]

theorem parameter_limit (x : ℝ) :
    Tendsto (fun t : ℝ => t*x) (𝓝[≠] 0) (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => t*x) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_id.mul (continuous_const (y := x))).tendsto (0 : ℝ)
  exact h.mono_left nhdsWithin_le_nhds

variable (α : ℝ) {v : Fields J} (hv : UnitTensor v)
include hv

theorem covector_kinetic (u : ℝ) :
    kinetic (point α v u) (covector α v u) =
      Real.exp (-(3/2) * factor α v u) * kinetic (raw v u) v := by
  rw [covector, kinetic_smul, point, kinetic_rescale _ _ hv.projected hv.pure, ← mul_assoc,
    pow_two, ← Real.exp_add, ← Real.exp_add]
  ring_nf

/-- The exact shape coefficient includes the positive correction from projecting
off the negative volume direction, and the square of the canonical normalization. -/
theorem shape_kinetic :
    ∀ᶠ u : ℝ in 𝓝 0, kinetic (point α v u) (shapeMomentum α v u) =
      ((jac v u)⁻¹)^2 * (Real.exp (-(3/2) * factor α v u) * kinetic (raw v u) v +
        u^2 / (6 * (Real.exp α)^3)) := by
  filter_upwards [covector_dilation α hv] with u hu
  rw [shapeMomentum, kinetic_smul, horizontal_kinetic, covector_kinetic α hv, scaleVector,
    map_smul, hu, smul_eq_mul, point_volume]
  ring

theorem shape_kinetic_limit :
    Tendsto (fun u => kinetic (point α v u) (shapeMomentum α v u)) (𝓝 0)
      (𝓝 (((Real.exp α)^3)⁻¹ * kinetic background v)) := by
  have he := ((factor_limit α v).const_mul (-(3/2) : ℝ)).rexp
  have hk : Tendsto (fun u => kinetic (raw v u) v) (𝓝 0) (𝓝 (kinetic background v)) :=
    kinetic_tendsto background v v
  have hd : Tendsto (fun u : ℝ => u^2 / (6 * (Real.exp α)^3)) (𝓝 0) (𝓝 0) := by
    simpa using (((continuous_id.pow 2).div_const (6 * (Real.exp α)^3)).tendsto (0 : ℝ))
  have h := (((jac_limit v).inv₀ one_ne_zero).pow 2).mul ((he.mul hk).add hd)
  have e : Real.exp (-(3/2) * (2*α)) = ((Real.exp α)^3)⁻¹ := by
    rw [← Real.exp_nat_mul, ← Real.exp_neg]
    push_cast
    ring_nf
  rw [inv_one, one_pow, one_mul, add_zero, e] at h
  exact h.congr' ((shape_kinetic α hv).mono fun _ hu => hu.symm)

omit hv in
theorem shape_potential_limit (v : Fields J) (x : ℝ) :
    Tendsto (fun t : ℝ => (curvature 1).val (point α v (t*x)) / t^2) (𝓝[≠] 0)
      (𝓝 (Real.exp α * (pairing (hessianAt background (curvature 1) (x • v)) (x • v) / 2))) := by
  have he := (((factor_limit α v).comp (parameter_limit x)).const_mul (1/2 : ℝ)).rexp
  rw [show (1/2 : ℝ) * (2*α) = α by ring] at he
  have h := he.mul (curvature_limit curvature_stationary (x • v))
  apply h.congr'
  filter_upwards [] with t
  simp only [Function.comp_apply, point, finite_weight _ _ (scale_curvature 1),
    raw_smul, mul_div_assoc]

#print axioms kinetic_smul
#print axioms covector_kinetic
#print axioms shape_kinetic
#print axioms shape_kinetic_limit
#print axioms shape_potential_limit

end ADM.Quantum.HJ.Mini
