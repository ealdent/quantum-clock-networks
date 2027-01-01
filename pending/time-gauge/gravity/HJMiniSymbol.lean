import HJMiniTerms

/-!
# The scale and one tensor mode in the classical ADM symbol

The restriction is exact. Its quadratic expansion in tensor position and
momentum is taken at fixed log scale α and fixed canonical momentum P.
-/

noncomputable section
namespace ADM.Quantum.HJ.Mini
open TorusSpace Wheeler Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 850000

/-- The full unit-lapse ADM energy evaluated on the normalized chart. -/
def reducedADM (Λ α P : ℝ) (v : Fields J) (u p : ℝ) : ℝ :=
  classicalADM Λ (point α v u) (momentum α P v u p)

theorem reducedADM_eq (Λ α P : ℝ) (v : Fields J) (u p : ℝ) :
    reducedADM Λ α P v u p = baseEnergy Λ α P +
      (p^2 * kinetic (point α v u) (shapeMomentum α v u) + (curvature 1).val (point α v u)) := by
  have h : pairing (p • shapeMomentum α v u) (scaleVector (point α v u)) = 0 := by
    rw [map_smul, LinearMap.smul_apply, shapeMomentum_scale, smul_zero]
  rw [reducedADM, momentum, exact_split Λ α P _ _ (point_volume α v u) h, kinetic_smul]

theorem reducedADM_zero (Λ α P : ℝ) (v : Fields J) :
    reducedADM Λ α P v 0 0 = baseEnergy Λ α P := by
  rw [reducedADM_eq, point_zero, curvature_critical_value (scaledOrigin_critical _)]
  simp

variable (α : ℝ) (k : ℕ) (b d : ℝ) (hk : 0 < k) (hu : b^2 + d^2 = 1)

include hk hu

theorem mode_kinetic_limit :
    let v := polarizedMode k b d
    Tendsto (fun u => kinetic (point α v u) (shapeMomentum α v u)) (𝓝 0)
      (𝓝 (((Real.exp α)^3)⁻¹)) := by
  have hv := polarized_unit k b d hk hu
  have he : kinetic background (polarizedMode k b d) = 1 := by
    have h : (kernel 1).A background (polarizedMode k b d) = polarizedMode k b d :=
      kernel_traceless (polarization_trace k b d)
    rw [kinetic, h, hv.norm]
  simpa only [he, mul_one] using shape_kinetic_limit α hv

theorem mode_potential_limit (x : ℝ) :
    Tendsto (fun t : ℝ => (curvature 1).val (point α (polarizedMode k b d) (t*x)) / t^2)
      (𝓝[≠] 0) (𝓝 (Real.exp α * (k : ℝ)^2 * x^2 / 4)) := by
  have h := tensor_potential 0 k b d hk hu
  rw [rescale_zero, stretch_polarized, Real.exp_zero, one_smul, zero_div, Real.exp_zero, one_mul] at h
  have he := shape_potential_limit α (polarizedMode k b d) x
  convert he using 2
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  linear_combination -Real.exp α * x^2 * h

/-- The simultaneous position and momentum perturbation is two-sided. -/
theorem quadratic_limit (Λ P x p : ℝ) :
    Tendsto (fun t : ℝ =>
      (reducedADM Λ α P (polarizedMode k b d) (t*x) (t*p) - baseEnergy Λ α P) / t^2)
      (𝓝[≠] 0) (𝓝 (((Real.exp α)^3)⁻¹ * p^2 + Real.exp α * (k : ℝ)^2 * x^2 / 4)) := by
  have ht := ((mode_kinetic_limit α k b d hk hu).comp (parameter_limit x)).mul_const (p^2)
  have h := ht.add (mode_potential_limit α k b d hk hu x)
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hn : t ≠ 0 := ht
  simp only [Function.comp_apply, reducedADM_eq, add_sub_cancel_left, add_div]
  field_simp

/-- The error after subtracting the quadratic constraint is o(t²) on each ray. -/
theorem constraint_limit (Λ P x p : ℝ) :
    Tendsto (fun t : ℝ =>
      (reducedADM Λ α P (polarizedMode k b d) (t*x) (t*p) -
        constraint Λ α P k (t*x) (t*p)) / t^2) (𝓝[≠] 0) (𝓝 0) := by
  have h := (quadratic_limit α k b d hk hu Λ P x p).sub_const
    (((Real.exp α)^3)⁻¹ * p^2 + Real.exp α * (k : ℝ)^2 * x^2 / 4)
  rw [sub_self] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hn : t ≠ 0 := ht
  rw [constraint, div_sub' (pow_ne_zero 2 hn)]
  ring

#print axioms reducedADM_eq
#print axioms reducedADM_zero
#print axioms mode_kinetic_limit
#print axioms mode_potential_limit
#print axioms quadratic_limit
#print axioms constraint_limit

end ADM.Quantum.HJ.Mini
