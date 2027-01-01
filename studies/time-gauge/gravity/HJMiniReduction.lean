import HJMiniBalancedKinetic

/-!
# Controlled one-mode restriction with the exact spatial constraint

The normal equation here is the unit-lapse energy, not an equation for
every lapse. The estimate holds for every Λ and both momenta in one
neighborhood of the tensor position u = 0 at fixed scale and polarization.
-/

noncomputable section
namespace ADM.Quantum.HJ.Mini
open TorusSpace Wheeler Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 950000

variable (α : ℝ) (k : ℕ) (b d : ℝ) (hk : 0 < k) (hu : b^2+d^2 = 1)
include hk hu

theorem balanced_quadratic_limit (Λ P x p : ℝ) :
    Tendsto (fun t : ℝ =>
      (balancedADM Λ α P k b d (t*x) (t*p) - baseEnergy Λ α P) / t^2)
      (𝓝[≠] 0) (𝓝 (((Real.exp α)^3)⁻¹ * p^2 + Real.exp α * (k : ℝ)^2 * x^2 / 4)) := by
  have ht := ((balanced_kinetic_limit α k b d hk hu).comp (parameter_limit x)).mul_const (p^2)
  have h := ht.add (mode_potential_limit α k b d hk hu x)
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hn : t ≠ 0 := ht
  simp only [Function.comp_apply, balancedADM_eq, add_sub_cancel_left, add_div]
  field_simp

theorem balanced_constraint_limit (Λ P x p : ℝ) :
    Tendsto (fun t : ℝ =>
      (balancedADM Λ α P k b d (t*x) (t*p) -
        constraint Λ α P k (t*x) (t*p)) / t^2) (𝓝[≠] 0) (𝓝 0) := by
  have h := (balanced_quadratic_limit α k b d hk hu Λ P x p).sub_const
    (((Real.exp α)^3)⁻¹ * p^2 + Real.exp α * (k : ℝ)^2 * x^2 / 4)
  rw [sub_self] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hn : t ≠ 0 := ht
  rw [constraint, div_sub' (pow_ne_zero 2 hn)]
  ring

theorem balanced_bound {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ u : ℝ in 𝓝 0, ∀ Λ P p : ℝ,
      |balancedADM Λ α P k b d u p - constraint Λ α P k u p| ≤ ε * (u^2 + p^2) := by
  have hK := Metric.tendsto_nhds.mp (balanced_kinetic_limit α k b d hk hu) ε hε
  filter_upwards [hK, potential_error α k b d hk hu hε] with u h₁ h₂ Λ P p
  rw [Real.dist_eq] at h₁
  have e : balancedADM Λ α P k b d u p - constraint Λ α P k u p =
      ((curvature 1).val (point α (polarizedMode k b d) u) -
        u^2 * (Real.exp α * (k : ℝ)^2 / 4)) +
      (kinetic (point α (polarizedMode k b d) u) (balancedShape α k b d u) -
        ((Real.exp α)^3)⁻¹) * p^2 := by
    rw [balancedADM_eq, constraint]
    ring
  rw [e, mul_add ε]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · exact h₂
  rw [abs_mul, abs_of_nonneg (sq_nonneg p)]
  exact mul_le_mul_of_nonneg_right h₁.le (sq_nonneg p)

/-- One neighborhood simultaneously certifies the geometry, the pulled-back
canonical form, every spatial generator, and the error of the approximate
normal energy. The chart's momentum coordinates may vary independently. -/
theorem fixed_volume_reduction {ε : ℝ} (hε : 0 < ε) :
    let v := polarizedMode k b d
    ∀ᶠ u : ℝ in 𝓝 0,
      let z := point α v u
      jac v u ≠ 0 ∧ volume.val z = (Real.exp α)^3 ∧
      (∀ w : Fields J, HasDerivAt (fun β => pairing w (point β v u).val)
        (pairing w (scaleVector z)) α) ∧
      (∀ w : Fields J, HasDerivAt (fun t => pairing w (point α v t).val)
        (pairing w (shapeVector α v u)) u) ∧
      (∀ P p dα du : ℝ, pairing (balancedMomentum α P k b d u p)
        (dα • scaleVector z + du • shapeVector α v u) = P*dα + p*du) ∧
      (∀ (P p : ℝ) (X : Vec R),
        pairing (balancedMomentum α P k b d u p) ((tangent X).X z) = 0) ∧
      (∀ Λ P p : ℝ, |classicalADM Λ z (balancedMomentum α P k b d u p) -
        constraint Λ α P k u p| ≤ ε * (u^2 + p^2)) := by
  have hv := polarized_unit k b d hk hu
  dsimp only
  filter_upwards [jac_ne (polarizedMode k b d), point_shape_test α hv,
    balanced_canonical α k b d hk hu, balanced_spatial α k b d hk hu,
    balanced_bound α k b d hk hu hε] with u hj ht hc hs hb
  exact ⟨hj, point_volume _ _ _, point_scale_test α hv u, ht, hc, hs, hb⟩

#print axioms balanced_quadratic_limit
#print axioms balanced_constraint_limit
#print axioms balanced_bound
#print axioms fixed_volume_reduction

end ADM.Quantum.HJ.Mini
