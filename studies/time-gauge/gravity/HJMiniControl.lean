import HJMiniSymbol

/-!
# Uniform remainder and the rescaled quadratic constraint

The error estimate allows position and momentum to approach zero at
unrelated rates. The neighborhood of allowed position does not depend
on the scale momentum, tensor momentum or cosmological constant.
-/

noncomputable section
namespace ADM.Quantum.HJ.Mini
open TorusSpace Wheeler Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 850000

theorem constraint_rescaled (Λ α P : ℝ) (k : ℕ) (x p : ℝ) :
    24 * (Real.exp α)^3 * constraint Λ α P k x p =
      -P^2 + 48*Λ*(Real.exp α)^6 + 24*p^2 + 6*(Real.exp α)^4*(k : ℝ)^2*x^2 := by
  have h := (Real.exp_pos α).ne'
  unfold constraint baseEnergy
  field_simp
  ring

theorem constraint_zero_iff (Λ α P : ℝ) (k : ℕ) (x p : ℝ) :
    constraint Λ α P k x p = 0 ↔
      P^2 = 48*Λ*(Real.exp α)^6 + 24*p^2 + 6*(Real.exp α)^4*(k : ℝ)^2*x^2 := by
  have h : (24 : ℝ) * (Real.exp α)^3 ≠ 0 := by positivity
  rw [← mul_eq_zero_iff_left h, constraint_rescaled]
  constructor <;> intro he <;> linarith

variable (α : ℝ) (k : ℕ) (b d : ℝ) (hk : 0 < k) (hu : b^2 + d^2 = 1)
include hk hu

theorem potential_error {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ u : ℝ in 𝓝 0,
      |(curvature 1).val (point α (polarizedMode k b d) u) -
        u^2 * (Real.exp α * (k : ℝ)^2 / 4)| ≤ ε * u^2 := by
  have h := mode_potential_limit α k b d hk hu 1
  simp only [mul_one, one_pow] at h
  have he := eventually_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp h ε hε)
  filter_upwards [he] with u hu'
  by_cases hz : u = 0
  · rw [hz, point_zero, curvature_critical_value (scaledOrigin_critical _)]
    simp
  · have hb := hu' hz
    rw [Real.dist_eq, div_sub' (pow_ne_zero 2 hz), abs_div, abs_of_pos (sq_pos_of_ne_zero hz)]
      at hb
    exact ((div_lt_iff₀ (sq_pos_of_ne_zero hz)).mp hb).le

/-- The actual ADM energy on the canonical chart differs from the quadratic
constraint by at most ε times the squared amplitude, uniformly in both
momenta and Λ once the tensor coordinate is sufficiently small. -/
theorem constraint_bound {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ u : ℝ in 𝓝 0, ∀ Λ P p : ℝ,
      |reducedADM Λ α P (polarizedMode k b d) u p - constraint Λ α P k u p| ≤
        ε * (u^2 + p^2) := by
  let v := polarizedMode k b d
  have hK := Metric.tendsto_nhds.mp (mode_kinetic_limit α k b d hk hu) ε hε
  filter_upwards [hK, potential_error α k b d hk hu hε] with u h₁ h₂ Λ P p
  rw [Real.dist_eq] at h₁
  have e : reducedADM Λ α P v u p - constraint Λ α P k u p =
      ((curvature 1).val (point α v u) - u^2 * (Real.exp α * (k : ℝ)^2 / 4)) +
      (kinetic (point α v u) (shapeMomentum α v u) - ((Real.exp α)^3)⁻¹) * p^2 := by
    rw [reducedADM_eq, constraint]
    ring
  unfold v at e
  rw [e, mul_add ε]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · exact h₂
  rw [abs_mul, abs_of_nonneg (sq_nonneg p)]
  exact mul_le_mul_of_nonneg_right h₁.le (sq_nonneg p)

#print axioms constraint_rescaled
#print axioms constraint_zero_iff
#print axioms potential_error
#print axioms constraint_bound

end ADM.Quantum.HJ.Mini
