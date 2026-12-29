import ProfilesReadings
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Equal reading distributions, perfectly distinct coherent outcomes

The profiles one and exp(2π i d) are normalized and have the same
distribution for every threshold of the second reading. Projection
onto the constant profile separates them with certainty, and fails
to commute with the threshold bisecting the interval.
-/

noncomputable section
namespace RelativeProfiles
open MeasureTheory Filter Set Relational
open scoped InnerProductSpace Topology ComplexConjugate

def frequency : ℂ := 2 * Real.pi * Complex.I
def wave (d : ℝ) := Complex.exp (frequency * d)

theorem wave_deriv (d : ℝ) : HasDerivAt wave (frequency * wave d) d := by
  have h := ((hasDerivAt_id' d).ofReal_comp.const_mul frequency).cexp
  exact h.congr_deriv (by unfold wave; simp; ring)

theorem wave_diff : Differentiable ℝ wave := fun d => (wave_deriv d).differentiableAt
def winding : H := packet wave wave_diff

theorem winding_modulus : ∀ᵐ x ∂ν, ‖winding x‖ = 1 := by
  filter_upwards [packet_ae wave wave_diff] with x hx
  show ‖packet wave wave_diff x‖ = 1
  rw [hx, wave, Complex.norm_exp]
  simp [frequency, -Complex.ofReal_exp]

theorem winding_unit : ‖winding‖ = 1 := unit_of_modulus winding_modulus

theorem wave_mean : ∫ d, wave d ∂ν = 0 := by
  have h : ∫ d in (0 : ℝ)..1, frequency * wave d = wave 1 - wave 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun d _ => wave_deriv d)
      ((continuous_const.mul wave_diff.continuous).intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc, integral_const_mul,
    show wave 1 = 1 by simp [wave, frequency, Complex.exp_two_pi_mul_I],
    show wave 0 = 1 by simp [wave], sub_self] at h
  exact (mul_eq_zero.mp h).resolve_left
    (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero)

theorem orthogonal : ⟪flat, winding⟫_ℂ = 0 := by
  rw [L2.inner_def, ← wave_mean]
  apply integral_congr_ae
  filter_upwards [flat_ae, packet_ae wave wave_diff] with x hx hy
  show ⟪flat x, packet wave wave_diff x⟫_ℂ = _
  simp [hx, hy, RCLike.inner_apply]

/-- The second half requires access to a coherent observable. A restriction
    to threshold probabilities would make the two profiles indistinguishable. -/
theorem phase_sensitive :
    (∀ t c, probability t c flat = probability t c winding) ∧
    ‖project flat flat‖ ^ 2 = 1 ∧ ‖project flat winding‖ ^ 2 = 0 := by
  refine ⟨fun t c => (flat_cdf t c).trans (cdf winding_modulus t c).symm, ?_, ?_⟩
  · rw [project_self, flat_unit, one_pow]
  · rw [project_at, orthogonal, zero_div, zero_smul, norm_zero, zero_pow two_ne_zero]

/-- The two physical projections disagree in the two orders already on
    the constant profile, for every first reading. -/
theorem noncommuting (t : ℝ) :
    project flat (read t (t + 1 / 2) flat) ≠ read t (t + 1 / 2) (project flat flat) := by
  let y := read t (t + 1 / 2) flat
  have half : ‖y‖ ^ 2 = 1 / 2 := by
    have p := flat_cdf t (t + 1/2)
    rw [probability, flat_unit, one_pow, div_one, clip, add_sub_cancel_left] at p
    norm_num at p
    exact p
  have e : ⟪y, flat⟫_ℂ = ⟪y, y⟫_ℂ := by
    unfold y
    rw [symmetric, symmetric t _ flat (read _ _ flat), sharp]
  intro h
  rw [project_self] at h
  have n : ‖project flat y‖ ^ 2 = 1 / 2 := (congrArg (fun z : H => ‖z‖ ^ 2) h).trans half
  rw [project_norm, e, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _), half, flat_unit] at n
  norm_num at n

#print axioms winding_unit
#print axioms phase_sensitive
#print axioms noncommuting
end RelativeProfiles
