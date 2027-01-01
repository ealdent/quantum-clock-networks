import GowdyOrbitPackWeight

/-! # Normalized overlap of two finite coherent orbits -/
noncomputable section
namespace ADM.Gowdy.OrbitPack
open MeasureTheory Weyl Physical Renorm Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
open Real (exp)
open Beam (circumference circumference_pos)
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2900
set_option maxRecDepth 3200

/-- The exact positive inner product of the two unit physical vectors. -/
theorem prepared_inner (S : Finset ℕ) (X Y X' Y' : ℕ → ℝ) (r : ℝ) :
    ⟪prepared S X Y r, prepared S X' Y' r⟫_ℂ =
      ((((∫ θ in (0:ℝ)..circumference,
        exp (-r^2 / 4 * distanceSq S X Y X' Y' θ)) / circumference) /
        (weight S X Y r * weight S X' Y' r) : ℝ) : ℂ) := by
  have h := cross S X Y X' Y' r
  rw [← prepared_eq S X Y r, ← prepared_eq S X' Y' r, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul] at h
  have hp := mul_pos (weight_pos S X Y r) (weight_pos S X' Y' r)
  rw [Complex.ofReal_div, eq_div_iff (Complex.ofReal_ne_zero.mpr hp.ne'), mul_comm]
  exact h

variable {S : Finset ℕ} {X Y X' Y' : ℕ → ℝ} {r C ε : ℝ}

theorem weight_product (hr : 1 ≤ r) (hc : budget S X Y ≤ C) (hc' : budget S X' Y' ≤ C) :
    reserve C / r ≤ weight S X Y r * weight S X' Y' r := by
  rcases le_total (weight S X Y r) (weight S X' Y' r) with h|h
  · refine (weight_lower hr hc).trans ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_left h (weight_pos _ _ _ _).le
  refine (weight_lower hr hc').trans ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_right h (weight_pos _ _ _ _).le

/-- Uniform separation of the two classical orbits controls the full integral. -/
theorem mean_upper (r : ℝ) (hsep : ∀ θ, ε ≤ distanceSq S X Y X' Y' θ) :
    (∫ θ in (0:ℝ)..circumference,
      exp (-r^2 / 4 * distanceSq S X Y X' Y' θ)) / circumference ≤ exp (-r^2 * ε / 4) := by
  have h (θ : ℝ) : exp (-r^2 / 4 * distanceSq S X Y X' Y' θ) ≤ exp (-r^2 * ε / 4) := by
    exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left (hsep θ) (sq_nonneg r)])
  have hh := intervalIntegral.integral_mono_on (μ := volume) circumference_pos.le
    ((integrand_cont S X Y X' Y' r).intervalIntegrable _ _)
    (continuous_const (y := exp (-r^2 * ε / 4)) |>.intervalIntegrable _ _)
    (fun θ _ => h θ)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hh
  rw [div_le_iff₀ circumference_pos, mul_comm]
  exact hh

theorem overlap_norm_le (hr : 1 ≤ r) (hc : budget S X Y ≤ C) (hc' : budget S X' Y' ≤ C)
    (hsep : ∀ θ, ε ≤ distanceSq S X Y X' Y' θ) :
    ‖⟪prepared S X Y r, prepared S X' Y' r⟫_ℂ‖ ≤ exp (-r^2 * ε / 4) * (r / reserve C) := by
  have hp := mul_pos (weight_pos S X Y r) (weight_pos S X' Y' r)
  rw [prepared_inner, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (div_pos (cross_pos S X Y X' Y' r) hp)]
  refine (div_le_div_of_nonneg_right (mean_upper r hsep) hp.le).trans ?_
  have hl := div_pos (reserve_pos C) (zero_lt_one.trans_le hr)
  refine (div_le_div_of_nonneg_left (Real.exp_pos _).le hl (weight_product hr hc hc')).trans_eq ?_
  rw [div_div_eq_mul_div, mul_div_assoc]

theorem overlap_le (hr : 1 ≤ r) (hc : budget S X Y ≤ C) (hc' : budget S X' Y' ≤ C)
    (hsep : ∀ θ, ε ≤ distanceSq S X Y X' Y' θ) :
    ‖⟪prepared S X Y r, prepared S X' Y' r⟫_ℂ‖^2 ≤ (exp (-r^2 * ε / 4) * (r / reserve C))^2 :=
  pow_le_pow_left₀ (norm_nonneg _) (overlap_norm_le hr hc hc' hsep) 2

#print axioms prepared_inner
#print axioms weight_product
#print axioms mean_upper
#print axioms overlap_norm_le
#print axioms overlap_le
end ADM.Gowdy.OrbitPack
