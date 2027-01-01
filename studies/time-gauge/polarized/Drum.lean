import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/- **From the axis outwards.** The average of a function over the times `τ - ρ cos θ` obeys the equation of waves on a cylinder, where `ρ` is the distance from the axis. -/
namespace Drum
open MeasureTheory Filter Topology Set
open scoped Real

/-- The derivative of an integral over an interval, when everything is continuous. -/
theorem inside {F F' : ℝ → ℝ → ℝ} (cF : ∀ x, Continuous (F x)) (cF' : Continuous fun p : ℝ × ℝ => F' p.1 p.2) (d : ∀ x θ, HasDerivAt (fun x => F x θ) (F' x θ) x) (a b x : ℝ) : HasDerivAt (fun x => ∫ θ in a..b, F x θ) (∫ θ in a..b, F' x θ) x := by
  rw [hasDerivAt_iff_tendsto_slope]
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := x - 1) (b := x + 1)).prod (isCompact_uIcc (a := a) (b := b))).exists_bound_of_continuousOn cF'.continuousOn
  have e : ∀ y, slope (fun x => ∫ θ in a..b, F x θ) x y = ∫ θ in a..b, slope (fun x => F x θ) x y := fun y => by
    simp only [slope_def_field]
    rw [← intervalIntegral.integral_sub ((cF y).intervalIntegrable _ _) ((cF x).intervalIntegrable _ _), ← intervalIntegral.integral_div]
  refine Tendsto.congr (fun y => (e y).symm) ?_
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C) (Eventually.of_forall fun y => ?_) ?_ intervalIntegrable_const (Eventually.of_forall fun θ _ => hasDerivAt_iff_tendsto_slope.mp (d x θ))
  · simp only [slope_def_field]
    exact (((cF y).sub (cF x)).div_const _).aestronglyMeasurable
  · have near : ∀ᶠ y in 𝓝[≠] x, y ∈ Ioo (x - 1) (x + 1) ∧ y ≠ x := by
      filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith : x - 1 < x) (by linarith : x < x + 1)), self_mem_nhdsWithin] with y h1 h2
      exact ⟨h1, h2⟩
    filter_upwards [near] with y hy
    refine Eventually.of_forall fun θ hθ => ?_
    have m := (convex_Icc (x - 1) (x + 1)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun x => F x θ) (f' := fun x => F' x θ) (C := C) (fun z _ => (d z θ).hasDerivWithinAt) (fun z hz => hC (z, θ) ⟨hz, uIoc_subset_uIcc hθ⟩) (show x ∈ Icc (x - 1) (x + 1) by constructor <;> linarith) (Ioo_subset_Icc_self hy.1)
    rw [slope_def_field, norm_div, div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hy.2))]
    exact m

/-- The averages over the half circle, with the weights one, minus the cosine, and the square of the cosine. -/
noncomputable def ring (h : ℝ → ℝ) (ρ τ : ℝ) : ℝ := π⁻¹ * ∫ θ in (0 : ℝ)..π, h (τ - ρ * Real.cos θ)
noncomputable def tilt (h : ℝ → ℝ) (ρ τ : ℝ) : ℝ := π⁻¹ * ∫ θ in (0 : ℝ)..π, -Real.cos θ * h (τ - ρ * Real.cos θ)
noncomputable def bend (h : ℝ → ℝ) (ρ τ : ℝ) : ℝ := π⁻¹ * ∫ θ in (0 : ℝ)..π, Real.cos θ ^ 2 * h (τ - ρ * Real.cos θ)

variable {h h₁ h₂ : ℝ → ℝ}

theorem ring_time (d : ∀ t, HasDerivAt h (h₁ t) t) (c : Continuous h₁) (ρ τ : ℝ) : HasDerivAt (fun τ => ring h ρ τ) (ring h₁ ρ τ) τ := by
  have ch : Continuous h := continuous_iff_continuousAt.mpr fun t => (d t).continuousAt
  refine (inside (F := fun τ θ => h (τ - ρ * Real.cos θ)) (F' := fun τ θ => h₁ (τ - ρ * Real.cos θ)) (fun x => by fun_prop) (by fun_prop) (fun x θ => ?_) 0 π τ).const_mul _
  simpa using (d (x - ρ * Real.cos θ)).comp x ((hasDerivAt_id x).sub_const (ρ * Real.cos θ))

theorem ring_out (d : ∀ t, HasDerivAt h (h₁ t) t) (c : Continuous h₁) (ρ τ : ℝ) : HasDerivAt (fun ρ => ring h ρ τ) (tilt h₁ ρ τ) ρ := by
  have ch : Continuous h := continuous_iff_continuousAt.mpr fun t => (d t).continuousAt
  refine (inside (F := fun ρ θ => h (τ - ρ * Real.cos θ)) (F' := fun ρ θ => -Real.cos θ * h₁ (τ - ρ * Real.cos θ)) (fun x => by fun_prop) (by fun_prop) (fun x θ => ?_) 0 π ρ).const_mul _
  refine ((d (τ - x * Real.cos θ)).comp x (((hasDerivAt_id x).mul_const (Real.cos θ)).const_sub τ)).congr_deriv ?_
  simp [mul_comm]

theorem tilt_out (d : ∀ t, HasDerivAt h (h₁ t) t) (c : Continuous h₁) (ρ τ : ℝ) : HasDerivAt (fun ρ => tilt h ρ τ) (bend h₁ ρ τ) ρ := by
  have ch : Continuous h := continuous_iff_continuousAt.mpr fun t => (d t).continuousAt
  refine (inside (F := fun ρ θ => -Real.cos θ * h (τ - ρ * Real.cos θ)) (F' := fun ρ θ => Real.cos θ ^ 2 * h₁ (τ - ρ * Real.cos θ)) (fun x => by fun_prop) (by fun_prop) (fun x θ => ?_) 0 π ρ).const_mul _
  refine (((d (τ - x * Real.cos θ)).comp x (((hasDerivAt_id x).mul_const (Real.cos θ)).const_sub τ)).const_mul (-Real.cos θ)).congr_deriv ?_
  simp
  ring

/-- **The equation of waves on a cylinder**: `ρ ∂²/∂τ² = ρ ∂²/∂ρ² + ∂/∂ρ`. -/
theorem drum (d : ∀ t, HasDerivAt h₁ (h₂ t) t) (c : Continuous h₂) (ρ τ : ℝ) : ρ * ring h₂ ρ τ = ρ * bend h₂ ρ τ + tilt h₁ ρ τ := by
  have ch : Continuous h₁ := continuous_iff_continuousAt.mpr fun t => (d t).continuousAt
  have p := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := π) (f := fun θ => Real.sin θ * h₁ (τ - ρ * Real.cos θ)) (f' := fun θ => Real.cos θ * h₁ (τ - ρ * Real.cos θ) + ρ * Real.sin θ ^ 2 * h₂ (τ - ρ * Real.cos θ)) (fun θ _ => by
    refine ((Real.hasDerivAt_sin θ).mul ((d (τ - ρ * Real.cos θ)).comp θ (((Real.hasDerivAt_cos θ).const_mul ρ).const_sub τ))).congr_deriv ?_
    simp
    ring) (Continuous.intervalIntegrable (by fun_prop) _ _)
  simp only [Real.sin_pi, Real.sin_zero, zero_mul, sub_zero] at p
  have i1 : IntervalIntegrable (fun θ => Real.cos θ * h₁ (τ - ρ * Real.cos θ)) volume 0 π := Continuous.intervalIntegrable (by fun_prop) _ _
  have i2 : IntervalIntegrable (fun θ => h₂ (τ - ρ * Real.cos θ)) volume 0 π := Continuous.intervalIntegrable (by fun_prop) _ _
  have i3 : IntervalIntegrable (fun θ => Real.cos θ ^ 2 * h₂ (τ - ρ * Real.cos θ)) volume 0 π := Continuous.intervalIntegrable (by fun_prop) _ _
  have e : ∀ θ, Real.cos θ * h₁ (τ - ρ * Real.cos θ) + ρ * Real.sin θ ^ 2 * h₂ (τ - ρ * Real.cos θ) = Real.cos θ * h₁ (τ - ρ * Real.cos θ) + ρ * (h₂ (τ - ρ * Real.cos θ) - Real.cos θ ^ 2 * h₂ (τ - ρ * Real.cos θ)) := fun θ => by
    rw [Real.sin_sq]
    ring
  simp only [e] at p
  rw [intervalIntegral.integral_add i1 ((i2.sub i3).const_mul ρ), intervalIntegral.integral_const_mul, intervalIntegral.integral_sub i2 i3] at p
  have t : ∫ θ in (0 : ℝ)..π, -Real.cos θ * h₁ (τ - ρ * Real.cos θ) = -∫ θ in (0 : ℝ)..π, Real.cos θ * h₁ (τ - ρ * Real.cos θ) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun θ _ => by ring
  rw [ring, bend, tilt, t]
  linear_combination π⁻¹ * p

/-- On the axis the average is the function itself. -/
theorem ring_axis (h : ℝ → ℝ) (τ : ℝ) : ring h 0 τ = h τ := by
  simp only [ring, zero_mul, sub_zero, intervalIntegral.integral_const, smul_eq_mul]
  field_simp

#print axioms inside
#print axioms ring_time
#print axioms ring_out
#print axioms tilt_out
#print axioms drum
#print axioms ring_axis
end Drum
