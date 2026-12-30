import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/- **The geometry at a distance from the axis**, for weak waves. A wave on a cylinder is known everywhere when it is known on the axis: at the distance `ρ` and the time `τ` it is the average of its values on the axis over the times from `τ - ρ` to `τ + ρ`, with a weight that is large at both ends. These are the times that light can link to the event from both sides. -/
namespace Rim
open MeasureTheory Filter Topology Set
open scoped Real

/-- The weight of the instant `t` for the event at the distance `ρ` and the time `τ`. -/
noncomputable def rim (ρ τ t : ℝ) : ℝ := if t ∈ Ioo (τ - ρ) (τ + ρ) then (π * √(ρ ^ 2 - (t - τ) ^ 2))⁻¹ else 0

theorem rim_nonneg (ρ τ t : ℝ) : 0 ≤ rim ρ τ t := by
  rw [rim]
  split_ifs
  · positivity
  · exact le_rfl

/-- **The weight has sharp ends.** -/
theorem rim_outside {ρ τ t : ℝ} (h : τ + ρ < t) : rim ρ τ t = 0 := if_neg fun m => (lt_asymm h m.2).elim

/-- A function that bounds the weight and can be integrated. -/
theorem edge_integrable (ρ τ : ℝ) : IntegrableOn (fun t => (√(ρ + (t - τ)))⁻¹ + (√(ρ - (t - τ)))⁻¹) (Ioc (τ - ρ) (τ + ρ)) := by
  refine intervalIntegral.integrableOn_deriv_of_nonneg (g := fun t => 2 * √(ρ + (t - τ)) - 2 * √(ρ - (t - τ))) (by fun_prop) (fun t ht => ?_) fun t _ => by positivity
  have a : 0 < ρ + (t - τ) := by linarith [ht.1]
  have b : 0 < ρ - (t - τ) := by linarith [ht.2]
  have d1 := (((hasDerivAt_id t).sub_const τ).const_add ρ).sqrt a.ne'
  have d2 := (((hasDerivAt_id t).sub_const τ).const_sub ρ).sqrt b.ne'
  refine ((d1.const_mul 2).sub (d2.const_mul 2)).congr_deriv ?_
  have := Real.sqrt_pos.mpr a
  have := Real.sqrt_pos.mpr b
  simp only [id]
  field_simp
  ring

theorem rim_measurable (ρ τ : ℝ) : Measurable (rim ρ τ) :=
  Measurable.ite measurableSet_Ioo (by fun_prop) measurable_const

theorem rim_small {ρ : ℝ} (r0 : 0 < ρ) (τ t : ℝ) (ht : t ∈ Ioo (τ - ρ) (τ + ρ)) : (√(ρ ^ 2 - (t - τ) ^ 2))⁻¹ ≤ (√(2 * ρ))⁻¹ * ((√(ρ + (t - τ)))⁻¹ + (√(ρ - (t - τ)))⁻¹) := by
  have a : 0 < ρ + (t - τ) := by linarith [ht.1]
  have b : 0 < ρ - (t - τ) := by linarith [ht.2]
  rw [show ρ ^ 2 - (t - τ) ^ 2 = (ρ + (t - τ)) * (ρ - (t - τ)) by ring, Real.sqrt_mul a.le]
  have pa := Real.sqrt_pos.mpr a
  have pb := Real.sqrt_pos.mpr b
  have pc := Real.sqrt_pos.mpr (show 0 < 2 * ρ by linarith)
  have sa := Real.sq_sqrt a.le
  have sb := Real.sq_sqrt b.le
  have sc := Real.sq_sqrt (show 0 ≤ 2 * ρ by linarith)
  have le : √(2 * ρ) ≤ √(ρ + (t - τ)) + √(ρ - (t - τ)) := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    nlinarith [mul_pos pa pb]
  rw [show (√(2 * ρ))⁻¹ * ((√(ρ + (t - τ)))⁻¹ + (√(ρ - (t - τ)))⁻¹) = (√(ρ + (t - τ)) * √(ρ - (t - τ)))⁻¹ * ((√(ρ + (t - τ)) + √(ρ - (t - τ))) / √(2 * ρ)) by field_simp; ring]
  exact le_mul_of_one_le_right (by positivity) ((one_le_div pc).mpr le)

/-- The weight can be integrated. -/
theorem rim_integrable {ρ : ℝ} (r0 : 0 < ρ) (τ : ℝ) : Integrable (rim ρ τ) := by
  have h : IntegrableOn (rim ρ τ) (Ioo (τ - ρ) (τ + ρ)) := by
    refine (((edge_integrable ρ τ).mono_set Ioo_subset_Ioc_self).const_mul (π⁻¹ * (√(2 * ρ))⁻¹)).mono' (rim_measurable ρ τ).aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun t ht => ?_))
    rw [Real.norm_of_nonneg (rim_nonneg _ _ _), rim, if_pos ht, mul_inv, mul_assoc]
    exact mul_le_mul_of_nonneg_left (rim_small r0 τ t ht) (by positivity)
  refine (integrableOn_iff_integrable_of_support_subset fun t ht => ?_).mp h
  by_contra n
  exact ht (if_neg n)

/-- **The average over the weight is the average over a circle.** Seen from the axis, the point `τ + ρ cos θ` runs over all these times when the angle `θ` runs over a half circle. -/
theorem rim_average {ρ : ℝ} (r0 : 0 < ρ) (τ : ℝ) {h : ℝ → ℝ} (hc : Continuous h) : ∫ t, rim ρ τ t * h t = π⁻¹ * ∫ θ in (0 : ℝ)..π, h (τ - ρ * Real.cos θ) := by
  let g : ℝ → ℝ := fun t => rim ρ τ t * h t
  have im : (fun θ => τ - ρ * Real.cos θ) '' Ioo 0 π ⊆ Ioo (τ - ρ) (τ + ρ) := by
    rintro _ ⟨θ, hθ, rfl⟩
    have s := Real.sin_pos_of_mem_Ioo hθ
    have c := Real.sin_sq_add_cos_sq θ
    have c1 : Real.cos θ < 1 := by nlinarith [pow_pos s 2]
    have c2 : -1 < Real.cos θ := by nlinarith [pow_pos s 2]
    constructor <;> show _ < _ <;> nlinarith
  have val : ∀ θ ∈ Ioo 0 π, g (τ - ρ * Real.cos θ) * (ρ * Real.sin θ) = π⁻¹ * h (τ - ρ * Real.cos θ) := fun θ hθ => by
    have s := Real.sin_pos_of_mem_Ioo hθ
    have e : ρ ^ 2 - (τ - ρ * Real.cos θ - τ) ^ 2 = (ρ * Real.sin θ) ^ 2 := by
      have c := Real.sin_sq_add_cos_sq θ
      linear_combination (-ρ ^ 2) * c
    show rim ρ τ _ * _ * _ = _
    rw [rim, if_pos (im ⟨θ, hθ, rfl⟩), e, Real.sqrt_sq (by positivity)]
    have := Real.pi_pos
    field_simp
  have gi : Integrable g := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := τ - ρ) (b := τ + ρ)).exists_bound_of_continuousOn hc.continuousOn
    refine ((rim_integrable r0 τ).mul_const C).mono' ((rim_measurable ρ τ).aestronglyMeasurable.mul hc.aestronglyMeasurable) (Eventually.of_forall fun t => ?_)
    rw [norm_mul, Real.norm_of_nonneg (rim_nonneg _ _ _)]
    by_cases ht : t ∈ Ioo (τ - ρ) (τ + ρ)
    · exact mul_le_mul_of_nonneg_left (hC t (Ioo_subset_Icc_self ht)) (rim_nonneg _ _ _)
    · rw [rim, if_neg ht, zero_mul, zero_mul]
  let Φ : ℝ → ℝ := fun x => ∫ t in (τ - ρ)..x, g t
  have Φc : Continuous Φ := intervalIntegral.continuous_primitive (fun a b => gi.intervalIntegrable) _
  have Φd : ∀ x ∈ Ioo (τ - ρ) (τ + ρ), HasDerivAt Φ (g x) x := fun x hx => by
    refine intervalIntegral.integral_hasDerivAt_right gi.intervalIntegrable gi.aestronglyMeasurable.stronglyMeasurableAtFilter ?_
    have pos : 0 < ρ ^ 2 - (x - τ) ^ 2 := by nlinarith [hx.1, hx.2]
    have c : ContinuousAt (fun t => (π * √(ρ ^ 2 - (t - τ) ^ 2))⁻¹ * h t) x := by
      refine ContinuousAt.mul (ContinuousAt.inv₀ (by fun_prop) ?_) hc.continuousAt
      have := Real.sqrt_pos.mpr pos
      positivity
    refine c.congr ?_
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    show _ = rim ρ τ t * h t
    rw [rim, if_pos ht]
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le Real.pi_pos.le (f := fun θ => Φ (τ - ρ * Real.cos θ)) (f' := fun θ => π⁻¹ * h (τ - ρ * Real.cos θ)) (by fun_prop) (fun θ hθ => by
      have d := ((Real.hasDerivAt_cos θ).const_mul ρ).const_sub τ
      refine ((Φd _ (im ⟨θ, hθ, rfl⟩)).comp θ d).congr_deriv (Eq.trans ?_ (val θ hθ))
      show g _ * -(ρ * -Real.sin θ) = g _ * (ρ * Real.sin θ)
      ring) (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_const_mul] at key
  rw [key]
  show ∫ t, g t = Φ (τ - ρ * Real.cos π) - Φ (τ - ρ * Real.cos 0)
  rw [Real.cos_zero, Real.cos_pi, mul_one, mul_neg_one, sub_neg_eq_add]
  show ∫ t, g t = (∫ t in (τ - ρ)..(τ + ρ), g t) - ∫ t in (τ - ρ)..(τ - ρ), g t
  rw [intervalIntegral.integral_same, sub_zero, intervalIntegral.integral_of_le (by linarith)]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_).symm
  show rim ρ τ t * h t = 0
  rw [rim, if_neg fun m => ht (Ioo_subset_Ioc_self m), zero_mul]

/-- The whole weight is one. -/
theorem rim_total {ρ : ℝ} (r0 : 0 < ρ) (τ : ℝ) : ∫ t, rim ρ τ t = 1 := by
  have := rim_average r0 τ (h := fun _ => 1) continuous_const
  simp only [mul_one, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at this
  rw [this, inv_mul_cancel₀ Real.pi_ne_zero]

#print axioms rim_nonneg
#print axioms rim_outside
#print axioms edge_integrable
#print axioms rim_measurable
#print axioms rim_small
#print axioms rim_integrable
#print axioms rim_average
#print axioms rim_total
end Rim
