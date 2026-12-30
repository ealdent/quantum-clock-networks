import ModularTime.PhaseMean

namespace ModularTime.Orientation
open Real Set MeasureTheory Filter Topology
open scoped ComplexConjugate
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X : Ω → ℝ} {d h : ℝ}

theorem mul_sinc (x : ℝ) : x * sinc x = sin x := by
  by_cases q : x=0
  · simp [q]
  rw [sinc_of_ne_zero q,mul_div_cancel₀ _ q]

def tangent (μ : Measure Ω) (X : Ω → ℝ) (t : ℝ) :=
  ∫ x, X x * sinc (t*X x) ∂μ

omit [IsProbabilityMeasure μ] in
theorem slope_tendsto (hx : Measurable X) (hi : Integrable X μ) :
    Tendsto (tangent μ X) (𝓝[>] 0) (𝓝 (∫ x, X x ∂μ)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun x => |X x|)
  · refine Eventually.of_forall fun t =>
      (hx.mul (continuous_sinc.measurable.comp (measurable_const.mul hx))).aestronglyMeasurable
  · refine Eventually.of_forall fun t => Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_sinc_le_one _)
  · exact hi.abs
  · refine Eventually.of_forall fun x => ?_
    have c : Continuous (fun t => X x * sinc (t*X x)) :=
      continuous_const.mul (continuous_sinc.comp (continuous_id.mul continuous_const))
    simpa [ContinuousWithinAt] using c.continuousWithinAt (x := 0) (s := Ioi (0:ℝ))

theorem tangent_exact (μ : Measure Ω) [IsProbabilityMeasure μ] (hx : Measurable X) (t : ℝ) :
    (spec μ X t).arg * (‖spec μ X t‖ * sinc (spec μ X t).arg) = t * tangent μ X t := by
  rw [mul_left_comm, mul_sinc, Complex.norm_mul_sin_arg, imaginary μ hx, tangent,
    ← integral_const_mul]
  simp_rw [← mul_assoc,mul_sinc]

theorem arg_limit (hx : Measurable X) (hi : Integrable X μ) :
    Tendsto (fun t => (spec μ X t).arg/t) (𝓝[>] 0) (𝓝 (∫ x, X x ∂μ)) := by
  let F := spec μ X
  have c := (spec_c μ hx).continuousAt (x := 0)
  have j : ContinuousAt (fun t => (F t).arg) 0 :=
    (Complex.continuousAt_arg (by simp [F,spec_zero])).comp c
  have g : Tendsto (fun t => ‖F t‖*sinc (F t).arg) (𝓝[>] 0) (𝓝 1) := by
    have u : ContinuousAt (fun t => ‖F t‖*sinc (F t).arg) 0 :=
      c.norm.mul (continuous_sinc.continuousAt.comp j)
    simpa [ContinuousWithinAt,F,spec_zero] using u.continuousWithinAt (s := Ioi (0:ℝ))
  have a := (slope_tendsto hx hi).div g one_ne_zero
  rw [div_one] at a
  refine a.congr' ?_
  filter_upwards [self_mem_nhdsWithin,g.eventually_ne one_ne_zero] with t ht ht'
  have z : 0 < t := ht
  apply (div_eq_div_iff ht' z.ne').mpr
  exact (mul_comm _ t).trans (tangent_exact μ hx t).symm

theorem phase_line (hx : Measurable X) (low : 0 ≤ᶠ[ae μ] X)
    (hd : 0 < d) (real : ∀ t ∈ Ioc 0 d, (triangle (spec μ X) t).im = 0) :
    Integrable X μ ∧ ∃ b > 0, ∀ t ∈ Ioc 0 b, (spec μ X t).arg = (∫ x, X x ∂μ)*t := by
  obtain ⟨b,p,e⟩ := scale (spec_c μ hx) (spec_zero μ X) hd real
  have hi : Integrable X μ := by
    apply finite_mean hx low (show 0 ≤ 2*π/b by positivity) p
    intro t ht
    have a := bounded (g := fun s => (spec μ X s).arg) e p
      (fun _ => Complex.abs_arg_le_pi _) ht.1 ht.2
    rw [← Complex.norm_mul_sin_arg, abs_mul, abs_norm]
    exact (mul_le_of_le_one_left (abs_nonneg _) (spec_norm μ X t)).trans
      (abs_sin_le_abs.trans a)
  exact ⟨hi,b,p,fun _ ht => linear (g := fun s => (spec μ X s).arg) e
    (arg_limit hx hi) ht.1 ht.2⟩

end
end ModularTime.Orientation
