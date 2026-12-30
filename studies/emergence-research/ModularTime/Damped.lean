import ModularTime.SumKernel

open Set MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
namespace ModularTime.RayModel

variable {f : ℝ → ℂ} {A z : ℂ}

def unit (f : ℝ → ℂ) : Prop := ∫ x, ‖f x‖^2 ∂line = 1

theorem active (m : unit f) : ¬ ∀ᵐ x ∂line, f x = 0 := by
  intro a
  apply one_ne_zero (α := ℝ)
  rw [← show (∫ x, ‖f x‖^2 ∂line) = 1 from m]
  apply integral_eq_zero_of_ae
  filter_upwards [a] with x h
  simp [h]

theorem mass_eq (m : unit f) (p : ∀ᵐ x ∂line, f x = A * Complex.exp (z*x)) :
    ‖A‖^2 * (∫ x, Real.exp (2*z.re*x) ∂line) = 1 := by
  rw [← integral_const_mul]
  refine Eq.trans (integral_congr_ae ?_) m
  filter_upwards [p] with x h
  rw [h,norm_mul,mul_pow,Complex.norm_exp,Complex.mul_re]
  simp only [Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  rw [sq (Real.exp _),← Real.exp_add]
  ring_nf

theorem decays (m : unit f) (p : ∀ᵐ x ∂line, f x = A * Complex.exp (z*x)) :
    z.re < 0 := by
  by_contra! r
  have i : Integrable (fun x => Real.exp (2*z.re*x)) line := by
    by_contra b
    have v := mass_eq m p
    rw [integral_undef b,mul_zero] at v
    exact zero_ne_one v
  have k : Integrable (fun _ => (1:ℝ)) line := by
    apply i.mono' aestronglyMeasurable_const
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := 0))]
      with x h
    rw [norm_one,Real.one_le_exp_iff]
    exact mul_nonneg (by positivity) (le_of_lt h)
  haveI := (integrable_const_iff.mp k).resolve_left one_ne_zero
  have v := measure_lt_top line univ
  rw [line,Measure.restrict_apply_univ,Real.volume_Ioi] at v
  exact (lt_irrefl _) v

theorem amplitude (m : unit f) (p : ∀ᵐ x ∂line, f x = A * Complex.exp (z*x)) :
    ‖A‖ = Real.sqrt (-2*z.re) := by
  have e := mass_eq m p
  have k := decays m p
  have b : 2*z.re < 0 := by linarith
  rw [line,integral_exp_mul_Ioi b,mul_zero,Real.exp_zero,← mul_div_assoc,
    div_eq_iff b.ne,one_mul] at e
  rw [show -2*z.re = ‖A‖^2 by linarith,Real.sqrt_sq (norm_nonneg _)]

end ModularTime.RayModel
end
