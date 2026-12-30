import ModularTime.EqualSplit

open Set MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
namespace ModularTime.RayModel

def term (z : ℂ) (n : ℕ) (x : ℝ) := (x:ℂ)^n * Complex.exp (z*x)

variable {z : ℂ} (hz : z.re = -1)

theorem power_int (n : ℕ) :
    Integrable (fun x => x^n * Real.exp (-x)) line := by
  have i := Real.GammaIntegral_convergent (show (0:ℝ) < (n:ℝ)+1 by positivity)
  simpa only [add_sub_cancel_right,Real.rpow_natCast,mul_comm,IntegrableOn,line] using i

include hz

theorem size (n : ℕ) (x : ℝ) (p : 0 ≤ x) : ‖term z n x‖ = x^n * Real.exp (-x) := by
  rw [term,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg p,
    Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,hz]
  simp

theorem term_int (n : ℕ) : Integrable (term z n) line := by
  refine (power_int n).mono' (by unfold term; fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x p
  exact (size hz n x (le_of_lt p)).le

theorem decay_term (n : ℕ) : Tendsto (term z n) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).congr'
  filter_upwards [eventually_ge_atTop 0] with x h
  exact (size hz _ _ h).symm

omit hz in
theorem first_term (n : ℕ) : Tendsto (term z (n+1)) (𝓝[>] 0) (𝓝 0) := by
  have h : Continuous (term z (n+1)) := by unfold term;fun_prop
  simpa [term] using (h.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto

end ModularTime.RayModel
end
