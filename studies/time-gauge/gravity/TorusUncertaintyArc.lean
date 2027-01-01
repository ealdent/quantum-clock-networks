import TorusUncertaintyFold
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # An interval estimate from a lattice of missing Fourier coefficients -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Uncertainty
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace Real ENNReal
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000
open scoped Interval
variable {μ : Measure ℝ} [IsFiniteMeasure μ]

private theorem cos_integral (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    (∫ x, Real.cos (t*x) ∂μ) = (charFun μ t).re := by
  have hi : Integrable (fun x : ℝ => Complex.exp (↑(t*x) * Complex.I)) μ := by
    apply (integrable_const (1:ℝ)).mono' (by fun_prop)
    exact ae_of_all _ fun _ => (Complex.norm_exp_ofReal_mul_I _).le
  have he := integral_re hi
  change (∫ x : ℝ, (Complex.exp (↑(t*x)*Complex.I)).re ∂μ) =
    (∫ x : ℝ, Complex.exp (↑(t*x)*Complex.I) ∂μ).re at he
  simp only [Complex.exp_ofReal_mul_I_re] at he
  simpa only [charFun_apply_real,Complex.ofReal_mul] using he

private theorem uniform_cos {k : ℤ} (hk : k ≠ 0) :
    (∫ x in Ioc (0:ℝ) π, Real.cos (k*x)) = 0 := by
  have hn : (k:ℝ) ≠ 0 := by exact_mod_cast hk
  have e : (∫ x in (0:ℝ)..π, Real.cos (k*x)) =
      Real.sin (k*π) / k - Real.sin ((k:ℝ)*0) / k := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun x => Real.sin (k*x) / k)
    · intro x _
      have a := ((((hasDerivAt_id' x).const_mul (k:ℝ)).sin).div_const (k:ℝ))
      simpa only [mul_one,mul_div_cancel_right₀ _ hn] using a
    · exact (show Continuous (fun x : ℝ => Real.cos (k*x)) by fun_prop).intervalIntegrable _ _
  rw [intervalIntegral.integral_of_le Real.pi_pos.le,Real.sin_int_mul_pi,mul_zero,Real.sin_zero,
    sub_self] at e
  exact e

/-- The reference angle is uniform on (0,π], with total mass m. -/
def angleLaw (m : ℝ) := ENNReal.ofReal (m/π) • (volume.restrict (Ioc (0:ℝ) π))

instance (m : ℝ) : IsFiniteMeasure (angleLaw m) :=
  Measure.smul_finite _ ENNReal.ofReal_ne_top

theorem folded_law {r : ℝ}
    (h : ∀ k : ℤ, k ≠ 0 → charFun μ (k*r) = 0) :
    μ.map (fun x => Real.cos (r*x)) = (angleLaw (μ.real univ)).map Real.cos := by
  apply fold_eq (f:=fun x => r*x) (g:=fun x => x) (by fun_prop) continuous_id
  intro k
  simp only [← mul_assoc,cos_integral μ,angleLaw,integral_smul_measure,
    ENNReal.toReal_ofReal (div_nonneg measureReal_nonneg Real.pi_pos.le),smul_eq_mul]
  by_cases hk : k = 0
  · simp only [hk,Int.cast_zero,zero_mul,charFun_zero,Complex.ofReal_re,Real.cos_zero,
      integral_const,smul_eq_mul,mul_one,measureReal_restrict_apply_univ,
      Real.volume_real_Ioc_of_le Real.pi_pos.le,sub_zero]
    exact (div_mul_cancel₀ _ Real.pi_pos.ne').symm
  rw [h k hk,uniform_cos hk,mul_zero,Complex.zero_re]

theorem arc_mass {r b : ℝ} (hr : 0 ≤ r) (hb : 0 ≤ b)
    (h : ∀ k : ℤ, k ≠ 0 → charFun μ (k*r) = 0) :
    μ.real (Icc (-b) b) ≤ (r*b/π) * μ.real univ := by
  have hβ : 0 ≤ r*b := mul_nonneg hr hb
  by_cases hπ : r*b ≤ π
  · have hleft : Icc (-b) b ⊆ (fun x => Real.cos (r*x)) ⁻¹' Ici (Real.cos (r*b)) := by
      intro x hx
      change Real.cos (r*b) ≤ Real.cos (r*x)
      rw [← Real.cos_abs (r*x)]
      refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hπ ?_
      rw [abs_mul,abs_of_nonneg hr]
      exact mul_le_mul_of_nonneg_left (abs_le.mpr hx) hr
    have hright : (Real.cos ⁻¹' Ici (Real.cos (r*b))) ∩ Ioc 0 π = Ioc 0 (r*b) := by
      ext x
      constructor
      · rintro ⟨he,hx⟩
        exact ⟨hx.1,(Real.strictAntiOn_cos.le_iff_ge ⟨hβ,hπ⟩ ⟨hx.1.le,hx.2⟩).mp he⟩
      · intro hx
        exact ⟨Real.cos_le_cos_of_nonneg_of_le_pi hx.1.le hπ hx.2,hx.1,hx.2.trans hπ⟩
    refine (measureReal_mono (μ:=μ) hleft).trans ?_
    rw [← map_measureReal_apply (by fun_prop) measurableSet_Ici,folded_law h,
      map_measureReal_apply Real.continuous_cos.measurable measurableSet_Ici,
      angleLaw,measureReal_ennreal_smul_apply,measureReal_restrict_apply
        (Real.continuous_cos.measurable measurableSet_Ici),hright,
      ENNReal.toReal_ofReal (div_nonneg measureReal_nonneg Real.pi_pos.le),
      Real.volume_real_Ioc_of_le hβ,sub_zero]
    exact le_of_eq (by ring)
  refine (measureReal_mono (μ:=μ) (subset_univ _)).trans ?_
  exact le_mul_of_one_le_left measureReal_nonneg ((one_le_div Real.pi_pos).mpr (le_of_not_ge hπ))

#print axioms folded_law
#print axioms arc_mass
end ADM.Quantum.TorusAtlas.Uncertainty
