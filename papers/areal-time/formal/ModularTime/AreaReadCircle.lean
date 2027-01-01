import ModularTime.AreaGridGeometry

/-! Normalized angle and the basic orthogonality used in the
finite-block converse. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Read
open Real MeasureTheory Set Finset
set_option maxHeartbeats 1150000

def circle : Measure ℝ :=
  ENNReal.ofReal (1/(2*π)) • volume.restrict (Ioc (-π) π)

instance : IsProbabilityMeasure circle where
  measure_univ := by
    rw [circle,Measure.smul_apply,Measure.restrict_apply_univ,volume_Ioc,
      smul_eq_mul,← ENNReal.ofReal_mul (by positivity),show π - -π = 2*π by ring,
      one_div,inv_mul_cancel₀ (by positivity),ENNReal.ofReal_one]

theorem circle_support : ∀ᵐ x ∂circle, x ∈ Ioc (-π) π := by
  unfold circle
  exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ioc) _

variable {E : Type*} [NormedAddCommGroup E]

theorem circle_int {f : ℝ → E} (hf : Continuous f) :
    Integrable f circle :=
  (hf.integrableOn_Ioc (a := -π) (b := π) (μ := volume)).smul_measure ENNReal.ofReal_ne_top

theorem circle_mean [NormedSpace ℝ E] [CompleteSpace E] {g f : ℝ → E}
    (hf : Continuous f) (hd : ∀ x, HasDerivAt g (f x) x) :
    (∫ x, f x ∂circle) = (1/(2*π)) • (g π-g (-π)) := by
  rw [circle,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),
    ← intervalIntegral.integral_of_le (show -π ≤ π by linarith [pi_pos]),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (hf.intervalIntegrable _ _)]

theorem circle_variance : (∫ t, t^2 ∂circle) = π^2/3 := by
  rw [circle_mean (g := fun t => t^3/3) (by fun_prop) (fun t => by
    convert (hasDerivAt_pow 3 t).div_const 3 using 1
    norm_num),smul_eq_mul]
  field_simp
  ring

def harmonic (k : ℤ) (t : ℝ) := rotate (k*t)

theorem harmonic_cont (k : ℤ) : Continuous (harmonic k) := by
  unfold harmonic rotate
  fun_prop

theorem harmonic_zero (t : ℝ) : harmonic 0 t = 1 := by simp [harmonic,rotate]

theorem harmonic_endpoint (k : ℤ) : harmonic k π = harmonic k (-π) := by
  apply Complex.ext
  · simp [harmonic,rotate_re]
  · have h (t : ℝ) : (rotate t).im = sin (-t) := Complex.exp_ofReal_mul_I_im _
    simp [harmonic,h,sin_int_mul_pi]

theorem harmonic_zero_mean (k : ℤ) (hk : k ≠ 0) :
    (∫ t, harmonic k t ∂circle) = 0 := by
  let z : ℂ := -↑k * Complex.I
  have hz : z ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (by exact_mod_cast hk)) Complex.I_ne_zero
  have hd (t : ℝ) : HasDerivAt (fun s => harmonic k s / z) (harmonic k t) t := by
    have h := (((((hasDerivAt_id' t).const_mul (k:ℝ)).neg).ofReal_comp).mul_const
      Complex.I).cexp
    convert h.div_const z using 1
    simp only [harmonic,rotate,Pi.neg_apply,mul_one,Complex.ofReal_neg,
      Complex.ofReal_intCast]
    exact (mul_div_cancel_right₀ _ hz).symm
  rw [circle_mean (harmonic_cont _) hd,harmonic_endpoint,sub_self,smul_zero]

theorem harmonic_mean (k : ℤ) :
    (∫ t, harmonic k t ∂circle) = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · simp [hk,harmonic_zero]
  exact harmonic_zero_mean k hk

end ModularTime.Gowdy.HistoryReader.Read
