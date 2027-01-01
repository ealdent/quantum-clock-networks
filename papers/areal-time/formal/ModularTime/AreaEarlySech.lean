import ModularTime.AreaEarlyEuler
import Mathlib.Analysis.SpecialFunctions.Integrals.LogTrigonometric

/-! Second contribution to the logarithmic Bessel moment. -/
noncomputable section
namespace ModularTime.Gowdy.Early
open Real Set MeasureTheory Filter Topology Cov
set_option maxHeartbeats 1500000

theorem log_cos :
    (∫ x in Ioo (0:ℝ) (π/2), log (cos x)) = -log 2*π/2 := by
  have h := intervalIntegral.integral_comp_sub_left (fun x => log (sin x)) (π / 2)
    (a:=0) (b:=π/2)
  simp only [sin_pi_div_two_sub,sub_zero,sub_self] at h
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le
    (by positivity : (0:ℝ) ≤ π/2),h,integral_log_sin_zero_pi_div_two]

theorem sech_log_moment :
    (∫ t in Ioi (0:ℝ), log (cosh t)/cosh t) = log 2*π/2 := by
  let f := fun t => arctan (sinh t)
  have hd (x : ℝ) (_ : x ∈ Ioi 0) :
      HasDerivWithinAt f (1/cosh x) (Ioi 0) x := by
    apply HasDerivAt.hasDerivWithinAt
    convert (hasDerivAt_arctan _).comp x (hasDerivAt_sinh x) using 1
    have hp := cosh_pos x
    rw [add_comm,← cosh_sq]
    field_simp
  have hi : InjOn f (Ioi 0) :=
    fun _ _ _ _ h => sinh_injective (arctan_injective h)
  have hs : f '' Ioi 0 = Ioo 0 (π/2) := by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨arctan_pos.mpr (sinh_pos_iff.mpr ht),arctan_lt_pi_div_two _⟩
    intro hx
    refine ⟨rapidity (tan x),?_,?_⟩
    · apply sinh_pos_iff.mp
      rw [sinh_rapidity]
      exact tan_pos_of_pos_of_lt_pi_div_two hx.1 hx.2
    unfold f
    rw [sinh_rapidity,arctan_tan (by linarith only [hx.1,pi_pos]) hx.2]
  have he (t : ℝ) :
      |1/cosh t| • log (cos (f t)) = -(log (cosh t)/cosh t) := by
    have hp := cosh_pos t
    unfold f
    rw [abs_of_pos (one_div_pos.mpr hp),smul_eq_mul,cos_arctan,add_comm,← cosh_sq,
      sqrt_sq hp.le,one_div,log_inv]
    ring
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hi
    (fun x => log (cos x))
  rw [hs,log_cos] at h
  simp_rw [he,integral_neg] at h
  linarith only [h]

theorem sech_log_int : IntegrableOn (fun t => log (cosh t)/cosh t) (Ioi (0:ℝ)) :=
  Integrable.of_integral_ne_zero (by
    rw [sech_log_moment]
    have hl := log_pos (by norm_num : (1:ℝ) < 2)
    positivity)

end ModularTime.Gowdy.Early
