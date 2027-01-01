import ModularTime.AreaEarlyNicholsonMoment
import ModularTime.AreaEarlyHigh

/-! A third differentiation under the integral yields the
remaining equation for the real covariance. -/
noncomputable section
namespace ModularTime.Gowdy.Early
open Real Set MeasureTheory Filter Topology Cov
set_option maxHeartbeats 1150000

def radialDerivative (z s : ℝ) := -z/√(z^2+s^2)*ray z s

theorem radial_deriv {z : ℝ} (hz : 0 < z) (s : ℝ) :
    HasDerivAt (fun x => ray x s) (radialDerivative z s) z := by
  have hp : 0 < z^2+s^2 := by positivity
  convert ((((hasDerivAt_id' z).pow 2).add_const (s^2)).sqrt hp.ne').neg.exp using 1
  simp only [radialDerivative,ray,Pi.neg_apply,Pi.pow_apply]
  ring

theorem radial_bound (z s : ℝ) : ‖radialDerivative z s‖ ≤ exp (-s) := by
  rw [radialDerivative,norm_mul,norm_eq_abs,abs_div,abs_neg,abs_of_nonneg (sqrt_nonneg _)]
  have hb : |z| ≤ √(z^2+s^2) := le_sqrt_of_sq_le (by rw [sq_abs];exact le_add_of_nonneg_right (sq_nonneg s))
  exact (mul_le_of_le_one_left (norm_nonneg _) (div_le_one_of_le₀ hb
    (sqrt_nonneg _))).trans (ray_bound _ _)

theorem radial_derivative_mass {z : ℝ} (hz : 0 < z) :
    (∫ s in Ioi (0:ℝ), radialDerivative z s) = -z*bessel z := by
  let f := fun t => z*sinh t
  have hd (t : ℝ) (_ : t ∈ Ioi 0) :
      HasDerivWithinAt f (z*cosh t) (Ioi 0) t :=
    ((hasDerivAt_sinh t).const_mul z).hasDerivWithinAt
  have hi : InjOn f (Ioi 0) :=
    fun _ _ _ _ h => sinh_injective (mul_left_cancel₀ hz.ne' h)
  have he : f '' Ioi 0 = Ioi 0 := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact mul_pos hz (sinh_pos_iff.mpr hx)
    intro hy
    refine ⟨rapidity (y/z),?_,?_⟩
    · apply sinh_pos_iff.mp
      rw [sinh_rapidity]
      exact div_pos hy hz
    unfold f
    rw [sinh_rapidity,mul_div_cancel₀ _ hz.ne']
  have ht (t : ℝ) : |z*cosh t| • radialDerivative z (f t) = -z*beam z t := by
    have h0 := cosh_pos t
    have h1 : √(z^2+(z*sinh t)^2) = z*cosh t := by
      rw [← sqrt_sq (mul_pos hz h0).le,mul_pow,mul_pow,cosh_sq]
      ring_nf
    simp only [f,radialDerivative,ray,h1,neg_mul,smul_eq_mul,abs_of_pos (mul_pos hz h0),beam]
    field_simp
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hi (radialDerivative z)
  rw [he] at h
  simp_rw [ht,integral_const_mul] at h
  exact h

theorem kernel_deriv {z : ℝ} (hz : 0 < z) :
    HasDerivAt kernel (-z*bessel z) z := by
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=ray)
    (F':=radialDerivative) (x₀:=z) (half_pos hz)
    (Eventually.of_forall (fun x => (ray_int x).aestronglyMeasurable)) (ray_int z)
    (show Measurable (radialDerivative z) by unfold radialDerivative ray;fun_prop).aestronglyMeasurable
    (Eventually.of_forall fun s x _ => radial_bound x s)
    (integrableOn_exp_neg_Ioi 0) (Eventually.of_forall (fun s x hx => by
      rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hx
      exact radial_deriv (by linarith only [hx.1,hz]) s))).2
  rw [radial_derivative_mass hz] at h
  exact h

end ModularTime.Gowdy.Early
