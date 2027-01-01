import ModularTime.AreaEarlyKernelDeriv

/-! The log derivative of the slope closes on the same two moments. -/
noncomputable section
namespace ModularTime.Gowdy.Early
open Real Set MeasureTheory Filter Topology Cov
set_option maxHeartbeats 1400000

def change (u y : ℝ) := -(2*exp u*y)^2*bessel (2*exp u*y)*weight y

theorem bessel_nonneg (z : ℝ) : 0 ≤ bessel z :=
  integral_nonneg (fun _ => (exp_pos _).le)

theorem bessel_bound {z : ℝ} (hz : 0 < z) : z^2*bessel z ≤ 4 := by
  have hb : bessel z ≤ ∫ t in Ioi (0:ℝ), first z t :=
    integral_mono (beam_int hz) (convert_ray hz).1
      (fun t => le_mul_of_one_le_left (exp_pos _).le (one_le_cosh t))
  have he : z/2 ≤ exp (z/2) := by linarith only [add_one_le_exp (z/2)]
  calc
    _ ≤ z*kernel z := by
      rw [← (convert_ray hz).2,sq,mul_assoc]
      gcongr
    _ ≤ z*(2*exp (-z/2)) := mul_le_mul_of_nonneg_left (kernel_upper _) hz.le
    _ ≤ 4 := by
      rw [neg_div,exp_neg,← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
      linarith only [he]

theorem change_bound (u : ℝ) {y : ℝ} (hy : 0 < y) : ‖change u y‖ ≤ 4*weight y := by
  have hp : 0 < 2*exp u*y := by positivity
  have hb := bessel_nonneg (2*exp u*y)
  have hw := weight_pos y
  rw [change,neg_mul,neg_mul,norm_neg,norm_eq_abs,abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (bessel_bound hp) hw.le

theorem change_average (u : ℝ) :
    (2/π)*(∫ y in Ioi (0:ℝ), change u y) =
      -2*exp u*(power u-2*exp u*response u) := by
  let f := fun v => atten (ratio u v)*bessel v-weight (ratio u v)*bessel v
  have he (y : ℝ) : change u y = -(2*exp u)^2*f (2*exp u*y) := by
    have hm : y^2*weight y = atten y-weight y := by
      have hp := width_pos y
      rw [atten,weight]
      field_simp
      linarith only [width_sq y]
    have hr : ratio u (2*exp u*y) = y := by unfold ratio;field_simp
    unfold change f
    rw [hr,← sub_mul,← hm]
    ring
  simp_rw [he]
  rw [integral_const_mul,integral_comp_mul_left_Ioi f 0 (by positivity),mul_zero,smul_eq_mul]
  unfold f
  have hi := mult_int weight_cont (fun y => ⟨(weight_pos y).le,weight_le y⟩) u
  rw [integral_sub (atten_int u) hi,weight_scale,power,response,cross]
  field_simp

theorem slope_deriv (u : ℝ) :
    HasDerivAt (fun t => rawSlope (exp t)) (-2*exp u*(power u-2*exp u*response u)) u := by
  have hd (y : ℝ) (hy : 0 < y) (x : ℝ) :
      HasDerivAt (fun t => part (exp t) y) (change x y) x := by
    have hz : 0 < 2*exp x*y := by positivity
    convert ((kernel_deriv hz).comp x (((hasDerivAt_exp x).const_mul 2).mul_const y)).mul_const
      (weight y) using 1
    rw [change]
    ring
  have hm : Measurable (change u) := by
    have hw := weight_cont.measurable
    have hb := bessel_measurable
    unfold change
    fun_prop
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun x y => part (exp x) y) (F':=change) (x₀:=u) zero_lt_one
    (Eventually.of_forall (fun x => (part_int (exp x)).aestronglyMeasurable)) (part_int (exp u))
    hm.aestronglyMeasurable
    ((ae_restrict_mem (μ:=volume) measurableSet_Ioi).mono (fun _ hy x _ => change_bound x hy))
    (weight_int.const_mul 4)
    ((ae_restrict_mem (μ:=volume) measurableSet_Ioi).mono (fun y hy x _ => hd y hy x))).2
  rw [← change_average]
  exact h.const_mul _

end ModularTime.Gowdy.Early
