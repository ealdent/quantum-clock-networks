import ModularTime.AreaOrbitDiagonal
import ModularTime.AreaInstantCurve

/-! Positive kernel for the derivative with respect to log area.
This section starts from the elementary integral obtained from
the modified Bessel representation. -/
noncomputable section
namespace ModularTime.Gowdy.Early
open Real Set MeasureTheory Filter Topology
set_option maxHeartbeats 1450000

def ray (z s : ℝ) := exp (-√(z^2+s^2))
def kernel (z : ℝ) := ∫ s in Ioi (0:ℝ), ray z s

theorem ray_pos (z s : ℝ) : 0 < ray z s := exp_pos _

theorem ray_bound (z s : ℝ) : ‖ray z s‖ ≤ exp (-s) := by
  rw [norm_eq_abs,abs_of_pos (ray_pos z s),ray,exp_le_exp,neg_le_neg_iff]
  exact le_sqrt_of_sq_le (by linarith only [sq_nonneg z])

theorem ray_int (z : ℝ) : IntegrableOn (ray z) (Ioi 0) := by
  exact (integrableOn_exp_neg_Ioi 0).mono'
    (show Continuous (ray z) by unfold ray;fun_prop).aestronglyMeasurable
    (Eventually.of_forall (ray_bound z))

theorem kernel_cont : Continuous kernel := by
  apply continuous_of_dominated (F:=ray) _ _ (integrableOn_exp_neg_Ioi 0)
  · filter_upwards with s
    unfold ray; fun_prop
  · exact fun z => (show Continuous (ray z) by unfold ray;fun_prop).aestronglyMeasurable
  exact fun z => Eventually.of_forall (ray_bound z)

theorem kernel_zero : kernel 0 = 1 := by
  calc
    _ = ∫ s in Ioi (0:ℝ), exp (-s) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with s hs
      rw [ray,zero_pow (by decide : 2 ≠ 0),zero_add,sqrt_sq (le_of_lt hs)]
    _ = 1 := by rw [integral_exp_neg_Ioi,neg_zero,exp_zero]

theorem kernel_anti : AntitoneOn kernel (Ici 0) := by
  intro x hx z _ hxz
  apply integral_mono_ae (ray_int z) (ray_int x)
  filter_upwards with s
  rw [ray,ray,exp_le_exp,neg_le_neg_iff]
  exact sqrt_le_sqrt (add_le_add (pow_le_pow_left₀ hx hxz 2) le_rfl)

theorem kernel_lower (z : ℝ) : exp (-|z|) ≤ kernel z := by
  have hi : IntegrableOn (fun s => exp (-|z|)*exp (-s)) (Ioi (0:ℝ)) :=
    (integrableOn_exp_neg_Ioi 0).const_mul _
  calc
    _ = ∫ s in Ioi (0:ℝ), exp (-|z|)*exp (-s) := by
      rw [integral_const_mul,integral_exp_neg_Ioi,neg_zero,exp_zero,mul_one]
    _ ≤ kernel z := by
      apply integral_mono_ae hi (ray_int z)
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with s hs
      have hs' : 0 < s := hs
      rw [← exp_add,ray,exp_le_exp,← neg_add,neg_le_neg_iff]
      exact sqrt_le_iff.mpr ⟨by positivity,
        by nlinarith only [sq_abs z,mul_nonneg (abs_nonneg z) hs'.le]⟩

theorem kernel_upper (z : ℝ) : kernel z ≤ 2*exp (-z/2) := by
  have hr := (show -(1:ℝ)/2 < 0 by norm_num)
  have hi : IntegrableOn (fun s => exp (-z/2)*exp ((-1/2)*s)) (Ioi (0:ℝ)) :=
    (integrableOn_exp_mul_Ioi hr 0).const_mul _
  calc
    _ ≤ ∫ s in Ioi (0:ℝ), exp (-z/2)*exp ((-1/2)*s) := by
      apply integral_mono_ae (ray_int z) hi
      filter_upwards with s
      rw [← exp_add,ray,exp_le_exp]
      have h1 : z ≤ √(z^2+s^2) := le_sqrt_of_sq_le (by linarith only [sq_nonneg s])
      have h2 : s ≤ √(z^2+s^2) := le_sqrt_of_sq_le (by linarith only [sq_nonneg z])
      linarith only [h1,h2]
    _ = _ := by rw [integral_const_mul,integral_exp_mul_Ioi hr,mul_zero,exp_zero];ring

end ModularTime.Gowdy.Early
