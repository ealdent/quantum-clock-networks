import ModularTime.AreaEarlySlope
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Use the integral definitions of K₀ and K₁. The substitution
s=z sinh(t) proves z K₁(z)=kernel z, and also supplies an integrable
dominating function for differentiating K₀. -/
noncomputable section
namespace ModularTime.Gowdy.Early
open Real Set MeasureTheory Filter Topology Cov
set_option maxHeartbeats 1300000
variable {z : ℝ}

def beam (z t : ℝ) := exp (-z*cosh t)
def first (z t : ℝ) := cosh t * beam z t
def bessel (z : ℝ) := ∫ t in Ioi (0:ℝ), beam z t

theorem convert_ray (hz : 0 < z) :
    IntegrableOn (first z) (Ioi 0) ∧
    z * (∫ t in Ioi (0:ℝ), first z t) = kernel z := by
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
  have ht : (fun t => |z*cosh t| • ray z (f t)) = fun t => z*first z t := by
    funext t
    have h0 := cosh_pos t
    have h1 : √(z^2+(z*sinh t)^2) = z*cosh t := by
      rw [← sqrt_sq (mul_pos hz h0).le,mul_pow,mul_pow,cosh_sq]
      ring_nf
    simp only [f,ray,h1,neg_mul,smul_eq_mul,abs_of_pos (mul_pos hz h0),first,beam,mul_assoc]
  have h1 := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd hi (ray z)
  have h2 := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hi (ray z)
  rw [he,ht] at h1 h2
  rw [integral_const_mul] at h2
  refine ⟨?_,h2.symm⟩
  have h := ((h1.mp (ray_int z)).const_mul z⁻¹)
  simpa only [inv_mul_cancel_left₀ hz.ne'] using h

theorem beam_int (hz : 0 < z) : IntegrableOn (beam z) (Ioi 0) := by
  apply (convert_ray hz).1.mono'
    (show Continuous (beam z) by unfold beam; fun_prop).aestronglyMeasurable
  filter_upwards with t
  rw [norm_eq_abs,beam,abs_of_pos (exp_pos _)]
  exact le_mul_of_one_le_left (exp_pos _).le (one_le_cosh _)

theorem bessel_deriv (hz : 0 < z) : HasDerivAt bessel (-(kernel z/z)) z := by
  have hp : 0 < z/2 := by positivity
  have h0 : ∀ᶠ x in 𝓝 z, AEStronglyMeasurable (beam x) (volume.restrict (Ioi (0:ℝ))) :=
    Eventually.of_forall (fun x => (show Continuous (beam x)
      by unfold beam; fun_prop).aestronglyMeasurable)
  have hc : Continuous (fun t => -first z t) := by unfold first beam;fun_prop
  have h1 (t : ℝ) (x : ℝ) (hx : x ∈ Metric.ball z (z/2)) :
      ‖-first x t‖ ≤ first (z/2) t := by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hx
    have ht := cosh_pos t
    rw [norm_neg,norm_eq_abs,first,beam,abs_of_pos (by positivity),first,beam]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith only [hx.1]) ht.le)) ht.le
  have h2 (t x : ℝ) : HasDerivAt (fun y => beam y t) (-first x t) x := by
    convert (((hasDerivAt_id' x).neg).mul_const (cosh t)).exp using 1
    simp only [first,beam,Pi.neg_apply]
    ring
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F':=fun x t => -first x t) hp h0 (beam_int hz) hc.aestronglyMeasurable
    (Eventually.of_forall h1) (convert_ray hp).1
    (Eventually.of_forall (fun t x _ => h2 t x))).2
  rw [integral_neg] at h
  rw [← (convert_ray hz).2,mul_div_cancel_left₀ _ hz.ne']
  exact h

end ModularTime.Gowdy.Early
