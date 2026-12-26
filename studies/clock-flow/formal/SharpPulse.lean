import ClockFlow.Pulse

/-! Every angle on the sharp curve is attained by the pulse. -/
noncomputable section
namespace ClockFlow.Transport.Pulse
open Real
open Complex (I)
variable {m w : ℝ}

theorem norm_law (k : w^2+m^2 = π^2) (x : ℝ) :
    ‖top w x‖^2 + ‖hidden m w x‖^2 = 1 := by
  simp only [top,hidden,norm_mul,unit,one_mul,Complex.sq_norm,Complex.normSq_apply]
  have h (a b : ℝ) : ((a:ℂ)/(b:ℂ)) = ↑(a/b) := by norm_cast
  simp only [h,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,add_zero,
    zero_add,sub_zero,mul_one]
  rw [mul_pow,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
  have r := pi_ne_zero
  field_simp
  linear_combination sin (π*x)^2 * k + π^2 * cos_sq_add_sin_sq (π*x)

theorem saturates (k : w^2+m^2 = π^2) (x : ℝ) :
    ‖upper m w x * hidden m w x‖^2 = m^2*(1-‖top w x‖^2) := by
  rw [norm_mul,mul_pow,upper,norm_mul,unit,mul_one,norm_neg,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,eq_sub_iff_add_eq.mpr (by linarith [norm_law k x] :
      ‖hidden m w x‖^2+‖top w x‖^2=1)]

theorem path (k : w^2+m^2 = π^2) :
    BallPath (top w) (fun x => upper m w x * hidden m w x) m := by
  constructor
  · exact (continuous_iff_continuousAt.mpr fun x => (top_deriv k x).continuousAt).continuousOn
  · exact fun x _ => top_deriv k x
  · intro x _
    nlinarith [norm_law k x,sq_nonneg ‖hidden m w x‖]
  · exact fun x _ => (saturates k x).le

theorem attained (p : m^2 ≤ π^2) :
    ∃ z v : ℝ → ℂ, BallPath z v m ∧ ‖z 0‖ = 1 ∧ ‖z 1‖ = 1 ∧
      arccos (inner ℝ (z 0) (z 1)) = bend m := by
  let w := √(π^2-m^2)
  have k : w^2+m^2 = π^2 := by rw [sq_sqrt (sub_nonneg.mpr p),sub_add_cancel]
  refine ⟨_,_,path k,by rw [start,norm_one],by rw [stop,unit],?_⟩
  rw [start,stop,Complex.inner,map_one,mul_one,phase,Complex.exp_ofReal_mul_I_re]
  have a : 0 ≤ π-w := sub_nonneg.mpr
    (sqrt_le_iff.mpr ⟨pi_pos.le,by linarith [sq_nonneg m]⟩)
  exact arccos_cos a (sub_le_self _ (sqrt_nonneg _))

end ClockFlow.Transport.Pulse
