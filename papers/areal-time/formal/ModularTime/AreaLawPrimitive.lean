import ModularTime.AreaLawMoment

/-! Fourier coefficients of squared principal angle by an explicit primitive. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Angles
open Real Finset MeasureTheory Read
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

def freq (k : ℤ) : ℂ := -(k:ℂ)*Complex.I

theorem char_eq (k : ℤ) (x : ℝ) :
    harmonic k x = Complex.exp (freq k * x) := by
  unfold harmonic rotate freq
  push_cast
  congr 1
  ring

theorem harmonic_left (k : ℤ) : harmonic k (-π) = (-1:ℂ)^k := by
  rw [char_eq,freq,Complex.ofReal_neg,show -(k:ℂ)*Complex.I*(-π) =
    k*((π:ℂ)*Complex.I) by ring,Complex.exp_int_mul,Complex.exp_pi_mul_I]

def primitive (z : ℂ) (t : ℝ) :=
  Complex.exp (z*t)*((z*t)^2-2*(z*t)+2)

theorem primitive_deriv (z : ℂ) (t : ℝ) :
    HasDerivAt (primitive z) (z^3*((t:ℂ)^2*Complex.exp (z*t))) t := by
  have h := ((hasDerivAt_id' t).ofReal_comp.const_mul z)
  have hh := h.cexp.mul (((h.fun_pow 2).sub (h.const_mul 2)).add_const 2)
  convert hh using 1
  norm_num
  ring

theorem primitive_jump (k : ℤ) :
    primitive (freq k) π - primitive (freq k) (-π) = -4*(π:ℂ)*freq k*(-1:ℂ)^k := by
  rw [primitive,primitive,← char_eq,← char_eq,harmonic_endpoint,harmonic_left,
    Complex.ofReal_neg]
  ring

theorem weighted_coefficient (k : ℤ) :
    freq k^3*coefficient (fun t => t^2) k = -2*freq k*(-1:ℂ)^k := by
  have hc : Continuous fun t : ℝ => freq k^3 * ((↑(t^2) : ℂ) * harmonic k t) :=
    continuous_const.mul ((Complex.continuous_ofReal.comp (continuous_id.pow 2)).mul
      (harmonic_cont _))
  have hd (t : ℝ) : HasDerivAt (primitive (freq k))
      (freq k^3*((↑(t^2):ℂ)*harmonic k t)) t := by
    rw [Complex.ofReal_pow,char_eq]
    exact primitive_deriv _ _
  rw [coefficient,← integral_const_mul,circle_mean hc hd,primitive_jump,Complex.real_smul]
  push_cast
  have hp : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_pos.ne'
  field_simp
  ring

end ModularTime.Gowdy.HistoryReader.Angles
