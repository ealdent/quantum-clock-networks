import HalfUnitaryKernel

/-! # The two-axis Gaussian exponential formula
A scalar first-order differential equation determines the normalization
of the matrix elements. Both complex parameters are arbitrary.
-/
noncomputable section
namespace ADM.Quantum.HalfFock
open TorusSpace
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000

def exponent (f : R) (z : ℂ) (g : R) (w : ℂ) : ℂ :=
  (w^2 * B g g + 2 * w * conj z * B f g + conj z ^ 2 * B f f) / 2

variable (f : R) (z : ℂ) (g : R) (w : ℂ)

theorem kernel_deriv (t : ℝ) :
    HasDerivAt (fun s : ℝ => kernel f (s*z) g (s*w) 1)
      (2*t * exponent f z g w * kernel f (t*z) g (t*w) 1) t := by
  have h := (wave_deriv f z 1 t).inner ℂ (wave_deriv g w 1 t)
  rw [mul_one,mul_one,inner_smul_right,inner_smul_left,← kernel_apply,wave_inner,
    adj_field,mul_one,kernel_field,kernel_field,B_symm g f] at h
  convert h using 1
  simp only [exponent,map_mul,Complex.conj_ofReal]
  ring

private theorem kernel_start : kernel f 0 g 0 1 = 1 := by
  rw [kernel_apply,wave_zero,wave_zero,embed_inner,form_one]

theorem kernel_vacuum : kernel f z g w 1 = Complex.exp (exponent f z g w) := by
  let A := exponent f z g w
  let K := fun s : ℝ => kernel f (s*z) g (s*w) 1
  have h (t : ℝ) : HasDerivAt (fun s : ℝ => Complex.exp (-((s:ℂ)^2*A)) * K s) 0 t := by
    have d := ((((hasDerivAt_id' t).ofReal_comp.fun_pow 2).mul_const A).neg.cexp).mul
      (kernel_deriv f z g w t)
    convert d using 1
    simp only [A,Nat.cast_ofNat,Nat.reduceSub,pow_one,Complex.ofReal_one]
    ring
  have he := is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt)
    (fun t => (h t).deriv) 1 0
  simp only [K,A,Complex.ofReal_one,Complex.ofReal_zero,one_pow,zero_pow (by decide : 2 ≠ 0),
    zero_mul,one_mul,kernel_start,neg_zero,Complex.exp_zero,Complex.exp_neg] at he
  rw [← mul_inv_cancel_left₀ (Complex.exp_ne_zero (exponent f z g w)) (kernel f z g w 1),he,mul_one]

theorem single_vacuum :
    single g w 1 = Complex.exp (w^2 * B g g / 2) := by
  have h := kernel_vacuum 0 0 g w
  rw [kernel_apply,wave_zero] at h
  simpa only [exponent,map_zero,mul_zero,zero_pow (by decide : 2 ≠ 0),zero_mul,add_zero]
    using h

#print axioms kernel_deriv
#print axioms kernel_vacuum
#print axioms single_vacuum
end ADM.Quantum.HalfFock
