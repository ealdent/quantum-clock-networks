import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The real logarithmic derivative on the real axis of a complex polynomial.
No choice of branch of the complex logarithm is required. -/
noncomputable section
namespace ADM.Quantum.Chern.Helicity
open scoped ComplexConjugate

def logSlope (P : Polynomial ℂ) (x : ℝ) : ℝ :=
  ((Polynomial.derivative P).eval (x:ℂ) / P.eval (x:ℂ)).re

private theorem inner_id (z w : ℂ) :
    2 * inner ℝ z w / ‖z‖ ^ 2 / 2 = (w / z).re := by
  have he : inner ℝ z w = (w * conj z).re := rfl
  rw [he,Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.sq_norm,Complex.div_re]
  ring

theorem polynomial_log (P : Polynomial ℂ) (x : ℝ) (hx : P.eval (x:ℂ) ≠ 0) :
    HasDerivAt (fun t : ℝ => Real.log ‖P.eval (t:ℂ)‖) (logSlope P x) x := by
  have hr := (((P.hasDerivAt (x:ℂ)).comp_ofReal.norm_sq.log
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))).div_const 2)
  have hs (z : ℂ) : Real.log (‖z‖^2) / 2 = Real.log ‖z‖ := by
    rw [Real.log_pow,Nat.cast_ofNat]
    ring
  simp_rw [hs,inner_id] at hr
  exact hr

theorem logSlope_diff (P : Polynomial ℂ) (x : ℝ) (hx : P.eval (x:ℂ) ≠ 0) :
    DifferentiableAt ℝ (logSlope P) x := by
  have h := (((Polynomial.derivative P).hasDerivAt (x:ℂ)).div
    (P.hasDerivAt (x:ℂ)) hx).real_of_complex
  exact h.differentiableAt

#print axioms polynomial_log
#print axioms logSlope_diff
end ADM.Quantum.Chern.Helicity
