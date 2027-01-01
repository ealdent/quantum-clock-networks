import ProfileDerivative
import HalfVariancePolynomial
import HalfDilationAlgebra
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! # The actual dilation descends to three-halves times the Euler operator -/
noncomputable section
namespace ADM.Quantum.ProfileScale
open TorusSpace Wheeler HJ Weight Polynomial
open HalfFock (P)
open HalfFock.Variance (poly poly_eval moment)
open HalfFock.Dilation (euler corrected)
set_option synthInstance.maxHeartbeats 252000
set_option maxHeartbeats 1170000

variable {G : L → Prop} (g : Graded G) (S : ↥(domain G) →ₗ[ℂ] P)

theorem moment_curve (a s : ℝ) (p : P) :
    moment a (HalfFock.Variance.rescale (stretch s) p) =
      (poly p).eval ((↑(stretch s) * (a:ℂ))^2) := by
  rw [← Complex.ofReal_mul,poly_eval]
  have e : HalfFock.Variance.rescale a (HalfFock.Variance.rescale (stretch s) p) =
      HalfFock.Variance.rescale (stretch s * a) p := by
    apply HalfFock.ext
    intro h
    change p.val (stretch s • a • h) = p.val ((stretch s * a) • h)
    rw [mul_smul]
  rw [HalfFock.Variance.moment_apply,HalfFock.Variance.moment_apply,e]

theorem eval_curve (a : ℝ) (p : ℂ[X]) :
    HasDerivAt (fun s => p.eval ((↑(stretch s) * (a:ℂ))^2))
      (((3/2:ℂ) • euler p).eval ((a:ℂ)^2)) (0:ℝ) := by
  have d := (stretch_deriv.mul_const (a:ℂ)).pow 2
  have e := (p.hasDerivAt _).comp 0 d
  simp only [Function.comp_def,Pi.pow_apply,stretch_zero,Complex.ofReal_one,one_mul,Nat.cast_ofNat,
    Nat.reduceSub,pow_one,Complex.ofReal_div,Complex.ofReal_ofNat] at e
  rw [HalfFock.Dilation.euler_apply,eval_smul,eval_mul,eval_X,smul_eq_mul]
  convert e using 1
  ring

theorem metric_euler (hS : Projected S) (p : domain G) :
    poly (S (metricRate g p)) = (3/2:ℂ) • euler (poly (S p)) := by
  apply HalfFock.Variance.square_ext
  intro a
  have h := response g S hS p (moment a)
  simp only [moment_curve] at h
  rw [poly_eval]
  exact h.unique (eval_curve a _)

def momentum (g : Graded G) : Module.End ℂ (domain G) := (-Complex.I) • metricRate g

theorem momentum_eq (p : domain G) :
    (momentum g p).val = Calculus.D metricDilation p.val := by
  change (-Complex.I) • (Complex.I • Calculus.D metricDilation p.val) = _
  rw [smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul]

theorem momentum_euler (hS : Projected S) (p : domain G) :
    poly (S (momentum g p)) = (((3/2:ℝ):ℂ)*(-Complex.I)) • euler (poly (S p)) := by
  rw [momentum,LinearMap.smul_apply,map_smul,map_smul,metric_euler g S hS,
    smul_smul,mul_comm,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_ofNat]

#print axioms moment_curve
#print axioms eval_curve
#print axioms metric_euler
#print axioms momentum_eq
#print axioms momentum_euler
end ADM.Quantum.ProfileScale
