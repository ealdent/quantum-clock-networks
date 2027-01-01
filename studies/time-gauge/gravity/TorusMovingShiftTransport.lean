import TorusMovingShiftSymbol
import TorusMovingShiftFlip

/-! # Extraction of the scalar curvature source from the transport term -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open TorusSpace Wheeler
open TorusStaticKin (lap hess correction)
open TorusLapse (Cap)
open Finset
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1400000

variable {z z' : Q} {J J' : Tensor R} {a a' b : R} {ε δ m : ℝ}
variable {X B B' U A : Tensor R} {Y Y' : Vec R} {f y : R} {K : ℝ}
open Corrector (Bound)

namespace Shift

theorem transport_bound (hj : ∀ i j, Bound True ((g z).b i j) K)
    (hy : Bound True y ε) (X : Tensor R) (f : R) (r : I) :
    |avg (pair (gaugePart z f) (y • dT chart r X)) -
      1/2 * avg (y * chart.d r f * LinearRic (g z).b X)| ≤
      972*K^2*ε*W (grad chart f)*H1 X := by
  have hn (a b : R) : a * (-b) = -(a*b) := by ring
  rw [average,curvature (g z).sb,hn,map_neg,mul_neg,sub_neg_eq_add,← mul_add,
    abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),
    show 972*K^2*ε*W (grad chart f)*H1 X =
      1/2*(3*(3*(3*(3*(3*(2*(4*K^2)*ε)*W (grad chart f)*H1 X))))) by ring]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  simp only [mul_sum,map_sum,← sum_add_distrib]
  refine sum_bound fun i => sum_bound fun j => sum_bound fun k => sum_bound fun l => ?_
  have hp := (P_jet hj i j k l).mul hy
  rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul]
  rw [show P (g z).b i j k l * hess f k l * (y * dT chart r X i j) =
      P (g z).b i j k l * y * hess f k l * chart.d r (X i j) by
        unfold dT
        ring,
    show y * chart.d r f * (P (g z).b i j k l * hess (X i j) k l) =
      P (g z).b i j k l * y * chart.d r f * hess (X i j) k l by ring]
  exact flip_bound (hp.2 trivial) f X i j k l r

#print axioms transport_bound

end Shift

end ADM.Quantum.Motion.Moving
