import TorusStaticPosition

/-! # Pointwise graph inequalities with explicit constants -/
noncomputable section
namespace ADM.Quantum.Osgood.Static
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace Wheeler LatticeLift LatticeReduced
open LatticeChart (Complement Mcost scalarEq vectorEq shifted)
open LatticeAtlas (Free)
open TorusModuli (Hom uniform)
open TorusAtlas (Atlas Ball Coord frame frame_free line)
open TorusAtlas.Clip (Window domain domain_iff)
open EinsteinKinetic (MatJet)
open Real (exp)
variable {s c a r : ℝ} {u : Atlas s c} {e : Hom} {x p : Coord}

def positionFactor (c r : ℝ) :=
  2 * exp r * (72 * (4 * shiftSq c r * 20736) + 1/2)

theorem positionFactor_pos (c r : ℝ) : 0 ≤ positionFactor c r := by
  unfold positionFactor shiftSq
  positivity

variable (hd : Ball s u.t (staticState r e))
include hd

theorem momentum (p : Coord) :
    staticHessian u e r 0 p ≤ (2 * 72 * 1297 * exp (-(3*r))) * modalMass p := by
  have hb := (upper hd _).trans (mul_le_mul_of_nonneg_left (projected_upper hd p)
    (show (0:ℝ) ≤ 72 by norm_num))
  have h : exp (-(3*r)) = exp r * exp (-(2*r))^2 := by
    rw [sq,← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  rw [hessian hd,map_zero,TorusStaticCurv.coeff_zero,sub_zero,h]
  linarith only [mul_le_mul_of_nonneg_left hb (Real.exp_pos r).le]

variable (he : ‖e‖ ≤ 1/768000)
include he

theorem kinetic_bound (p : Coord) :
    modalMass p ≤ (36 * exp (3*r)) * staticHessian u e r 0 p := by
  have hb := (projected hd 0 p).trans (lower hd he _ (trace_p hd p))
  have h : exp (3*r) * exp r * exp (-(2*r))^2 = 1 := by
    rw [sq,← Real.exp_add,← Real.exp_add,← Real.exp_add]
    convert Real.exp_zero using 2
    ring
  rw [hessian hd,map_zero,TorusStaticCurv.coeff_zero,sub_zero]
  have hh := mul_le_mul_of_nonneg_left hb (mul_pos (Real.exp_pos (3*r)) (Real.exp_pos r)).le
  rw [← mul_assoc,h,one_mul] at hh
  exact hh.trans_eq (by ring)

theorem position (x : Coord) :
    staticHessian u e r x 0 ≤ positionFactor c r * (modalMass x + modalCurve x) := by
  have h := (upper hd _).trans (mul_le_mul_of_nonneg_left (position_norm hd he x)
    (show (0:ℝ) ≤ 72 by norm_num))
  have hh := (potential hd he x).2.trans (mul_le_mul_of_nonneg_left
    (modalSlope_le_modalCurve x) (by norm_num))
  rw [hessian hd]
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (mass_pos x))
    (positionFactor_pos c r))
  rw [positionFactor,mul_assoc (2 * exp r)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [hh,h]

theorem slope (x p : Coord) :
    modalSlope x ≤ (4 * exp (-r)) * staticHessian u e r x p := by
  have h := mul_le_mul_of_nonneg_left (gradient hd he x p)
    (show (0:ℝ) ≤ 4 * exp (-r) by positivity)
  refine le_trans (le_of_eq ?_) h
  have he' : exp (-r) * exp r = 1 := by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
  linear_combination -modalSlope x * he'

#print axioms positionFactor_pos
#print axioms momentum
#print axioms kinetic_bound
#print axioms position
#print axioms slope

end ADM.Quantum.Osgood.Static
