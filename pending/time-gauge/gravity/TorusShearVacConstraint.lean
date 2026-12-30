import TorusShearVacBlocks

/-! # An algebraic identity of the actual reduced Hamiltonian germ -/
noncomputable section
namespace ADM.Quantum.TorusShearVac
open TorusSpace Wheeler Filter
open LatticeCharge (Site)
open TorusModuli (Input Inside Chart Hom)
open TorusQuantum (Width Mode Occ)
open Bargmann
open scoped Topology ContDiff ComplexConjugate
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000
variable {S : Finset Site} {c s r x y : ℝ}

open LatticeLift (pair_rate kin kin_scale_left kin_scale_right)

def coupling (c r : ℝ) := c/2 * Real.exp r * Real.exp (2*r)

theorem coupling_ne (hc : c ≠ 0) (r : ℝ) : coupling c r ≠ 0 := by
  unfold coupling
  exact mul_ne_zero (mul_ne_zero (div_ne_zero hc (by norm_num)) (Real.exp_pos _).ne')
    (Real.exp_pos _).ne'

theorem coupling_eq (c r : ℝ) : coupling c r = c/2 * Real.exp (3*r) := by
  rw [coupling,mul_assoc,← Real.exp_add,show r+2*r = 3*r by ring]

private theorem scalar_algebra {a d v w : ℝ} (hc : c ≠ 0)
    (he : a = 2/c*Real.exp (-r) * (w*d)) (hv : v*w = 1) :
    Real.exp (2*r) * (Real.exp (2*r)*d) = coupling c r * v * (Real.exp (2*r)*a) := by
  rw [he,coupling,Real.exp_neg]
  field_simp
  linear_combination -d * hv

variable (u : TorusModuli.Chart S s c) (h : Inside s u.t (line S r x y))
include h

theorem unsquared :
    K x y (tracePart u r x y) =
    coupling c r * eval 0 (g (u.core (line S r x y))).v * G x y (tracePart u r x y) := by
  let z := u.core (line S r x y)
  let P := u.P (line S r x y)
  have hq : (g z).q = blocks 1 x := line_metric u h
  have hp : Real.exp (2*r) • P = blocks (tracePart u r x y) y := scaled_P u h
  have he := u.scalar h
  change LatticeChart.scalarEq z (2/c*Real.exp (-r)) P = 0 at he
  rw [LatticeChart.scalarEq,zero_ricci z hq,mul_zero,sub_zero,sub_eq_zero] at he
  have e := congrArg (eval (0 : Point)) he
  rw [map_smul,smul_eq_mul,map_mul] at e
  have hv := congrArg (eval (0 : Point)) (g z).volume
  rw [map_mul,map_one] at hv
  rw [← kin_blocks,← pair_blocks,← hp,← hq,kin_scale_left,kin_scale_right,pair_rate,
    map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul]
  exact scalar_algebra u.branch e hv

theorem squared :
    K x y (tracePart u r x y)^2 =
    coupling c r ^ 2 * (1-x^2) * G x y (tracePart u r x y)^2 := by
  have hv := congrArg (eval (0 : Point)) (g_square (u.core (line S r x y)))
  rw [map_mul,← sq,line_metric u h,det_blocks] at hv
  rw [unsquared u h,mul_pow,mul_pow,hv]

omit h in
theorem tracePart_eq (r x y : ℝ) :
    tracePart u r x y = (2 / c * u.H (line S r x y) - 2*x*y)/3 := by
  rw [chart_H,G]
  field_simp [u.branch]
  ring

#print axioms unsquared
#print axioms squared
#print axioms tracePart_eq

end ADM.Quantum.TorusShearVac
