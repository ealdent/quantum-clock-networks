import TorusStaticProjection

/-! # The derivative loss in the shape contribution to the momentum -/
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

def shiftSq (c r : ℝ) := (-(2/c)*exp (-r))^2

theorem smul_mean (v : R) (t : ℝ) : avg ((t • v)^2) = t^2 * avg (v^2) := by
  have h : (t • v)^2 = t^2 • (v^2) := by
    apply eval_ext
    intro y
    rw [map_pow,map_smul,map_smul,map_pow,smul_eq_mul,smul_eq_mul,mul_pow]
  rw [h,map_smul,smul_eq_mul]

variable (hd : Ball s u.t (staticState r e)) (he : ‖e‖ ≤ 1/768000)
include hd he

theorem position_norm (x : Coord) :
    avg (pair (response u r e x 0) (response u r e x 0)) ≤
      4 * shiftSq c r * (20736 * modalCurve x) := by
  have hc := correction hd x 0
  rw [map_zero,smul_zero,sub_zero] at hc
  have h := control hd _ hc (transverse hd x 0)
  rw [trace hd x 0,smul_mean,← mul_assoc] at h
  obtain ⟨hb,hv⟩ := TorusStaticCurv.center_geometry hd he
  rw [modalCurve_frame]
  exact h.trans (mul_le_mul_of_nonneg_left
    (TorusStaticRic.variation_estimate _ _ (constant hd) hb hv) (by positivity))

theorem potential (x : Coord) :
    1/8 * modalSlope x ≤ -TorusStaticCurv.coeff (center u e r) (frame x) ∧
      -TorusStaticCurv.coeff (center u e r) (frame x) ≤ 1/2 * modalSlope x := by
  have h := TorusStaticCurv.center_bounds hd he x
  rwa [TorusStaticCurv.energy_pair,← modalSlope_frame] at h

theorem gradient (x p : Coord) :
    exp r / 4 * modalSlope x ≤ staticHessian u e r x p := by
  rw [hessian hd]
  have h := mul_le_mul_of_nonneg_left ((potential hd he x).1.trans
    (le_add_of_nonneg_left (nonnegative hd x p))) (Real.exp_pos r).le
  linarith only [h]

theorem hessian_nonneg (x p : Coord) : 0 ≤ staticHessian u e r x p :=
  (mul_nonneg (by positivity) (slope_pos x)).trans (gradient hd he x p)

#print axioms smul_mean
#print axioms position_norm
#print axioms potential
#print axioms gradient
#print axioms hessian_nonneg

end ADM.Quantum.Osgood.Static
