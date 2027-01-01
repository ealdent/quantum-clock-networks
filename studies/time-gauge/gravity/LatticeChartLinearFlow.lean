import LatticeChartLinearMixed

/-! # Linearization of the nonlinear chart Hamiltonian vector field -/
noncomputable section
namespace ADM.Quantum.LatticeChart
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 680000
open LatticeLift LatticeReduced
open LatticeCharge (Site Data charge synth idx)
open scoped ContDiff
open Contact
open ShapeTime (joint)
open EinsteinKinetic (MatJet)
variable {S : Finset Site} {s c r : ℝ} (u : Chart S s c)


def oscillator (κ r : ℝ) (x p : Coord S) : Input S :=
  (0,fun i b => κ * (2 * (Real.exp r ^ 3)⁻¹ * p i b),
    fun i b => -(κ * (Real.exp r * freqSq i.val.1.val / 2 * x i b)))

theorem Chart.stationary (h : Inside s u.t ((r,0,0) : Input S)) (κ : ℝ) :
    canonicalField κ u.H (r,0,0) = (1,0,0) := by
  simp only [canonicalField,xPartial,pPartial,u.stationary_vertical h,mul_zero,neg_zero]
  rfl

theorem Chart.linearization (h : Inside s u.t ((r,0,0) : Input S)) (κ : ℝ) (w : Input S) :
    fderiv ℝ (canonicalField κ u.H) (r,0,0) w = oscillator κ r w.2.1 w.2.2 := by
  have hh := (canonicalField_smooth κ (u.smooth_H h)).differentiableAt (by simp)
  apply (hh.hasFDerivAt.comp_hasDerivAt_of_eq 0 (has_line (r,0,0) w) (line_zero _ _).symm).unique
  unfold canonicalField oscillator
  refine (hasDerivAt_const (0:ℝ) (1:ℝ)).prodMk (HasDerivAt.prodMk ?_ ?_)
  · refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun b => ?_
    have e := u.slope_partial h w (0,0,unitCoord i b)
    rw [u.hessian_vertical h,cross_p] at e
    exact e.const_mul κ
  · refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun b => ?_
    have e := u.slope_partial h w (0,unitCoord i b,0)
    rw [u.hessian_vertical h,cross_x] at e
    exact (e.const_mul κ).neg

#print axioms Chart.linearization
#print axioms Chart.stationary
end ADM.Quantum.LatticeChart
