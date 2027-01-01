import TorusHamiltonLine

/-! # The reduced Hamiltonian determines the metric-pairing derivative -/
noncomputable section
namespace ADM.Quantum.TorusModuli.Hamilton
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open LatticeLift LatticeReduced
open EinsteinKinetic (MatJet)
open LatticeShear (generator)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000

variable {S : Finset Site} {s c : ℝ} (u : Chart S s c) {d : Input S}

open HJ.Flow (hubble)

theorem pairing_derivative (hd : Inside s u.t d) (w : Input S) (x p : Coord S) :
    HasDerivAt (fun t : ℝ => avg (pair (u.P (line d x p t)) (u.tangent d w)))
      (coordPair p w.2.1 - (w.1/hubble c) * fderiv ℝ u.H d (0,x,p) -
        (2*w.1) * coordPair d.2.2 x) 0 := by
  have h := ((u.analytic_at hd).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
    0 (line_deriv (d:=d) x p) (line_zero x p).symm)
  have hi := hasDerivAt_id' (0:ℝ)
  have hl (q : Coord S) := (hi.mul_const (coordPair p q)).const_add (coordPair d.2.2 q)
  have e := ((hl w.2.1).sub (h.const_mul (w.1/hubble c))).sub
    ((hi.const_mul (2*w.1)).mul (hl x))
  refine HasDerivAt.congr_of_eventuallyEq ?_ (fixed_metric u hd w x p)
  simpa only [one_mul,mul_one,mul_zero,zero_mul,zero_add,add_zero] using e

/-- Mean shift of a smeared diffeomorphism constraint. -/
def shift (X : Vec R) (d : Input S) := ∑ j, avg (X j) * moment d j

theorem on_chart (hd : Inside s u.t d) (N : R) (X : Vec R) :
    generator c N X (u.P d) (u.sym d) (u.z d) = shift X d := by
  change avg (N * (g (u.z d)).energy (u.W d) (minimal (3*c^2/16))) +
    (g (u.z d)).D (u.W d) integral X = _
  rw [u.energy hd,mul_zero,map_zero,zero_add,u.shift hd]
  rfl

#print axioms pairing_derivative
#print axioms on_chart

end ADM.Quantum.TorusModuli.Hamilton
