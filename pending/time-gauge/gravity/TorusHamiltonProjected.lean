import TorusHamiltonShift

/-! # Project the full ADM generator onto a chart at any interior point -/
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

open Response (metricRate flow)
open HJ.Flow (hubble)
variable {w : Input S} {N : R} {X : Vec R}

def frozen (d : Input S) (N : R) (X : Vec R) (x p : Coord S) (t : ℝ) :=
  generator c N X (u.P d) (u.sym d) (u.z (line d x p t))

/-- Full generator, varied in the configuration with shifted momentum held fixed.
Only a match of the metric equation has been assumed so far. -/
theorem projected (hd : Inside s u.t d) (hm : metricRate u d N X = u.tangent d w)
    (x p : Coord S) :
    HasDerivAt (frozen u d N X x p)
      ((coordPair p (transport X d.2.1) - coordPair (transport X d.2.2) x) -
        (coordPair p w.2.1 - (w.1/hubble c) * fderiv ℝ u.H d (0,x,p) -
          (2*w.1) * coordPair d.2.2 x)) 0 := by
  have he := change_momentum u hd (0,x,p) N X
  rw [hm] at he
  have ha := ((shift_derivative (d:=d) X x p).sub (pairing_derivative u hd w x p)).sub he
  rw [sub_zero] at ha
  apply ha.congr_of_eventuallyEq
  filter_upwards [line_inside u hd x p] with t ht
  change frozen u d N X x p t = _ - _ -
    (generator c N X (u.P (line d x p t)) _ (u.z (line d x p t)) - frozen u d N X x p t -
      avg (pair (u.P (line d x p t)) (u.tangent d w)))
  rw [on_chart u ht]
  ring

theorem pure_momentum (hd : Inside s u.t d) (N : R) (X : Vec R) (p : Coord S) :
    HasDerivAt (frozen u d N X 0 p) 0 0 := by
  apply (hasDerivAt_const 0 (generator c N X (u.P d) (u.sym d) (u.z d))).congr_of_eventuallyEq
  filter_upwards [line_inside u hd 0 p] with t ht
  have he : u.core (line d 0 p t) = u.core d := by
    apply Subtype.ext
    rw [← data_eq (u.core _),← data_eq (u.core d),u.phi,u.phi,u.metric ht,u.metric hd]
    simp [line]
  rw [frozen,Chart.z,Chart.z,line_scale,he]

#print axioms projected
#print axioms pure_momentum

end ADM.Quantum.TorusModuli.Hamilton
