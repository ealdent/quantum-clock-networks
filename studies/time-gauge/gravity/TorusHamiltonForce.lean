import TorusHamiltonCoordinates

/-! # Exact force identity for every metric-matching lapse and shift -/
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

open Response (metricRate)
variable {w : Input S} {N : R} {X : Vec R}

def predicted (X : Vec R) (d : Input S) (a : ℝ) : Input S :=
  (a, a • (Response.flow u d).2.1 + transport X d.2.1,
    a • (Response.flow u d).2.2 + transport X d.2.2)

/-- The derivative of shifted momentum against the actual metric test
at the base point. The metric test is fixed during differentiation. -/
def readingRate (d w : Input S) (x : Coord S) :=
  coordPair w.2.2 x - (2*w.1) * coordPair d.2.2 x

theorem force (hd : Inside s u.t d) (hm : metricRate u d N X = u.tangent d w)
    (x : Coord S) :
    HasDerivAt (frozen u d N X x 0) (-readingRate d (predicted u X d w.1) x) 0 := by
  convert projected u hd hm x 0 using 1
  simp only [readingRate,predicted,left,Response.flow,Response.momentum_pair,zero_left,scaled_rate]
  ring

/-- Only retained TT momentum tests. The other ADM momentum equations
can impose further restrictions. -/
def Tests (d w : Input S) (N : R) (X : Vec R) : Prop :=
  ∀ x : Coord S, HasDerivAt (frozen u d N X x 0) (-readingRate d w x) 0

theorem iff_predicted (hd : Inside s u.t d) (hm : metricRate u d N X = u.tangent d w) :
    Tests u d w N X ↔ w = predicted u X d w.1 := by
  refine ⟨fun h => Prod.ext rfl (Prod.ext (position u hd hm) (separates fun x => ?_)),?_⟩
  · have he := neg_injective ((h x).unique (force u hd hm x))
    exact sub_left_inj.mp (show coordPair w.2.2 x - 2*w.1 * coordPair d.2.2 x =
      coordPair (predicted u X d w.1).2.2 x - 2*w.1 * coordPair d.2.2 x from he)
  · intro h x
    have he : readingRate d w x = readingRate d (predicted u X d w.1) x :=
      congrArg (fun v => readingRate d v x) h
    rw [he]
    exact force u hd hm x

#print axioms force
#print axioms iff_predicted

end ADM.Quantum.TorusModuli.Hamilton
