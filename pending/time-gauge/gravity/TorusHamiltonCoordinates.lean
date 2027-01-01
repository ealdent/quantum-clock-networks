import TorusHamiltonProjected

/-! # Reading all components of the metric and momentum tangents -/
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

theorem left (a : ℝ) (x y z : Coord S) :
    coordPair (a • x+y) z = a * coordPair x z + coordPair y z := by
  rw [← field_pair,field_add,field_scale,add_pair,rate_pair,map_add,map_smul,field_pair,field_pair]
  rfl

theorem flip (x y : Coord S) : coordPair x y = coordPair y x := by
  rw [← field_pair,pair_comm,field_pair]

@[simp] theorem zero_left (x : Coord S) : coordPair 0 x = 0 := by
  rw [← field_pair,field_zero,zero_pair,map_zero]

@[simp] theorem zero_right (x : Coord S) : coordPair x 0 = 0 := by rw [flip,zero_left]

theorem separates {x y : Coord S} (h : ∀ z, coordPair x z = coordPair y z) : x = y := by
  classical
  refine Prod.ext (funext fun i => ?_) (funext fun i => funext fun b => ?_)
  · simpa [coordPair,LatticeChart.coordinate_sum,Pi.single_apply] using h (Pi.single i 1,0)
  · have e := h (0,LatticeChart.unitCoord i b)
    fin_cases b <;> simpa [coordPair,LatticeChart.coordinate_sum,LatticeChart.unitCoord,
      Pi.single_apply] using e

theorem scaled_rate (a : ℝ) : a / hubble c = a * (-4/c) := by
  unfold hubble
  rw [div_div_eq_mul_div]
  ring

/-- The metric match alone fixes the transverse-traceless velocity. -/
theorem position (hd : Inside s u.t d) (hm : metricRate u d N X = u.tangent d w) :
    w.2.1 = w.1 • (Response.flow u d).2.1 + transport X d.2.1 := by
  refine separates fun p => ?_
  have h := (projected u hd hm 0 p).unique (pure_momentum u hd N X p)
  rw [zero_right,zero_right,scaled_rate,flip p w.2.1,flip p (transport ..)] at h
  rw [left,Response.flow,Response.velocity_pair]
  linarith

#print axioms separates
#print axioms position

end ADM.Quantum.TorusModuli.Hamilton
