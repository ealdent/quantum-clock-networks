import TorusMetricPath
import TorusMetricVariation
import TorusMetricPairing

/-! # The infinitesimal ADM and reduced Hamilton equations on every wave and shear -/
noncomputable section
namespace ADM.Quantum.TorusAtlas
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open LatticeLift LatticeReduced
open LatticeChart (Mat Family Cost Mcost)
open LatticeAtlas (Free)
open TorusLapse (Bounded lapse)
open TorusMetric
open TorusModuli.Hamilton (motion motion_eq)
open EinsteinKinetic (T size scaled_q size_mul size_cancel lie_size T_scale T_scaleR)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000

variable {s c : ℝ} {d : State} {u : Atlas s c} (b : Gauge u)

open LatticeShear (generator)
open TorusModuli.Hamilton (frozen_hasDerivAt)
set_option maxRecDepth 3000

def Gauge.momentum (d : State) :=
  TorusModuli.Hamilton.momentumRate c (u.z d) (u.P d) (u.sym d) (b.N d) (b.shift d)

theorem Gauge.sym (d : State) : Sym (b.momentum d) :=
  TorusModuli.Hamilton.momentumRate_sym _ _ _ _ _ _

theorem Gauge.generator_zero (d : State) {y : State} (h : Ball s u.t y) :
    generator c (b.N d) (b.shift d) (u.P y) (u.sym y) (u.z y) = 0 := by
  change (g (u.z y)).H (u.W y) (minimal (3*c^2/16)) integral (b.N d) +
    (g (u.z y)).D (u.W y) integral (b.shift d) = _
  rw [u.normal h,u.shift h]
  simp only [b.zero,zero_mul,Finset.sum_const_zero,zero_add]

theorem Gauge.hamilton (hd : Ball s u.t d) (x p : Coord) :
    avg (pair (frame p) (b.speed d)) - (avg (pair (b.momentum d) (probe d x)) +
      2 * coordPair d.2.2 x) = (-4/c) * fderiv ℝ u.H d (0,x,p) := by
  have hf := frozen_hasDerivAt c (u.z d) (u.P d) (u.sym d) (b.N d) (b.shift d) (probe d x)
  have he := (change_momentum b hd (0,x,p)).add (b.pairing_derivative hd x p)
  have h : HasDerivAt (fun t => generator c (b.N d) (b.shift d) (u.P d) (u.sym d)
      (region.move (u.z d) (pack (probe d x,0)) t))
      (-(0 + (avg (pair (frame p) (b.speed d)) - (-4/c)*fderiv ℝ u.H d (0,x,p)
        - 2 * coordPair d.2.2 x))) 0 := by
    refine he.neg.congr_of_eventuallyEq ?_
    filter_upwards [physical_line u hd x p,line_inside u hd x p] with t ht hy
    change generator c (b.N d) (b.shift d) (u.P d) (u.sym d)
      (region.move (u.z d) (pack (probe d x,0)) t) =
      -(generator c (b.N d) (b.shift d) (u.P (line d x p t)) (u.sym (line d x p t)) (u.z (line d x p t)) -
      generator c (b.N d) (b.shift d) (u.P d) (u.sym d) (u.z (line d x p t)) -
      avg (pair (u.P (line d x p t)) (b.metric d)) + avg (pair (u.P (line d x p t)) (b.metric d)))
    rw [ht,b.generator_zero d hy]
    ring
  have hh := h.unique hf
  rw [Gauge.momentum]
  linarith only [hh]

#print axioms Gauge.hamilton

end ADM.Quantum.TorusAtlas
