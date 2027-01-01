import TorusMetricProjection
import TorusForceVacuum
import TorusSplitModes

/-! # The linearized constraints and the reduced equations on smooth periodic data -/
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

open Project (Matches matches_unique)
open TorusModuli.Hamilton (momentumRate_sym vacuum_tangent)
open LatticeExact (Vacuum)

def metricField (u : Atlas s c) (d : State) (A : Tensor R) :=
  (2:ℝ) • u.q d + Real.exp (2*d.1) • A

def normalForce (u : Atlas s c) (d : State) (M : R) (U : Vec R) :=
  TorusModuli.Hamilton.momentumRate c (u.z d) (u.P d) (u.sym d) M U

/-- Vanishing first variation of every ADM constraint. -/
def Linearized (u : Atlas s c) (d : State) (Q T : Tensor R) : Prop :=
  ∀ (M : R) (U : Vec R), avg (pair T (motion (u.z d) M U (u.W d).P)) =
    avg (pair (normalForce u d M U) Q)

/-- Countably many scalar tests. A is the derivative of the dimensionless
metric perturbation. T is the derivative of shifted physical momentum. -/
structure Reduced (u : Atlas s c) (d : State) (A T : Tensor R) : Prop where
  free : Free A
  velocity : Matches (u.velocity d) A
  force : Matches (u.force d) (momentumField d T)

theorem Gauge.admissible (hd : Ball s u.t d) :
    Reduced u d (b.speed d) (b.momentum d) :=
  ⟨b.isFree hd,b.positions hd,b.momenta hd⟩

theorem Gauge.linearized (hv : Vacuum c (u.z d) (u.W d)) :
    Linearized u d (metricField u d (b.speed d)) (b.momentum d) := by
  intro M U
  rw [metricField,← b.advance,← b.metric_eq]
  exact vacuum_tangent hv (b.N d) (b.shift d) M U

theorem Gauge.metric_unique (hd : Ball s u.t d) {A T : Tensor R} (hr : Reduced u d A T) :
    A = b.speed d :=
  matches_unique hr.free (b.isFree hd) hr.velocity (b.positions hd)

#print axioms Gauge.admissible
#print axioms Gauge.linearized
#print axioms Gauge.metric_unique

end ADM.Quantum.TorusAtlas
