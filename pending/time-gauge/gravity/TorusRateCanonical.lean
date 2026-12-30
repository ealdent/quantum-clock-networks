import TorusRateTransfer
import TorusRateData

/-! # Unconditional joint jets of the canonical momentum rate -/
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

theorem Gauge.canonicalMomentum_jets {K : Set (State × Point)}
    (hk : IsCompact K) (hd : ∀ y ∈ K, Ball s u.t y.1) (i j : I) :
    Jets K spatialCut (read b.canonicalMomentum i j) := by
  have hj := field_jets (f:=read b.innerCanonical i j) hk fun y hy =>
    b.innerCanonical_analytic (hd _ hy).relaxed i j y.2
  apply hj.transfer hd
  intro y hy
  unfold read Gauge.canonicalMomentum
  rw [← u.K_eq hy]
  rfl

#print axioms Gauge.canonicalMomentum_jets

end ADM.Quantum.TorusAtlas
