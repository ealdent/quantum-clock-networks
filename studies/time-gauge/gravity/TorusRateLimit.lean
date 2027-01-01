import TorusRateCanonical
import TorusSmooth

/-! # Convergence of both Hamiltonian rates with no jet hypothesis -/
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

open Smooth Project

theorem Gauge.recomputed_rates {C : Set State}
    (hk : IsCompact C) (hd : ∀ y ∈ C, Ball s u.t y) :
    SpatialLimit C (fun S d => TorusModuli.field (u.flow S (project S d)).2.1) b.speed ∧
    SpatialLimit C (fun S d => TorusModuli.field (u.flow S (project S d)).2.2)
      (fun d => projection (b.canonicalMomentum d)) ∧
    SpatialLimit C (metricTangent u) b.metric ∧
    RapidLimit C (fun S d => (u.flow S (project S d)).2.1) u.velocity ∧
    RapidLimit C (fun S d => (u.flow S (project S d)).2.2) u.force :=
  Smooth.recomputed_rates b (fun hk hd => b.canonicalMomentum_jets hk hd) hk hd

#print axioms Gauge.recomputed_rates

end ADM.Quantum.TorusAtlas
