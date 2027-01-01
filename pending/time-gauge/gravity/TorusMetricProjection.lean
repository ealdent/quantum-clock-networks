import TorusMetricRates
import TorusAtlasProject

/-! # Rapid convergence and detection of the two physical Hamiltonian rates -/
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

open Project (Matches matches_of_all matches_limit matches_reconstruction
  rapid_of_matches modes sectionD projection Rapid)
open LatticeAtlas (SmoothLimit)

def momentumField (d : State) (T : Tensor R) : Tensor R :=
  Real.exp (2*d.1) • T + (2:ℝ) • frame d.2.2

theorem Gauge.positions (hd : Ball s u.t d) :
    Matches (u.velocity d) (b.speed d) := matches_of_all (b.velocity hd)

theorem Gauge.momenta (hd : Ball s u.t d) :
    Matches (u.force d) (momentumField d (b.momentum d)) :=
  matches_of_all (fun x => by rw [pair_comm]; exact b.force_pair hd x)

theorem Gauge.metric_smooth (hd : Ball s u.t d) (i j : I) :
    SmoothLimit (fun S => sectionD (u.velocity d) S i j) (b.speed d i j) :=
  matches_reconstruction (b.isFree hd) (b.positions hd) _ _

theorem Gauge.force_smooth (hd : Ball s u.t d) (i j : I) :
    SmoothLimit (fun S => sectionD (u.force d) S i j)
      (projection (b.canonicalMomentum d) i j) :=
  matches_limit (b.momenta hd) _ _

theorem Atlas.rapid (u : Atlas s c) (hd : Ball s u.t d) :
    Rapid (modes (u.velocity d)) ∧ Rapid (modes (u.force d)) := by
  obtain ⟨b⟩ := gauge_exists u
  exact ⟨rapid_of_matches (b.positions hd),rapid_of_matches (b.momenta hd)⟩

#print axioms Gauge.positions
#print axioms Gauge.momenta
#print axioms Gauge.metric_smooth
#print axioms Gauge.force_smooth
#print axioms Atlas.rapid

end ADM.Quantum.TorusAtlas
