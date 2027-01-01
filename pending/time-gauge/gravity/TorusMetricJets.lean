import TorusMetricInner

/-! # Convergence of the gauge and velocity with all input and spatial derivatives -/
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

variable {K : Set (State × Point)}
theorem Gauge.speed_jets (hk : IsCompact K) (hd : ∀ y ∈ K, Ball s u.t y.1) (i j : I) :
    Jets K spatialCut (read b.speed i j) :=
  field_jets (f:=read b.inner i j) hk fun y hy => b.inner_analytic (hd _ hy).relaxed i j y.2

theorem Gauge.lapse_jets (hk : IsCompact K) (hd : ∀ y ∈ K, Ball s u.t y.1) :
    Jets K spatialCut (fun y => eval y.2 (b.N y.1)) := by
  apply field_jets (f:=fun y => eval y.2 (lapse c (b.f (param s u.t y.1)))) hk
  intro y hy
  have hh := (hd y hy).relaxed
  have hr : ContDiffAt ℝ ω (fun z : State × Point => (param s u.t z.1,z.2))
      (weaken y.1,y.2) :=
    (hh.analytic.comp (weaken y.1,y.2) contDiffAt_fst).prodMk contDiffAt_snd
  exact ((b.cost.analytic c).1.contDiffAt.comp _ hr).analyticAt

theorem Gauge.shift_jets (hk : IsCompact K) (hd : ∀ y ∈ K, Ball s u.t y.1) (j : I) :
    Jets K spatialCut (fun y => eval y.2 (b.shift y.1 j)) :=
  field_jets (f:=fun y => eval y.2 (b.V (param s u.t y.1) j)) hk fun y hy =>
    (u.analytic_record (b.cost.shift j) (hd y hy).relaxed y.2).analyticAt

#print axioms Gauge.speed_jets
#print axioms Gauge.lapse_jets
#print axioms Gauge.shift_jets

end ADM.Quantum.TorusAtlas
