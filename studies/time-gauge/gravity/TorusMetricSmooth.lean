import TorusMetricClock

/-! # Ordinary field derivatives suffice for the constrained evolution test -/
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

open LatticeExact (Vacuum)
open TorusModuli.Hamilton.Force (matJet_of_smooth)
variable {A T : Tensor R} {z : ℝ → Q} {p : ℝ → Tensor R} {hs : ∀ t, Sym (p t)}

theorem Gauge.full_iff (hd : Ball s u.t d) (hz : z 0 = u.z d) (hp : p 0 = u.P d)
    (hv : ∀ᶠ t in 𝓝 (0:ℝ), Vacuum c (z t) (initial (z t) c (p t) (hs t)))
    (sq : ∀ i j x, ContDiffAt ℝ ∞
      (fun y : ℝ × Point => eval y.2 ((g (z y.1)).q i j)) (0,x))
    (sP : ∀ i j x, ContDiffAt ℝ ∞ (fun y : ℝ × Point => eval y.2 (p y.1 i j)) (0,x))
    (hq : ∀ i j x, HasDerivAt (fun t => eval x ((g (z t)).q i j))
      (eval x (metricField u d A i j)) 0)
    (hP : ∀ i j x, HasDerivAt (fun t => eval x (p t i j)) (eval x (T i j)) 0) :
    Reduced u d A T ↔
      metricField u d A = motion (u.z d) (b.N d) (b.shift d) (u.W d).P ∧
      T = normalForce u d (b.N d) (b.shift d) := by
  rw [b.metric_eq]
  exact b.vacuum_curve hd hz hp hv (matJet_of_smooth (P:=fun t => (g (z t)).q) sq hq)
    (matJet_of_smooth sP hP)

#print axioms Gauge.full_iff

end ADM.Quantum.TorusAtlas
