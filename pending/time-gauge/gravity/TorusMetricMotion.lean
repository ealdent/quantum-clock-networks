import TorusMetricGauge

/-! # The actual ADM metric rate gives a smooth TT field in the analytic chart -/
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

def Gauge.N (d : State) := normalLapse u b.f d
def Gauge.shift (d : State) := vector u b.V d
def Gauge.speed (d : State) := residual u d (b.N d) (b.shift d)

theorem Gauge.zero (d : State) (i : I) : avg (b.shift d i) = 0 := b.cost.mean _ i

theorem Gauge.oriented (d : State) (x : Point) : c * eval x (b.N d) < 0 := b.sign d x

theorem Gauge.isFree (hd : Ball s u.t d) : Free (b.speed d) := b.free hd

def Gauge.metric (d : State) :=
  ADM.both (u.q d) (b.N d • (g (u.z d)).velocity (u.W d) (minimal (3*c^2/16))) +
    lie chart (b.shift d) (u.q d)

theorem Gauge.metric_eq (d : State) :
    motion (u.z d) (b.N d) (b.shift d) (u.W d).P = b.metric d :=
  motion_eq _ _ _ (u.W d) (3*c^2/16)

theorem Gauge.advance (d : State) :
    b.metric d = (2:ℝ) • u.q d + Real.exp (2*d.1) • b.speed d := by
  rw [← b.metric_eq,Atlas.W,Atlas.z,rescaled_motion,u.metric,u.physical_metric,
    Gauge.speed,residual]
  simp only [smul_sub,smul_comm (2:ℝ) (Real.exp (2*d.1))]
  abel

theorem Gauge.trace (hd : Ball s u.t d) :
    pair delta (b.metric d) = (2:ℝ) • pair delta (u.q d) := by
  rw [b.advance,pair_add,pair_rate,pair_rate,(b.isFree hd).trace,smul_zero,add_zero]

#print axioms Gauge.oriented
#print axioms Gauge.advance
#print axioms Gauge.trace

end ADM.Quantum.TorusAtlas
