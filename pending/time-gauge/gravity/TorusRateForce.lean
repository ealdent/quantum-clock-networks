import TorusRateInput

/-! # All mixed derivatives of the recomputed shifted ADM momentum rate -/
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

def Gauge.rawMomentum (d : State) :=
  TorusModuli.Hamilton.momentumRate c (u.gw d) (u.pw d) (u.pw_sym d)
    (lapse c (b.f (param s u.t d))) (b.V (param s u.t d))

theorem Gauge.rawMomentum_analytic (hd : Ball s u.t d) (i j : I) :
    Local.JointAt d (fun y => b.rawMomentum y i j) :=
  Local.momentum c (P:=u.pw) (X:=fun y => b.V (param s u.t y))
    u.pw_sym (fun k l x => u.analytic_qw hd x k l) (u.w_joint hd)
    (fun k l x => u.analytic_pw hd x k l) (b.N_joint hd)
    (fun k x => (u.analytic_record (b.cost.shift k) hd x).analyticAt) i j

theorem Gauge.momentum_jets {K : Set (State × Point)}
    (hk : IsCompact K) (hd : ∀ y ∈ K, Ball s u.t y.1) (i j : I) :
    Jets K spatialCut (read b.momentum i j) :=
  field_jets (f:=read b.rawMomentum i j) hk fun y hy =>
    b.rawMomentum_analytic (hd _ hy).relaxed i j y.2

#print axioms Gauge.rawMomentum_analytic
#print axioms Gauge.momentum_jets

end ADM.Quantum.TorusAtlas
