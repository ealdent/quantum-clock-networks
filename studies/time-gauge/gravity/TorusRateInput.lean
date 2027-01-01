import TorusRateMomentum

/-! # Joint analyticity in the weaker input coordinates -/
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

theorem Atlas.pw_sym (u : Atlas s c) (d : State) : Sym (u.pw d) :=
  sym_plus (sym_scale (sym_scale (u.ksum.free pIn_le _).sym _) _)
    (u.regular.aligned.comp _).sym

theorem Atlas.w_joint (u : Atlas s c) (hd : Ball s u.t d) :
    Local.JointAt d (fun y => (g (u.gw y)).w) := by
  intro x
  have hi := u.analytic_record u.bounds.inv hd x
  have he : ContDiffAt ℝ ω (fun y : State × Point => Real.exp (-(3*y.1.1))) (d,x) :=
    (contDiffAt_const.mul (contDiffAt_fst.comp (d,x) contDiffAt_fst)).neg.exp
  apply (he.mul hi).analyticAt.congr
  refine Eventually.of_forall fun y => ?_
  simp only [Atlas.gw,scaled_w,map_mul,Atlas.cw,size]
  exact congrArg (· * _) ((eval y.2).commutes _).symm

theorem Gauge.N_joint (hd : Ball s u.t d) :
    Local.JointAt d (fun y => lapse c (b.f (param s u.t y))) := by
  intro x
  have hr : ContDiffAt ℝ ω (fun z : State × Point => (param s u.t z.1,z.2)) (d,x) :=
    (hd.analytic.comp (d,x) contDiffAt_fst).prodMk contDiffAt_snd
  exact ((b.cost.analytic c).1.contDiffAt.comp _ hr).analyticAt

#print axioms Atlas.pw_sym
#print axioms Atlas.w_joint
#print axioms Gauge.N_joint

end ADM.Quantum.TorusAtlas
