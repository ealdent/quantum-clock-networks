import TorusMetricGauge

/-! # Joint analytic estimates on the continuum atlas -/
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

variable {s c : ℝ} {d : State} (u : Atlas s c)

open EinsteinKinetic (MatJet)
theorem Atlas.cost_eval {F : Family State} {M : ℝ} (hf : Cost F M)
    (hd : Ball s u.t d) (x : Point) :
    AnalyticAt ℝ (fun y : State × Point => eval y.2 (F (param s u.t (weaken y.1)))) (d,x) :=
  (u.analytic_record hf hd.relaxed x).analyticAt.comp (f:=carry weaken) (x:=(d,x)) ((carry weaken).analyticAt (d,x))

theorem Atlas.analytic_P (hd : Ball s u.t d) (x : Point) (i j : I) :
    AnalyticAt ℝ (read u.P i j) (d,x) :=
  (u.analytic_pw hd.relaxed x i j).comp (f:=carry weaken) (x:=(d,x)) ((carry weaken).analyticAt (d,x))

theorem Atlas.analytic_q (hd : Ball s u.t d) (x : Point) (i j : I) :
    AnalyticAt ℝ (read u.q i j) (d,x) :=
  (u.analytic_qw hd.relaxed x i j).comp (f:=carry weaken) (x:=(d,x)) ((carry weaken).analyticAt (d,x))

theorem Atlas.analytic_W (hd : Ball s u.t d) (x : Point) (i j : I) :
    AnalyticAt ℝ (read (fun d => (u.W d).P) i j) (d,x) :=
  (u.analytic_πw hd.relaxed x i j).comp (f:=carry weaken) (x:=(d,x)) ((carry weaken).analyticAt (d,x))

theorem Atlas.analytic_w (hd : Ball s u.t d) (x : Point) :
    AnalyticAt ℝ (fun y : State × Point => eval y.2 (g (u.z y.1)).w) (d,x) := by
  have hi := (u.cost_eval u.bounds.inv hd x).contDiffAt (n:=ω)
  have he : ContDiffAt ℝ ω (fun y : State × Point => Real.exp (-(3*y.1.1))) (d,x) :=
    (contDiffAt_const.mul (contDiffAt_fst.comp (d,x) contDiffAt_fst)).neg.exp
  apply (he.mul hi).analyticAt.congr
  refine Eventually.of_forall fun y => ?_
  simp only [Atlas.z,scaled_w,map_mul,Atlas.core,Atlas.cw,size]
  exact congrArg (· * _) ((eval y.2).commutes _).symm

#print axioms Atlas.analytic_P
#print axioms Atlas.analytic_w

end ADM.Quantum.TorusAtlas
