import TorusRateForce

/-! # All analytic input momentum coordinates including the homogeneous shear -/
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

theorem Atlas.kw_analytic (u : Atlas s c) (hd : Ball s u.t d) (i j : I) :
    Local.JointAt d (fun y => u.kw y i j) := by
  intro x
  have he : ContDiffAt ℝ ω (fun y : State × Point => Real.exp (2*y.1.1)) (d,x) :=
    (contDiffAt_const.mul (contDiffAt_fst.comp (d,x) contDiffAt_fst)).exp
  apply (he.mul ((u.analytic_pw hd x i j).contDiffAt.sub
    (u.analytic_zw hd x i j).contDiffAt)).analyticAt.congr
  refine Eventually.of_forall fun y => ?_
  simp only [Atlas.pw,Pi.add_apply,Pi.smul_apply,map_add,map_smul,smul_eq_mul,
    add_sub_cancel_right,← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]

def Gauge.innerCanonical (d : State) : Tensor R :=
  Real.exp (2*d.1) • b.rawMomentum d + (2:ℝ) • u.kw d

theorem Gauge.innerCanonical_analytic (hd : Ball s u.t d) (i j : I) (x : Point) :
    AnalyticAt ℝ (read b.innerCanonical i j) (d,x) := by
  have he : ContDiffAt ℝ ω (fun y : State × Point => Real.exp (2*y.1.1)) (d,x) :=
    (contDiffAt_const.mul (contDiffAt_fst.comp (d,x) contDiffAt_fst)).exp
  unfold read
  simp only [innerCanonical,Pi.add_apply,Pi.smul_apply,map_add,map_smul,smul_eq_mul]
  exact ((he.mul (b.rawMomentum_analytic hd i j x).contDiffAt).add
    (contDiffAt_const.mul (u.kw_analytic hd i j x).contDiffAt)).analyticAt

#print axioms Atlas.kw_analytic
#print axioms Gauge.innerCanonical_analytic

end ADM.Quantum.TorusAtlas
