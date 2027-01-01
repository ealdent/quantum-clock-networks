import TorusMotionCurvatureBase
import TorusMotionTaylorData
import TorusStripeReadIntegral

/-! # Weighted curvature with the lapse frozen at an independent atlas datum

The metric is affine in the full free position. The normalized lapse equals
one at the centre, and its entire first spatial jet is jointly analytic.
-/
noncomputable section
namespace ADM.Quantum.Motion.Moving.Curv
open TorusSpace Wheeler Filter
open scoped Topology ContDiff
open TorusAtlas (Atlas Ball Gauge frame)
open EinsteinVertex (gradient raised)
open Taylor (point)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusAtlas.Local (JointAt)
open TorusAtlas (weaken)
variable {s c : ℝ} {u : Atlas s c} {d z : Input}

/-- Includes the constant shears and all nonzero modes. -/
def X (d z : Input) : Tensor R := frame (d.2.1 - z.2.1)

/-- Freeze the lapse at the reference, with the normalization of the ADM generator. -/
def m (b : Gauge u) (z : Input) : R := (-c/4 : ℝ) • b.N z

def A (b : Gauge u) (d z : Input) : ℝ := avg (m b z * rho (u.core d))

/-- The derivative acts on the first argument only. -/
def gap (b : Gauge u) (d z : Input) : ℝ :=
  A b d z - A b z z - fderiv ℝ (fun y => A b y z) z (d-z)

theorem X_free (d z : Input) : LatticeAtlas.Free (X d z) := TorusAtlas.frame_free _

theorem metric_add (hd : Ball s u.t d) (hz : Ball s u.t z) :
    (g (u.core d)).q = (g (u.core z)).q + X d z := by
  rw [u.metric,u.metric,u.X_eq hd,u.X_eq hz,X,map_sub]
  abel

theorem N_center (b : Gauge u) : b.N (center s) = (-4/c : ℝ) • (1:R) := by
  have hz : TorusAtlas.residual u (center s) ((-4/c:ℝ) • (1:R)) 0 = 0 := by
    have h₁ : TorusMetric.drift s (u.core (center s)) 0 = 0 := by
      funext i j
      simp [TorusMetric.drift,TorusMetric.bend,TorusMetric.normal,pair,both]
    have h₂ (q : Tensor R) : lie chart 0 q = 0 := by
      funext i j
      simp [lie]
    rw [TorusAtlas.residual,P_center,show (center s).1 = s from rfl,h₁,add_zero,
      h₂,add_zero,smul_assoc,one_smul,smul_smul,
      show (-4/c:ℝ)*(-c/2) = 2 by field_simp [u.branch]; norm_num,sub_self]
  refine ((b.unique (center_ball u) _ 0).mp ?_).1.symm
  rw [hz]
  simpa only [map_zero] using TorusAtlas.frame_free 0

theorem m_center (b : Gauge u) : m b (center s) = 1 := by
  rw [m,N_center,smul_smul,show (-c/4:ℝ)*(-4/c) = 1 by field_simp [u.branch],one_smul]

private theorem joint_pull {F : Input → R} (h : JointAt (weaken z) F) :
    JointAt z (fun y => F (weaken y)) := by
  intro x
  let T : Input × Point →L[ℝ] Input × Point :=
    (weaken.comp (ContinuousLinearMap.fst ℝ _ _)).prod (ContinuousLinearMap.snd ℝ _ _)
  exact (h x).comp (f:=T) (g:=fun p : Input × Point => eval p.2 (F p.1))
    (x:=(z,x)) (T.analyticAt _)

theorem m_joint (b : Gauge u) (hz : Ball s u.t z) : JointAt z (m b) :=
  (joint_pull (b.N_joint hz.relaxed)).scale _

theorem rho_joint (hz : Ball s u.t z) : JointAt z (fun y => rho (u.core y)) := by
  have hq : TorusAtlas.Local.TensorRegular z u.core (fun _ => metric.q) := by
    intro i j
    apply TorusAtlas.Local.coordinate
    exact joint_pull (F:=fun y => (g (u.cw y)).q i j)
      fun x => (u.analytic_record (u.bounds.q i j) hz.relaxed x).analyticAt
  have hw : JointAt z (fun y => (g (u.core y)).w) :=
    joint_pull (F:=fun y => (g (u.cw y)).w)
      fun x => (u.analytic_record u.bounds.inv hz.relaxed x).analyticAt
  have hv := TorusAtlas.Local.volume (TorusAtlas.Local.det_regular hq) hw
  have hb : TorusAtlas.Local.TensorRegular z u.core (fun _ => metric.b) :=
    TorusAtlas.Local.inverse_regular hq hv.1
  have hr : TorusAtlas.Local.Regular z u.core (fun _ => metric.ric) :=
    hb.pair (TorusAtlas.Local.ricci_regular (TorusAtlas.Local.connection hq hb))
  simpa only [map_mul,read_v,EinsteinKinetic.read_ric,rho] using (hv.2.mul hr).read

theorem A_smooth (b : Gauge u) (hd : Ball s u.t d) (hz : Ball s u.t z) :
    ContDiffAt ℝ 2 (fun y => A b y z) d := by
  have hm : JointAt d (fun _ => m b z) := by
    intro x
    have hc : ContDiffAt ℝ ω (fun p : Input × Point => (z,p.2)) (d,x) := by fun_prop
    exact (m_joint b hz x).comp (f:=fun p : Input × Point => (z,p.2))
      (g:=fun p : Input × Point => eval p.2 (m b p.1)) (x:=(d,x))
      hc.analyticAt
  exact TorusAtlas.Stripe.smooth_avg (hm.mul (rho_joint hd))

#print axioms X_free
#print axioms metric_add
#print axioms N_center
#print axioms m_center
#print axioms m_joint
#print axioms rho_joint
#print axioms A_smooth
end ADM.Quantum.Motion.Moving.Curv
