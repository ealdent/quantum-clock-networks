import TorusMovingBase
import TorusMovingRhoBase
import TorusMovingBendMixed
import TorusMotionSourceBase

/-! # Exact polarization of the atlas scalar equation at a moving reference

The projection keeps all five constant shears. The equation uses equal
scale at the two endpoints but requires no charge condition. -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter Set TorusSpace Wheeler Finset
open scoped Topology ContDiff
open TorusAtlas (Atlas Gauge Ball frame)
open TorusAtlas.Local (JointAt)
open TorusAtlas.Complementary (mid scalar_polar)
open TorusLapse (Cap)
open TorusStaticKin (reduce)
open LatticeChart (scalarEq)
open Real (exp)
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1400000

variable {s c ε η δ C K A : ℝ} {u : Atlas s c} {d z d' z' : Input}
  {Y : Vec R} {f : R}

/-- Tensor multiplying the momentum increment on the right of the trace equation. -/
def scalarA (u : Atlas s c) (d z : Input) : Tensor R :=
  (g (u.core z)).q - ((g (u.core d)).q -
    alpha c d.1 • TorusMetric.bend (u.core d) (mid (u.P d) (u.P z)))

/-- The remaining scalar contains two spatial derivatives of the displacement. -/
def scalarD (u : Atlas s c) (d z : Input) : R :=
  -pair (displacement d z) (u.P z) + alpha c d.1 •
    (diffK (u.core d) (u.core z) (u.P z) (u.P z) - (rho (u.core d) - rho (u.core z)))

theorem scalar_split (hd : Ball s u.t d) (hz : Ball s u.t z) (hr : d.1 = z.1) :
    pair (g (u.core z)).q (momentum u d z) =
      pair (scalarA u d z) (momentum u d z) + scalarD u d z := by
  have e : pair (momentum u d z) ((g (u.core d)).q -
      alpha c d.1 • TorusMetric.bend (u.core d) (mid (u.P d) (u.P z))) = scalarD u d z := by
    rw [momentum,← scalar_polar,
      show scalarEq (u.core d) (alpha c d.1) (u.P d) = 0 from u.scalar hd,
      scalarEq,scalarD,diffK,rho,rho,
      show pair (g (u.core d)).q (u.P z) =
        pair (g (u.core z)).q (u.P z) + pair (displacement d z) (u.P z)
        from by rw [displacement_metric hd hz,add_pair],
      scalar_reading hz,hr]
    unfold kappa
    simp only [smul_sub]
    abel
  rw [scalarA,sub_pair,pair_comm (_ - _),e,sub_add_cancel]

theorem scalarA_center (u : Atlas s c) : scalarA u (center s) (center s) = 0 := by
  have e : scalarA u (center s) (center s) =
      (g (u.core (center s))).q - scalarTest u (center s) := by
    rw [scalarA,scalarTest,low_center]
  rw [e,scalar_center,q_center,sub_self]

namespace Scalar

/-- The lower order part is an exact multiple of the displacement, with
jointly analytic coefficient vanishing at the central pair. -/
def lower (u : Atlas s c) (d z : Input) : R :=
  alpha c d.1 • diffK (u.core d) (u.core z) (u.P z) (u.P z) - pair (u.P z) (displacement d z)

theorem source_eq (u : Atlas s c) (d z : Input) :
    scalarD u d z = lower u d z - alpha c d.1 • (rho (u.core d) - rho (u.core z)) := by
  rw [scalarD,lower,pair_comm (displacement d z),smul_sub]
  abel

theorem alpha_joint {F : Duo → R} (h : Joint s F) (c : ℝ) :
    Joint s (fun p => alpha c p.1.1 • F p) := by
  intro x
  simp only [map_smul,smul_eq_mul]
  have ha : ContDiff ℝ ω (fun p : Duo × Point => alpha c p.1.1.1) := by
    unfold alpha
    fun_prop
  exact (ha.contDiffAt.analyticAt).mul (h x)

theorem diffK_factored (u : Atlas s c) :
    Factor.Factored s (fun p => diffK (u.core p.1) (u.core p.2) (u.P p.2) (u.P p.2)) := by
  have hp (i j : I) := Factor.bend_factored u (P:=fun p => u.P p.2)
    (fun k l => Joint.right (joint_P u k l)) (P_center u) i j
  have ht : Factor.Factored s (fun p =>
      pair (u.P p.2) (bendDiff (u.core p.1) (u.core p.2) (u.P p.2))) := by
    unfold pair
    exact Factor.Factored.sum fun i => Factor.Factored.sum fun j =>
      (hp i j).mul (Joint.right (joint_P u i j))
  refine (ht.mul (Joint.left (JointAt.one.scale (1/2)))).congr ?_
  filter_upwards with p
  rw [pair_bendDiff]
  apply eval_ext
  intro x
  simp only [map_mul,map_smul,map_one,map_ofNat,smul_eq_mul]
  ring

theorem lower_factored (u : Atlas s c) :
    Factor.Factored s (fun p => lower u p.1 p.2) := by
  obtain ⟨T,hT,hz,he⟩ := diffK_factored u
  refine ⟨fun p => alpha c p.1.1 • T p - u.P p.2,
    fun i j => (alpha_joint (hT i j) c).sub (Joint.right (joint_P u i j)),?_,?_⟩
  · change alpha c (center s).1 • T (diagonal s) - u.P (center s) = 0
    rw [hz,smul_zero,P_center,sub_zero]
  filter_upwards [he] with p hp
  rw [lower,hp,sub_pair,LatticeLift.rate_pair]

#print axioms scalar_split
#print axioms scalarA_center
#print axioms lower_factored

end Scalar

end ADM.Quantum.Motion.Moving
