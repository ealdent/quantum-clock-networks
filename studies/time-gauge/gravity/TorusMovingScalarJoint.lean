import TorusMovingScalarBase

/-! # Joint regularity of the exact trace coefficient at both endpoints -/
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

namespace Scalar

/-- Multiplicative form of the coefficient used to solve for the
principal scalar curvature variation. -/
def principalA (u : Atlas s c) (d z : Input) :=
  (g (u.core z)).w • ((alpha c d.1)⁻¹ • (scalarA u d z - (g (u.core z)).q))

private theorem sum_joint {F : I → Duo → R} (h : ∀ i, Joint s (F i)) :
    Joint s (fun p => ∑ i, F i p) := by
  simp only [I,Fin.sum_univ_three]
  exact ((h 0).add (h 1)).add (h 2)

theorem alpha_inv_joint {F : Duo → R} (h : Joint s F) (c : ℝ) :
    Joint s (fun p => (alpha c p.1.1)⁻¹ • F p) := by
  intro x
  simp only [map_smul,smul_eq_mul]
  have eq (r : ℝ) : (alpha c r)⁻¹ = c/2 * exp r := by
    rw [alpha,mul_inv,inv_div,Real.exp_neg,inv_inv]
  simp only [eq]
  have ha : ContDiff ℝ ω (fun p : Duo × Point => c/2 * exp p.1.1.1) := by fun_prop
  exact ha.contDiffAt.analyticAt.mul (h x)

theorem joint_A (u : Atlas s c) (i j : I) :
    Joint s (fun p => scalarA u p.1 p.2 i j) := by
  let P (p : Duo) := mid (u.P p.1) (u.P p.2)
  have hp (k l : I) : Joint s (fun p => P p k l) :=
    ((Joint.left (joint_P u k l)).add (Joint.right (joint_P u k l))).scale (1/2)
  have hq (k l : I) := Joint.left (joint_q u k l)
  have hboth : Joint s (fun p => both (g (u.core p.1)).q (P p) i j) := by
    unfold both
    exact sum_joint fun k => (hq i k).mul (sum_joint fun l => (hq j l).mul (hp k l))
  have htr : Joint s (fun p => pair (g (u.core p.1)).q (P p)) := by
    unfold pair
    exact sum_joint fun k => sum_joint fun l => (hq k l).mul (hp k l)
  have hB : Joint s (fun p => TorusMetric.bend (u.core p.1) (P p) i j) :=
    (Joint.left (joint_w u)).mul ((hboth.scale 2).sub (htr.mul (hq i j)))
  exact (Joint.right (joint_q u i j)).sub ((hq i j).sub (alpha_joint hB c))

theorem joint_principalA (u : Atlas s c) (i j : I) :
    Joint s (fun p => principalA u p.1 p.2 i j) :=
  (Joint.right (joint_w u)).mul
    (alpha_inv_joint ((joint_A u i j).sub (Joint.right (joint_q u i j))) c)

end Scalar

theorem scalarA_small (u : Atlas s c) (he : 0 < ε) :
    ∀ᶠ p in 𝓝 (diagonal s), (∀ x, Cap x (scalarA u p.1 p.2) ε) ∧
      (∀ x r, Cap x (dT chart r (scalarA u p.1 p.2)) ε) := by
  have h i j := (Scalar.joint_A u i j).small (by
    change scalarA u (center s) (center s) i j = 0
    rw [scalarA_center]; rfl) he
  have t i j k := ((Scalar.joint_A u i j).d k).small (by
    change chart.d k (scalarA u (center s) (center s) i j) = 0
    simp [scalarA_center]) he
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (h i),
    eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr (t i j)]
    with p hp ht
  exact ⟨fun x i j => hp i j x,fun x k i j => ht i j k x⟩

#print axioms Scalar.joint_A
#print axioms Scalar.joint_principalA
#print axioms scalarA_small

end ADM.Quantum.Motion.Moving
