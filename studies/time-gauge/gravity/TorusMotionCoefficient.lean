import TorusMotionJoint

/-! # Scalar constraint near an arbitrary small shear -/
noncomputable section
namespace ADM.Quantum.Motion
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace Wheeler
open LatticeLift (kin)
open TorusAtlas (Atlas Ball Coord frame)
open TorusAtlas.Clip (Window)
open TorusModuli (Hom)
open TorusStaticKin (lap hess correction reduce)
open Real (exp sqrt)
variable {s c a : ℝ} {u : Atlas s c} {d : TorusAtlas.State} {z : Q}
  {f g₀ : R} {X A B : Tensor R} {V : Vec R}
open TorusAtlas.Local (JointAt)
open TorusAtlas (weaken)
open TorusLapse (Cap)
variable {ε : ℝ} {F : Input → R}

open TorusAtlas.Complementary (mid)

theorem joint_alpha (h : JointAt (center s) F) (c : ℝ) :
    JointAt (center s) (fun d => alpha c d.1 • F d) := by
  intro x
  simp only [map_smul,smul_eq_mul]
  have ha : ContDiff ℝ ω (fun p : Input × Point => alpha c p.1.1) := by
    unfold alpha
    fun_prop
  exact (ha.contDiffAt.analyticAt).mul (h x)

theorem mid_self (P : Tensor R) : mid P P = P := by
  rw [mid,smul_add,← add_smul,show (1/2:ℝ)+1/2=1 by norm_num,one_smul]

theorem joint_scalar (u : Atlas s c) (i j : I) :
    JointAt (center s) (fun d => scalarTest u d i j) := by
  have hm (i j : I) :
      JointAt (center s) (fun d => mid (u.P d) (u.P (low d)) i j) :=
    ((joint_P u i j).add (joint_P u i j).low).scale (1/2)
  exact (joint_q u i j).sub (joint_alpha
    (joint_bend (P:=fun d => mid (u.P d) (u.P (low d))) u hm i j) c)

theorem scalar_center (u : Atlas s c) : scalarTest u (center s) = delta := by
  rw [scalarTest,low_center,mid_self,P_center,q_center]
  have hh (z : Q) : TorusMetric.bend z 0 = 0 := by
    ext i j
    simp [TorusMetric.bend,TorusMetric.normal,both,pair]
  rw [hh,smul_zero,sub_zero]

theorem scalar_lip (u : Atlas s c) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ p in 𝓝 (center s,center s), ∀ x,
      Cap x (scalarTest u p.1 - scalarTest u p.2) (K * ‖p.1 - p.2‖) :=
  tensor_lip (A:=scalarTest u) (joint_scalar u)

theorem scalar_small (u : Atlas s c) (he : 0 < ε) :
    ∀ᶠ d in 𝓝 (center s), ∀ x, Cap x (scalarTest u d - delta) ε := by
  have h (i j : I) : JointAt (center s) (fun _ => (delta : Tensor R) i j) := by
    unfold delta
    split
    · exact JointAt.one
    · exact JointAt.zero
  exact tensor_small (A:=fun d => scalarTest u d - delta)
    (fun i j => (joint_scalar u i j).sub (h i j)) (by simp [scalar_center]) he

theorem coefficient_small (u : Atlas s c) (he : 0 < ε) :
    ∀ᶠ d in 𝓝 (center s),
      (∀ x, Cap x ((g (u.core (low d))).q - scalarTest u d) ε) ∧
      (∀ x k, Cap x (dT chart k ((g (u.core (low d))).q - scalarTest u d)) ε) := by
  let A := fun d => (g (u.core (low d))).q - scalarTest u d
  have h (i j : I) : JointAt (center s) (fun d => A d i j) :=
    (joint_q u i j).low.sub (joint_scalar u i j)
  have hz : A (center s) = 0 := by simp [A,scalar_center,low_center,q_center]
  have hd (i j k : I) : chart.d k (A (center s) i j) = 0 := by simp [hz]
  filter_upwards [tensor_small h hz he,tensor_grad_small h hd he] with d h₁ h₂
  exact ⟨h₁, fun x k i j => h₂ x i j k⟩
#print axioms joint_alpha
#print axioms mid_self
#print axioms joint_scalar
#print axioms scalar_center
#print axioms scalar_lip
#print axioms scalar_small
#print axioms coefficient_small

end ADM.Quantum.Motion
