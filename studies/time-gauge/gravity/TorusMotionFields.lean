import TorusMotionLipschitz

/-! # Local analytic fields on the strong atlas -/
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

theorem center_ball (u : Atlas s c) : Ball s u.t (center s) := u.near.self_of_nhds

theorem weaken_joint (h : JointAt (weaken (center s)) F) :
    JointAt (center s) (fun d => F (weaken d)) := by
  intro x
  let A : Input × Point →L[ℝ] Input × Point :=
    (weaken.comp (ContinuousLinearMap.fst ℝ _ _)).prod (ContinuousLinearMap.snd ℝ _ _)
  exact (h x).comp (f:=A) (g:=fun z : Input × Point => eval z.2 (F z.1))
    (x:=(center s,x)) (A.analyticAt _)

theorem joint_q (u : Atlas s c) (i j : I) :
    JointAt (center s) (fun d => (g (u.core d)).q i j) :=
  weaken_joint (F:=fun d => (g (u.cw d)).q i j)
    fun x => (u.analytic_record (u.bounds.q i j) (center_ball u).relaxed x).analyticAt

theorem joint_P (u : Atlas s c) (i j : I) :
    JointAt (center s) (fun d => u.P d i j) :=
  weaken_joint (F:=fun d => u.pw d i j)
    fun x => u.analytic_pw (center_ball u).relaxed x i j

theorem joint_w (u : Atlas s c) :
    JointAt (center s) (fun d => (g (u.core d)).w) :=
  weaken_joint (F:=fun d => (g (u.cw d)).w)
    fun x => (u.analytic_record u.bounds.inv (center_ball u).relaxed x).analyticAt

theorem joint_b (u : Atlas s c) (i j : I) :
    JointAt (center s) (fun d => (g (u.core d)).b i j) := by
  have hc : JointAt (center s) (fun d => cof (g (u.core d)).q i j) :=
    weaken_joint (F:=fun d => cof (g (u.cw d)).q i j)
      fun x => (u.analytic_record (u.cofactor i j) (center_ball u).relaxed x).analyticAt
  exact ((joint_w u).mul (joint_w u)).mul hc

theorem joint_v (u : Atlas s c) :
    JointAt (center s) (fun d => (g (u.core d)).v) := by
  intro x
  have h (d : Input) (x : Point) :
      eval x (g (u.core d)).w * eval x (g (u.core d)).v = 1 := by
    rw [mul_comm,← map_mul,(g (u.core d)).volume,map_one]
  have hn : eval x (g (u.core (center s))).w ≠ 0 := left_ne_zero_of_mul_eq_one (h _ _)
  apply ((joint_w u x).inv hn).congr
  exact Eventually.of_forall fun p => inv_eq_of_mul_eq_one_right (h p.1 p.2)

theorem q_center (u : Atlas s c) : (g (u.core (center s))).q = delta := by
  rw [u.metric,u.X_eq (center_ball u)]
  simp [center]

theorem P_center (u : Atlas s c) : u.P (center s) = 0 :=
  Osgood.Static.momentum_zero (u:=u) (e:=0) (r:=s) (center_ball u)

#print axioms center_ball
#print axioms weaken_joint
#print axioms joint_q
#print axioms joint_P
#print axioms joint_w
#print axioms joint_b
#print axioms joint_v
#print axioms q_center
#print axioms P_center

end ADM.Quantum.Motion
