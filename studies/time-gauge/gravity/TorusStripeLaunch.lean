import TorusStripeConnection
import TorusStripeContraction

/-! # Data at launch for the curvature computation -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Stripe
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1300000
variable {s H p : ℝ} {u : Atlas s (-4*H)} {d : State} {z : Q}

open Spacetime (leaf Leaf Axis path riemann start)
open Homogeneous (ADMAt)
open Helix (constField eval_constField)
variable {γ : ℝ → State} {τ : ℝ} {b : Gauge u} {F : ℝ → Leaf}


/-- The small part of the vacuum equations and the solved data which determine
the curvature components used in the sign test. -/
structure Launch (s H p : ℝ) (F : ℝ → Leaf) : Prop where
  evo : Spacetime.Evolution F (constField (3*(-4*H)^2/16))
  q : (F 0).m.q = Real.exp (2*s) • (delta : Tensor R)
  flat : (F 0).m.G = 0
  spatial : ricci chart (F 0).m.G = 0
  A : (F 0).A = expansion H p
  K : (F 0).K = Real.exp (2*s) • expansion H p
  N : (F 0).N = lapse H p
  X : (F 0).X = shift p
  crest : ∀ a i j, eval 0 (Spacetime.nD (F 0) (fun t => (F t).m.G a i j)) = 0

theorem launch (h : ADMAt b γ 0) (hi : γ 0 = data s H p) (hp : SmallWave p) :
    Launch s H p (path b γ 0) := by
  have hd := h.inside
  rw [hi] at hd
  refine ⟨Spacetime.evolution h,?_,?_,?_,?_,?_,?_,?_,normal_connection h hi hp⟩
  all_goals rw [start,hi]
  · exact actual_metric hd
  · change (g (u.z (data s H p))).G = _
    rw [Atlas.z,EinsteinKinetic.scaled_connection,core hd,HJ.origin_connection]
  · change ricci chart (g (u.z (data s H p))).G = _
    rw [Atlas.z,EinsteinKinetic.scaled_connection,core hd,HJ.origin_ricci]
  · exact mixed hd hp b
  · exact extrinsic hd hp b
  · exact (gauge hd hp b).1
  · exact (gauge hd hp b).2

namespace Launch
variable (h : Launch s H p F)
include h

theorem grad_N : grad chart (F 0).N = 0 := by
  funext i
  simp [h.N,lapse,grad]

theorem a : (F 0).a = 0 := by rw [Leaf.a,h.grad_N,smul_zero]

theorem raised : (F 0).raised = 0 := by
  rw [Leaf.raised,h.a]
  funext i; simp [applyVec]

theorem D : (F 0).D = 0 := by
  rw [Leaf.D,Leaf.Hess,h.grad_N,h.spatial]
  funext i j; simp [jac,lowerConn]

theorem dU (i : I) : chart.d i (F 0).U = 0 := by
  have e := congrArg (chart.d i) (F 0).unit
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,show chart.d i (F 0).N = 0 from
    congrFun h.grad_N i,mul_zero,add_zero,show chart.d i 1 = 0 by simp] at e
  rw [← (F 0).cancel' (chart.d i (F 0).U),e,mul_zero]

theorem shape_trace (x : Point) :
    eval x (F 0).S = H * (3 + eval x (wave p)^2/2) := by
  rw [Leaf.S,h.A,expansion,block_scale,block_diag]
  simp only [map_smul,map_pow,map_sub,map_add,map_one,smul_eq_mul]
  ring

end Launch

#print axioms launch
#print axioms Launch.dU

end ADM.Quantum.TorusAtlas.Stripe
