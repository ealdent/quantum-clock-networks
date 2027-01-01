import TorusStripeGauge

/-! # The actual extrinsic curvature at launch -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Stripe
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1300000
variable {s H p : ℝ} {u : Atlas s (-4*H)} {d : State} {z : Q}

open Spacetime (leaf Leaf)
open TorusModuli.Hamilton (motion)
open EinsteinKinetic (T_scale)
open TorusMetric (rescaled_motion)
open Helix (constField eval_constField)

private theorem act_rate (k : ℝ) (A B : Tensor R) :
    act (k • A) B = k • act A B := by
  rw [T_scale,T_scale k (act A B),scale_act]

theorem unit_rate (b : Gauge u) (d : State) :
    motion (u.z d) 1 0 (u.W d).P = (2:R) • (leaf b d).K := by
  rw [Leaf.motion_eq,motion,one_smul]
  have he : lie chart (0:Vec R) (g (u.z d)).q = 0 := by funext i j; simp [lie]
  rw [he,add_zero]
  rfl

variable (hd : Ball s u.t (data s H p)) (hp : SmallWave p) (b : Gauge u)
include hd hp

theorem extrinsic :
    (leaf b (data s H p)).K = Real.exp (2*s) • expansion H p := by
  have he := unit_rate b (data s H p)
  have hl : lie chart (0:Vec R) (delta : Tensor R) = 0 := by funext i j; simp [lie]
  have ht : motion (u.z (data s H p)) 1 0 (u.W (data s H p)).P =
      Real.exp (2*s) • (2:ℝ) • expansion H p := by
    rw [Atlas.W,Atlas.z,rescaled_motion,one_smul,core hd,flat_q,momentum hd hp,
      show (data s H p).1 = s from rfl,hl,add_zero,twice_expansion]
  rw [ht] at he
  funext i j
  apply eval_ext; intro x
  have e := congrArg (fun A : Tensor R => eval x (A i j)) he
  simp only [Pi.smul_apply,smul_eq_mul,map_smul,map_mul,map_ofNat] at e ⊢
  linarith only [e]

theorem mixed : (leaf b (data s H p)).A = expansion H p := by
  let f := leaf b (data s H p)
  have he : act f.m.q f.A = Real.exp (2*s) • expansion H p := extrinsic hd hp b
  have hq : f.m.q = Real.exp (2*s) • (delta : Tensor R) := actual_metric hd
  rw [hq,act_rate,delta_act] at he
  exact (smul_right_injective (Tensor R) (Real.exp_pos (2*s)).ne') he

theorem trace (x : Point) :
    eval x (leaf b (data s H p)).S = H * (3 + eval x (wave p)^2/2) := by
  rw [Leaf.S,mixed hd hp b]
  simp [diag,expansion,block,Fin.sum_univ_three,map_smul]
  ring

theorem trace_gap (hne : p ≠ 0) :
    eval 0 (leaf b (data s H p)).S ≠ eval node (leaf b (data s H p)).S := by
  rw [trace hd hp b,trace hd hp b,wave_zero,wave_node]
  exact fun h => (mass_pos hne).ne' (by
    have e := mul_left_cancel₀ (branch u) h
    unfold mass; linarith only [e])

#print axioms mixed
#print axioms trace_gap

end ADM.Quantum.TorusAtlas.Stripe
