import TensorCubicRays

/-! Orthogonal covariance of the finite-dimensional tensor coefficient.
No rotation of the torus or its marking is needed. -/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic.Rotate
open TorusSpace Filter Finset
open LatticeTT EinsteinVertex
open Flow.DeSitter Flow.DeSitter.Torus
open TensorForm (Ray Forward forward_ne)
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2304
set_option maxHeartbeats 850000

structure Frame where
  mat : Tensor ℝ
  left : act (transpose mat) mat = delta
  right : act mat (transpose mat) = delta

def rot (O : Frame) (A : Tensor ℝ) : Tensor ℝ := both O.mat A

def trp (O : Frame) (H : Connection ℝ) : Connection ℝ :=
  fun i j k => ∑ a, O.mat i a * rot O (H a) j k

variable (O : Frame) (A B : Tensor ℝ) (H K : Connection ℝ) (s : ℝ)

theorem collapse (D : Tensor ℝ) :
    (∑ k, ∑ i, ∑ j, O.mat k i * O.mat k j * D i j) = ∑ i, D i i := by
  have h (i j : I) : ∑ k, O.mat k i * O.mat k j = delta i j :=
    congrFun (congrFun O.left i) j
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp [← sum_mul, h, delta]

theorem rot_act : act (rot O A) (rot O B) = rot O (act A B) := by
  simp only [rot, both_act, act_assoc]
  rw [← act_assoc (transpose O.mat), O.left, delta_act]

theorem rot_delta : rot O delta = delta := by
  rw [rot, both_act, delta_act, O.right]

theorem rot_pair : pair (rot O A) (rot O B) = pair A B := by
  rw [rot, rot, both_act, both_act, pair_act, ← act_assoc, O.left, delta_act,
    pair_act_right, transpose_transpose, act_assoc, O.left, act_delta]

theorem rot_diag : diag (rot O A) = diag A := by
  rw [← pair_delta, ← pair_delta A, ← rot_pair O delta A, rot_delta]

theorem rot_neg : rot O (-A) = -rot O A := by
  simp only [rot, both_act, neg_act, act_neg]

theorem trp_view (i : I) : trp O H i = ∑ a, O.mat i a • rot O (H a) := by
  funext j k
  simp only [trp, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem trp_slice : slice (trp O H) = trp O (slice H) := by
  funext i j k
  simp only [slice, trp, rot, both, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  ring

theorem trp_transpose :
    (fun i => transpose (trp O H i)) = trp O (fun i => transpose (H i)) := by
  funext i
  simp only [trp_view, transpose_sum, transpose_scale, rot, both_transpose]

theorem trp_add : trp O (H + K) = trp O H + trp O K := by
  funext i
  simp only [trp_view, Pi.add_apply, rot, both_add, smul_add, sum_add_distrib]

theorem trp_sub : trp O (H - K) = trp O H - trp O K := by
  funext i
  simp only [trp_view, Pi.sub_apply, rot, both_sub, smul_sub, sum_sub_distrib]

theorem trp_scale : trp O (s • H) = s • trp O H := by
  funext i
  simp only [trp_view, Pi.smul_apply, rot, both_mul, Finset.smul_sum, smul_comm s]

theorem trp_act :
    trp O (fun i => act A (H i)) = fun i => act (rot O A) (trp O H i) := by
  funext i
  simp only [trp_view, act_sum, act_scale, rot_act]

theorem trp_act_right :
    trp O (fun i => act (H i) A) = fun i => act (trp O H i) (rot O A) := by
  funext i
  simp only [trp_view, sum_act, scale_act, rot_act]

#print axioms trp_slice
#print axioms trp_act
end ADM.Quantum.HJ.TensorCubic.Rotate
