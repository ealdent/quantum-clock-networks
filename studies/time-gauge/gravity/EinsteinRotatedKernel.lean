import EinsteinRotatedBase

/-! The two connection factors in the intrinsic cubic action are contracted
in an orthonormal frame. This proof also applies to orientation reversal. -/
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

variable (O : Frame) (A : Tensor ℝ) (H K : Connection ℝ) (d : ℝ)

theorem first_view : EinsteinVertex.first d H =
    d • (slice H + (fun i => transpose (slice H i)) - H) := rfl

theorem trp_first : EinsteinVertex.first d (trp O H) = trp O (EinsteinVertex.first d H) := by
  rw [first_view, first_view, trp_scale, trp_sub, trp_add, trp_slice, trp_transpose]

theorem trp_raised : raised (rot O A) (trp O H) = trp O (raised A H) := by
  have v (D : Tensor ℝ) (G : Connection ℝ) :
      slice (raised D G) = fun i => act D (slice G i) := rfl
  have e : slice (raised (rot O A) (trp O H)) = slice (trp O (raised A H)) := by
    rw [v, trp_slice, trp_slice, v, trp_act]
  exact funext fun i => funext fun j => congrFun (congrFun e j) i

theorem trp_square : squareJet d (rot O A) (trp O H) = trp O (squareJet d A H) := by
  have v (D : Tensor ℝ) (G : Connection ℝ) :
      squareJet d D G = d • ((fun i => act (G i) D) + (fun i => act D (G i))) := rfl
  rw [v, v, trp_scale, trp_add, trp_act_right, trp_act]

theorem trp_cross : EinsteinVertex.cross d (rot O A) (trp O H) = trp O (EinsteinVertex.cross d A H) := by
  rw [EinsteinVertex.cross, EinsteinVertex.cross, trp_square, trp_first, trp_first, trp_raised, trp_sub]

theorem trace_rot (i : I) :
    trace (trp O H) i = ∑ a, O.mat i a * trace H a := by
  simp only [trace, trp_slice, trp_view]
  rw [← pair_delta, pair_sum]
  simp only [pair_mul, pair_delta, rot_diag]

theorem rot_contract : EinsteinVertex.contract (rot O A) (trp O H) (trp O K) = EinsteinVertex.contract A H K := by
  simp only [EinsteinVertex.contract, pair_sub, pair_mul, sum_sub_distrib]
  congr 1
  · rw [← collapse O (fun j i => pair A (act (H i) (slice K j)))]
    simp only [trp_slice, trp_view, sum_act, act_sum, scale_act, act_scale,
      pair_sum, pair_mul, rot_act, rot_pair, mul_assoc, mul_sum]
  · rw [← collapse O (fun j i => trace H i * pair A (K j))]
    simp only [trace_rot, trp_view, pair_sum, pair_mul, rot_pair, sum_mul, mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem rot_kernel :
    EinsteinVertex.kernel d (rot O A) (trp O H) (trp O K) = EinsteinVertex.kernel d A H K := by
  have aux (U V : Connection ℝ) : EinsteinVertex.contract delta (trp O U) (trp O V) = EinsteinVertex.contract delta U V := by
    simpa only [rot_delta] using rot_contract O delta U V
  simp only [EinsteinVertex.kernel, trp_first, trp_cross, ← rot_neg, rot_contract, aux]

#print axioms rot_kernel
end ADM.Quantum.HJ.TensorCubic.Rotate
