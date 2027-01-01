import TorusStripeBlocks
import TorusStripeSlope

/-! # At the node only components with odd temporal multiplicity survive -/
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


theorem plane_nn (F : ℝ → Leaf) (k l : I) :
    riemann F none none (some k) (some l) = 0 := by
  have e (a b : I) : (∑ j, (F 0).A j b * (F 0).K a j) =
      act (F 0).K (F 0).A a b := sum_congr rfl fun _ _ => mul_comm _ _
  simp only [riemann,Spacetime.eD,Leaf.bracket,Leaf.gamma,Fintype.sum_option,
    map_zero,mul_zero,zero_mul,sub_zero,zero_add,sum_sub_distrib,e]
  exact sub_eq_zero.mpr ((F 0).KA_sym _ _)

namespace Launch
variable (h : Launch s H p F)
include h

theorem node_A (i j : I) :
    eval node ((F 0).A i j) = H * eval node (delta i j) := by rw [h.A,expansion_node]

theorem node_K (i j : I) :
    eval node ((F 0).K i j) = H * eval node ((F 0).m.q i j) := by
  rw [h.K,h.q]
  simp only [Pi.smul_apply,map_smul,smul_eq_mul,expansion_node]
  ring

theorem node_prod (T : Tensor R) (i j : I) :
    eval node (act T (F 0).A i j) = eval node (T i j) * H := by
  simp only [act,map_sum,map_mul,h.node_A,delta,apply_ite,map_one,map_zero,
    mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]

theorem node_radial (i j : I) :
    components H F node none (some i) none (some j) = 0 := by
  rw [components,h.lower]
  simp only [map_add,map_sub,map_mul,eval_constField,h.shape_trace,wave_node,
    h.node_prod,h.node_K,Leaf.metric,if_true,reduceCtorEq,if_false]
  ring

theorem node_upper (i j : I) :
    components H F node (some i) none none (some j) = 0 := by
  rw [components,h.upper]
  simp only [map_add,map_sub,map_mul,eval_constField,h.shape_trace,wave_node,
    h.node_prod,h.node_A,Leaf.metric,map_neg,map_one,reduceCtorEq,if_false,
    Option.some.injEq]
  by_cases he : i = j <;> simp only [delta,he,if_true,if_false,map_one,map_zero] <;> ring

theorem node_spatial (i j k l : I) :
    components H F node (some i) (some j) (some k) (some l) = 0 := by
  rw [components,h.all_spatial]
  simp only [map_sub,map_mul,h.node_K,h.node_A,Leaf.metric,Option.some.injEq,delta,
    apply_ite,map_one,map_zero]
  split_ifs <;> ring

theorem node_even (i j k l : Axis) (he : parity i j k l = 1) :
    components H F node i j k l = 0 := by
  cases i <;> cases j <;> cases k <;> cases l <;> norm_num [parity,sig] at he
  · exact repeat_components _ _ _ _ _ _
  · simp [components,plane_nn]
  · exact h.node_radial _ _
  · rw [switch_components,h.node_radial,neg_zero]
  · exact h.node_upper _ _
  · rw [switch_components,h.node_upper,neg_zero]
  · exact repeat_components _ _ _ _ _ _
  · exact h.node_spatial _ _ _ _

theorem node_odd :
    components H F node none (some 1) (some 0) (some 1) = -(Real.exp (2*s)*H*p) := by
  rw [components,h.mixed_K,h.node_derivative]
  simp
end Launch

#print axioms Launch.node_even
#print axioms Launch.node_odd

end ADM.Quantum.TorusAtlas.Stripe
