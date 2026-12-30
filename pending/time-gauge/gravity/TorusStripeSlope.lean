import TorusStripeLaunch

/-! # The first spatial derivatives of K, A and the shift strain -/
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


theorem slope (p : ℝ) (k : I) : eval 0 (chart.d k (wave p)) = 0 := by
  simp [wave,d_cs,apply_ite]

theorem slope_sq (p : ℝ) (k : I) : eval 0 (chart.d k (wave p^2)) = 0 := by
  simp [sq,Derivation.leibniz,slope]

theorem offset_second (p : ℝ) (k i : I) :
    eval 0 (chart.d k (chart.d i (offset p))) = 0 := by
  by_cases h : i = 0
  · rw [h,offset_d,map_sub,Helix.d_constField,sub_zero,slope_sq]
  · rw [offset_transverse p h,map_zero,map_zero]

theorem expansion_crest (H p : ℝ) (i j k : I) :
    eval 0 (chart.d k (expansion H p i j)) = 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [expansion,block,Derivation.map_smul,slope]

theorem expansion_node (H p : ℝ) (i j : I) :
    eval node (expansion H p i j) = H * eval node (delta i j) := by
  fin_cases i <;> fin_cases j <;> simp [expansion,block,delta,node,axis]

namespace Launch
variable (h : Launch s H p F)
include h

theorem dA (i j k : I) : eval 0 (chart.d k ((F 0).A i j)) = 0 := by
  rw [h.A,expansion_crest]

theorem dK (i j k : I) : eval 0 (chart.d k ((F 0).K i j)) = 0 := by
  rw [h.K,Pi.smul_apply,Pi.smul_apply,Derivation.map_smul,map_smul,expansion_crest,smul_zero]

theorem dJ (i j k : I) : eval 0 (chart.d k ((F 0).J i j)) = 0 := by
  simp only [Leaf.J,h.X,Pi.smul_apply,smul_eq_mul,Derivation.leibniz,h.dU,mul_zero,add_zero,
    map_mul,jac]
  fin_cases j <;> simp [shift,axial,Derivation.map_smul,offset_second]

theorem dB (i j k : I) : eval 0 (chart.d k ((F 0).B i j)) = 0 := by
  rw [Leaf.B,map_add,map_add,h.dA,h.dJ,zero_add]

theorem node_derivative :
    eval node (chart.d 0 ((F 0).K 1 1) - chart.d 1 ((F 0).K 0 1)) =
      -(Real.exp (2*s) * H * p) := by
  rw [h.K]
  simp [expansion,block,Derivation.map_smul,wave,d_cs,node,axis]
  ring

end Launch

#print axioms Launch.dB
#print axioms Launch.node_derivative

end ADM.Quantum.TorusAtlas.Stripe
