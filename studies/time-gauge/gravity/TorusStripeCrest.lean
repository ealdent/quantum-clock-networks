import TorusStripeBlocks
import TorusStripeSlope

/-! # At the crest only components with even temporal multiplicity survive -/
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


namespace Launch
variable (h : Launch s H p F)
include h

theorem crest_A (i k l : I) : components H F 0 (some i) none (some k) (some l) = 0 := by
  rw [components,h.mixed_A,map_sub,h.dA,h.dA]
  simp [Leaf.metric]

theorem crest_K (j k l : I) : components H F 0 none (some j) (some k) (some l) = 0 := by
  rw [components,h.mixed_K,map_sub,h.dK,h.dK]
  simp

theorem crest_B (i j l : I) :
    components H F 0 (some i) (some j) none (some l) = 0 := by
  rw [components,h.mixed_B,map_sub,h.crest,h.dB]
  simp [Leaf.metric]

theorem crest_odd (i j k l : Axis) (he : parity i j k l = -1) :
    components H F 0 i j k l = 0 := by
  cases i <;> cases j <;> cases k <;> cases l <;> norm_num [parity,sig] at he
  · simp [components,Spacetime.zero_mixed,Leaf.metric]
  · rw [switch_components]
    simp [components,Spacetime.zero_mixed,Leaf.metric]
  · exact repeat_components _ _ _ _ _ _
  · exact h.crest_K _ _ _
  · exact repeat_components _ _ _ _ _ _
  · exact h.crest_A _ _ _
  · exact h.crest_B _ _ _
  · rw [switch_components,h.crest_B,neg_zero]

theorem crest_even :
    components H F 0 none (some 0) none (some 0) = -(Real.exp (2*s)*H^2*p^2) := by
  rw [components,h.lower]
  simp only [map_add,map_sub,map_mul,eval_constField,h.shape_trace,wave_zero,h.K,h.A,h.q,
    expansion,block_scale,block_act,Leaf.metric,Pi.smul_apply,map_smul,smul_eq_mul,
    reduceCtorEq,if_true,if_false]
  simp [block,delta]
  ring

end Launch

#print axioms Launch.crest_odd
#print axioms Launch.crest_even

end ADM.Quantum.TorusAtlas.Stripe
