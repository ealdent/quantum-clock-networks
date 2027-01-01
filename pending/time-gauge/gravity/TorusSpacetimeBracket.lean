import TorusSpacetimeLapse
import TorusSpacetimeFrame

/-! # The commutators of the moving frame as derivatives of its components -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Spacetime
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000


namespace Leaf
variable (f : Leaf)

/-- Coordinate components of the frame vectors. The upper index comes first. -/
def component : Form
  | none,none => f.U
  | none,some _ => 0
  | some k,none => -(f.U * f.X k)
  | some k,some i => delta i k

theorem component_space (F : ℝ → Leaf) (s k : Axis) (j : I) :
    eD (F 0) s (fun t => (F t).component k (some j)) = 0 := by
  cases k <;> cases s <;> simp only [component,eD,nD_zero,map_zero]
  · apply nD_constant
    exact congrFun (congrFun (flow_delta (F 0).X (C:=chart)) j) _
  · unfold delta
    split <;> simp

theorem component_time (F : ℝ → Leaf) (k : Axis) (i : I) :
    -eD (F 0) (some i) (fun t => (F t).component k none) =
      ∑ l, (F 0).bracket l none (some i) * (F 0).component k l := by
  cases k with
  | none =>
    simp only [eD,component,inverse_derivative,Fintype.sum_option,bracket,mul_zero,
      sum_const_zero,add_zero,neg_neg,mul_comm]
  | some k =>
    have hj : (∑ i', (F 0).J i i' * (delta i' k)) = (F 0).J i k := by simp [delta]
    simp only [eD,component,map_neg,neg_neg,Derivation.leibniz,smul_eq_mul,
      inverse_derivative,Fintype.sum_option,bracket,hj]
    change _ = _ + (F 0).U * chart.d i ((F 0).X k)
    ring

/-- The actual Lie bracket, computed by differentiating the frame vectors
in covering coordinates, expressed again in that frame. -/
theorem bracket_components (F : ℝ → Leaf) (k i j : Axis) :
    eD (F 0) i (fun t => (F t).component k j) -
      eD (F 0) j (fun t => (F t).component k i) =
        ∑ l, (F 0).bracket l i j * (F 0).component k l := by
  cases i <;> cases j
  · simp [bracket]
  · rw [component_space,zero_sub,component_time]
  · rename_i i
    have e (l : Axis) : (F 0).bracket l (some i) none =
        -(F 0).bracket l none (some i) := by cases l <;> rfl
    rw [component_space,sub_zero]
    have h := component_time F k i
    rw [← neg_inj,h,← sum_neg_distrib]
    exact sum_congr rfl fun l _ => by rw [e]; ring
  · rw [component_space,component_space]
    simp [bracket]

end Leaf

#print axioms Leaf.bracket_components

end ADM.Quantum.TorusAtlas.Spacetime
