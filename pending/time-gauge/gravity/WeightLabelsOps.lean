import WeightLabelsBase
import HJRelations

/-! # Dilation weights under the kinetic contraction and both shifts -/
noncomputable section
namespace ADM.Quantum.Weight
open TorusSpace Wheeler HJ
set_option synthInstance.maxHeartbeats 185000
set_option maxHeartbeats 850000

theorem Eigen.contract (N : R) {a b : L} {c d : ℝ} (ha : Eigen a c) (hb : Eigen b d) :
    Eigen ((normal (Interaction.const 0) 0 N).N a b) (c + d - 3/2) := by
  change scaleAt (ofLabel (γ N a b)) = (c + d - 3/2) • ofLabel (γ N a b)
  unfold Eigen at ha hb
  rw [← pairAt_label, HJ.scale_pair, ha, hb, map_smul, LinearMap.smul_apply, map_smul,
    ← add_smul, ← add_smul, show (-3/2 : ℝ) + c + d = c + d - 3/2 by ring]

theorem Odd.contract (N : R) {a b : L} (ha : Odd a) (hb : Odd b) :
    Odd ((normal (Interaction.const 0) 0 N).N a b) := by
  obtain ⟨m,hm⟩ := ha
  obtain ⟨n,hn⟩ := hb
  refine ⟨m+n-1,?_⟩
  rw [show ((↑(m+n-1:ℤ) : ℝ)+1/2) = ((m:ℝ)+1/2)+((n:ℝ)+1/2)-3/2 by push_cast; ring]
  exact hm.contract N hn

/-- The shift acts as a real directional derivative on labels. The sign of
the weight change follows from the order of the two vector field derivatives. -/
theorem Eigen.direction (s : region.calculus.Shift) (w : ℝ)
    (h : ∀ z, metricDilation.dX z (s.X z) - s.dX z (metricDilation.X z) = w • s.X z)
    {a : L} {c : ℝ} (ha : Eigen a c) : Eigen (s.S a) (c-w) := by
  have e : scaleAt (directionAt s (ofLabel a)) = directionAt s (scaleAt (ofLabel a)) -
      w • directionAt s (ofLabel a) := by
    simp only [directionAt_label, scaleAt_label]
    apply Subtype.ext
    funext z
    simp only [Submodule.coe_sub, Submodule.coe_smul_of_tower, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, ofLabel_eval]
    rw [metricDilation.value, s.value, s.value, s.diff, metricDilation.diff,
      region.calculus.symm z a (metricDilation.X z) (s.X z)]
    have eh := congrArg (region.calculus.pair (region.calculus.momentum z a)) (h z)
    rw [map_sub, map_smul, smul_eq_mul] at eh
    linear_combination -eh
  unfold Eigen at ha ⊢
  rw [← directionAt_label, e, ha, map_smul]
  exact (_root_.sub_smul c w _).symm

theorem Odd.shift (X : Vec R) {a : L} (ha : Odd a) : Odd ((tangent X).S a) := by
  obtain ⟨m,hm⟩ := ha
  refine ⟨m,?_⟩
  simpa only [sub_zero] using hm.direction (tangent X) 0
    (fun z => by rw [dilation_tangent_bracket, zero_smul])

/-- The metric-dependent deformation shift carries one inverse metric. -/
theorem Odd.deform (N M : R) {a : L} (ha : Odd a) : Odd ((deform N M).S a) := by
  obtain ⟨m,hm⟩ := ha
  refine ⟨m-1,?_⟩
  rw [show ((↑(m-1:ℤ) : ℝ)+1/2) = ((m:ℝ)+1/2)-1 by push_cast; ring]
  exact hm.direction _ 1 (fun z => by rw [dilation_deform_bracket, one_smul])

#print axioms Eigen.contract
#print axioms Odd.contract
#print axioms Eigen.direction
#print axioms Odd.shift
#print axioms Odd.deform
end ADM.Quantum.Weight
