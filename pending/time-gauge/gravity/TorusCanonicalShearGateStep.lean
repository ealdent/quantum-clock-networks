import SlicePhaseBase

/-! # Uniform first-order pulse error in operator norm -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate.Synthesis
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open ADM.Slice (kick kick_unitary kick_norm)
open ADM.Slice.GroupLaw (kick_zero kick_add phase_deriv kick_bound)
open ADM.Slice.Pair (Op)
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1200000
set_option maxRecDepth 3200
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {S T : Op E} {H M t : ℝ}


theorem displacement (h : IsSelfAdjoint S) (t : ℝ) : ‖kick t S - 1‖ ≤ |t| * ‖S‖ := by
  have hk (r : ℝ) : ‖kick r S * (Complex.I • S)‖ ≤ ‖S‖ := by
    refine (norm_mul_le _ _).trans ?_
    rw [norm_smul,Complex.norm_I,one_mul]
    exact (mul_le_mul_of_nonneg_right (kick_bound h _) (norm_nonneg _)).trans_eq (one_mul _)
  have he := (convex_uIcc (0:ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r => kick r S) (f' := fun r => kick r S * (Complex.I • S))
    (C := ‖S‖) (fun r _ => (phase_deriv S r).hasDerivWithinAt) (fun r _ => hk r)
    left_mem_uIcc right_mem_uIcc
  dsimp only at he
  rw [kick_zero,sub_zero,Real.norm_eq_abs,mul_comm ‖S‖] at he
  exact he

def term (t : ℝ) (S : Op E) := t • (Complex.I • S)

omit [CompleteSpace E] in
theorem term_size (t : ℝ) (S : Op E) : ‖term t S‖ = |t| * ‖S‖ := by
  rw [term,norm_smul,norm_smul,Complex.norm_I,one_mul,Real.norm_eq_abs]

theorem step (h : IsSelfAdjoint S) (ht : 0 ≤ t) :
    ‖kick t S - 1 - term t S‖ ≤ t^2 * ‖S‖^2 := by
  have hd (r : ℝ) : HasDerivAt (fun z : ℝ => kick z S - term z S)
      ((kick r S - 1) * (Complex.I • S)) r := by
    simpa only [term,sub_mul,one_mul,one_smul] using
      (phase_deriv S r).sub ((hasDerivAt_id' r).smul_const (Complex.I • S))
  have hk (r : ℝ) (hr : r ∈ Icc (0:ℝ) t) :
      ‖(kick r S - 1) * (Complex.I • S)‖ ≤ (t*‖S‖)*‖S‖ := by
    refine (norm_mul_le _ _).trans ?_
    rw [norm_smul,Complex.norm_I,one_mul]
    refine mul_le_mul_of_nonneg_right ((displacement h r).trans ?_) (norm_nonneg _)
    rw [abs_of_nonneg hr.1]
    exact mul_le_mul_of_nonneg_right hr.2 (norm_nonneg _)
  have he := (convex_Icc (0:ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun z => kick z S - term z S) (f' := fun r => (kick r S - 1) * (Complex.I • S))
    (C := t*‖S‖*‖S‖) (fun r _ => (hd r).hasDerivWithinAt) hk
    (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht)
  dsimp only at he
  rw [kick_zero,show term 0 S = 0 by rw [term,zero_smul],sub_zero,sub_zero,
    Real.norm_eq_abs,abs_of_nonneg ht,sub_right_comm] at he
  exact he.trans_eq (by ring)

#print axioms displacement
#print axioms step
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate.Synthesis
