import SliceReductionVacuum

/-! # Testing the obstruction on a single normalized physical vector -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Reduction
open scoped InnerProduct Real
open ContinuousLinearMap Pair LocalAction.Torus
variable {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {J : E →ₗᵢ[ℂ] F} {T : X → (F →ₗᵢ[ℂ] F)}

/-- The witness is a unit vector of the specified Hilbert space. -/
theorem unit_test {A B : Op E} (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B)
    {R : ℝ} (hR : 0 ≤ R) (hr : R < ‖A*B-B*A‖) :
    ∃ v : E, ‖v‖ = 1 ∧ R < ‖⟪v,(A*B-B*A) v⟫_ℂ‖ := by
  by_contra! hs
  refine hr.not_ge (norm_of_skew ha hb hR ?_)
  intro v
  by_cases hv : v = 0
  · simp [hv]
  let w := (‖v‖:ℂ)⁻¹ • v
  have hw : ‖w‖ = 1 := by
    rw [show w = (‖v‖:ℂ)⁻¹ • v from rfl,norm_smul,norm_inv,Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have he : (‖v‖:ℂ) • w = v := smul_inv_smul₀ (by exact_mod_cast norm_ne_zero_iff.mpr hv) v
  have hn : ‖⟪(‖v‖:ℂ) • w,(A*B-B*A) ((‖v‖:ℂ) • w)⟫_ℂ‖ ≤ R * ‖v‖^2 := by
    rw [map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,norm_mul,norm_mul,
      Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hs w hw)
      (norm_nonneg v)) (norm_nonneg v)).trans_eq ?_
    ring
  rwa [he] at hn

def test (v : F) : Op F →L[ℝ] ℂ :=
  ((innerSL ℂ v).restrictScalars ℝ).comp ((ContinuousLinearMap.apply ℂ F v).restrictScalars ℝ)

omit [CompleteSpace F] in
theorem test_apply (v : F) (P : Op F) : test v P = ⟪v,P v⟫_ℂ := rfl

omit [CompleteSpace F] in
theorem test_norm {v : F} (hv : ‖v‖ = 1) : ‖test v‖ ≤ 1 := by
  apply (test v).opNorm_le_bound zero_le_one
  intro P
  rw [test_apply,one_mul]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [hv,one_mul]
  exact (P.le_opNorm _).trans_eq (by rw [hv,mul_one])
#print axioms unit_test
#print axioms test_apply
#print axioms test_norm

end Reduction

end ADM.Slice
