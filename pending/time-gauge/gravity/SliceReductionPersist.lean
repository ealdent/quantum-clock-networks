import SliceReductionState

/-! # A derivative witness persists at all sufficiently close unequal times -/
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
variable {G : ℝ → X → Op E} {c D k M N r t d : ℝ}
  {A : X → Op F} {B : Op F} {x y : X}

/-- Linear lower bound even if the two readings already fail to commute
at equal time. In that case continuity alone suffices. -/
theorem deriv_lower {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : ℝ → Z} {V : Z} {R : ℝ} (hf : HasDerivAt f V r) (hR : R < ‖V‖) :
    ∀ᶠ t : ℝ in 𝓝[≠] r, R * |t-r| < ‖f t‖ := by
  by_cases hz : f r = 0
  · have hq := (hasDerivAt_iff_tendsto_slope.mp hf).norm.eventually (lt_mem_nhds hR)
    filter_upwards [hq,self_mem_nhdsWithin] with t ht he
    have hp := abs_pos.mpr (sub_ne_zero.mpr (show t ≠ r from he))
    rw [slope_def_module,hz,sub_zero,norm_smul,Real.norm_eq_abs,abs_inv,inv_mul_eq_div] at ht
    exact (lt_div_iff₀ hp).mp ht
  have hl : Tendsto (fun t : ℝ => R * |t-r|) (𝓝 r) (𝓝 0) := by
    simpa using (show Continuous (fun t : ℝ => R * |t-r|) by fun_prop).tendsto r
  exact (hl.eventually_lt hf.continuousAt.norm (norm_pos_iff.mpr hz)).filter_mono
    nhdsWithin_le_nhds

omit [CompleteSpace F] in
theorem test_persists {P : ℝ → Op F} {V : Op F} {v : F} {R : ℝ}
    (B : Op F) (hr : HasDerivAt P V r) (hs : R < ‖⟪v,(B*V-V*B) v⟫_ℂ‖) :
    ∀ᶠ t : ℝ in 𝓝[≠] r, R * |t-r| < ‖⟪v,(B*P t-P t*B) v⟫_ℂ‖ := by
  have he := (hr.const_mul B).fun_sub (hr.mul_const B)
  exact deriv_lower ((test v).hasFDerivAt.comp_hasDerivAt r he) hs
#print axioms deriv_lower
#print axioms test_persists

end Reduction

end ADM.Slice
