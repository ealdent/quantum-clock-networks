import TorusAntiWickGlobalOrder

/-! # A quadratic estimate for the response to small changes in a symbol -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open Bargmann (coherentCoeff mono weight weight_pos)
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 900000

open ProbabilityTheory

variable {ι : Type} [DecidableEq ι]
variable (f : (ι → ℂ) → ℝ) (hf : Measurable f) {C : ℝ} (hC : ∀ z, |f z| ≤ C)
include hf hC

/-- The square of a compressed real multiplier is dominated by the
compression of its square. This works without uniform convergence. -/
theorem operator_square (x : Fock ι) :
    ‖operator f hf hC x‖^2 ≤ ∫ z, |f z|^2 * ‖analyze ι x z‖^2 ∂law ι := by
  have hv : MemLp (fun z => (f z : ℂ) * analyze ι x z) 2 (law ι) := by
    apply (Lp.memLp (analyze ι x)).of_le_mul (c:=C)
      ((Complex.continuous_ofReal.measurable.comp hf).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable _))
    filter_upwards with z
    rw [Pi.mul_apply,Function.comp_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hC z) (norm_nonneg _)
  let v := hv.toLp _
  have he : operator f hf hC x = (analyze ι).toContinuousLinearMap.adjoint v := by
    apply ext_inner_left ℂ
    intro y
    rw [operator_inner,ContinuousLinearMap.adjoint_inner_right,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hv.coeFn_toLp] with z hz
    change _ = ⟪analyze ι y z,hv.toLp _ z⟫_ℂ
    rw [hz,RCLike.inner_apply]
    ring
  have hA : ‖(analyze ι).toContinuousLinearMap‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (by simp)
  have hB : ‖(analyze ι).toContinuousLinearMap.adjoint‖ ≤ 1 := by
    rwa [LinearIsometryEquiv.norm_map]
  have hx : ‖operator f hf hC x‖ ≤ ‖v‖ := by
    rw [he]
    simpa using (analyze ι).toContinuousLinearMap.adjoint.le_of_opNorm_le hB v
  apply (pow_le_pow_left₀ (norm_nonneg _) hx 2).trans_eq
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,Complex.ofReal_pow]
  change (RCLike.ofReal ‖v‖ : ℂ)^2 = _
  rw [← inner_self_eq_norm_sq_to_K,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hv.coeFn_toLp] with z hz
  change ⟪hv.toLp _ z,hv.toLp _ z⟫_ℂ = _
  rw [inner_self_eq_norm_sq_to_K,hz,norm_mul,Complex.norm_real,Real.norm_eq_abs,← mul_pow,
    Complex.ofReal_pow]
  rfl

#print axioms operator_square

end ADM.Quantum.AntiWick.Infinite
