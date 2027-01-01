import TorusAntiWickGlobalOperator

/-! # Translation selection for symbols depending on arbitrarily many modes -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open Bargmann (coherentCoeff mono weight weight_pos)
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 900000

open ProbabilityTheory

open Bargmann (phase phase_norm)
private def unitary (a : ℂ) (ha : ‖a‖ = 1) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun z := a*z
  invFun z := a⁻¹*z
  left_inv z := by dsimp; rw [inv_mul_cancel_left₀ (norm_ne_zero_iff.mp (by rw [ha]; norm_num))]
  right_inv z := by dsimp; rw [mul_inv_cancel_left₀ (norm_ne_zero_iff.mp (by rw [ha]; norm_num))]
  map_add' _ _ := mul_add _ _ _
  map_smul' r z := by rw [RingHom.id_apply,mul_smul_comm]
  norm_map' z := by change ‖a*z‖ = ‖z‖; rw [norm_mul,ha,one_mul]


theorem plane_turn (a : ℂ) (ha : ‖a‖ = 1) : plane.map (fun z => a*z) = plane := by
  let e := unitary a ha
  change plane.map e = plane
  ext s hs
  rw [Measure.map_apply e.continuous.measurable hs,plane_apply,plane_apply,
    ← integral_indicator (e.continuous.measurable hs),← integral_indicator hs]
  have h := e.measurePreserving.integral_comp e.toMeasurableEquiv.measurableEmbedding
    (s.indicator density)
  rw [← h]
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : e z ∈ s
  · rw [Set.indicator_of_mem (show z ∈ e ⁻¹' s from hz),Set.indicator_of_mem hz,
      density,density,e.norm_map]
  · rw [Set.indicator_of_notMem (show z ∉ e ⁻¹' s from hz),Set.indicator_of_notMem hz]

variable {ι : Type}

theorem law_turn (w : ι → ℝ) (t : ℝ) : MeasurePreserving (turn w t) (law ι) (law ι) := by
  have h (i : ι) : Measurable (fun z : ℂ => phase w t i * z) := measurable_id.const_mul _
  refine ⟨measurable_pi_lambda _ fun i => (h i).comp (measurable_pi_apply i),?_⟩
  unfold turn law
  rw [Measure.infinitePi_map_pi _ h]
  congr 1
  funext i
  exact plane_turn _ (phase_norm w t i)

theorem law_integral_turn (w : ι → ℝ) (t : ℝ) (g : (ι → ℂ) → ℂ) :
    (∫ z, g (turn w t z) ∂law ι) = ∫ z, g z ∂law ι := by
  let e : (ι → ℂ) ≃ᵐ (ι → ℂ) :=
    MeasurableEquiv.piCongrRight (fun i => (unitary _ (phase_norm w t i)).toMeasurableEquiv)
  exact (law_turn w t).integral_comp e.measurableEmbedding g

variable [DecidableEq ι]

theorem coeff_turn (w : ι → ℝ) (t : ℝ) (μ : Multiset ι) (z : ι → ℂ) :
    coeff μ (turn w t z) = character w t μ * coeff μ z := by
  have hm : mono μ (turn w t z) =
      character w t μ * mono μ z := by
    induction μ using Multiset.induction_on with
    | empty => simp [character]
    | cons i μ ih =>
      rw [Bargmann.mono_cons,ih,Bargmann.mono_cons]
      simp only [turn,phase,character,Multiset.map_cons,Multiset.sum_cons,mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]
      ring
  rw [coeff,coeff,hm,mul_div_assoc]

theorem selection {w : ι → ℝ} {f : (ι → ℂ) → ℝ}
    (hf : Invariant w f) {μ ν : Multiset ι} (h : matrix f μ ν ≠ 0) :
    (μ.map w).sum = (ν.map w).sum := by
  by_contra he
  let t := π / ((μ.map w).sum - (ν.map w).sum)
  have hp : character w t μ *
      conj (character w t ν) = -1 := by
    rw [character,character,← Complex.exp_conj,← Complex.exp_add,map_mul,Complex.conj_ofReal,
      Complex.conj_I,mul_neg,← sub_eq_add_neg,← sub_mul,← Complex.ofReal_sub,← mul_sub,
      show t * ((μ.map w).sum - (ν.map w).sum) = π from div_mul_cancel₀ _ (sub_ne_zero.mpr he),
      Complex.exp_pi_mul_I]
  have eq := law_integral_turn w t (fun z => coeff μ z * (f z : ℂ) * conj (coeff ν z))
  have ee : matrix f μ ν = -1 * matrix f μ ν := by
    rw [matrix,← integral_const_mul,← eq]
    apply integral_congr_ae
    filter_upwards with z
    rw [coeff_turn,coeff_turn,hf,map_mul,← hp]
    ring
  exact h (by linear_combination ee / 2)


#print axioms law_turn
#print axioms selection

end ADM.Quantum.AntiWick.Infinite
