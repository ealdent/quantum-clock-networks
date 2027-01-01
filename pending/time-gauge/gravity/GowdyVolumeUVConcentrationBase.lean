import GowdyVolumeUVGumbelBase
import Mathlib.Analysis.Calculus.MeanValue

/-! # Distribution function and peak density of the logarithmic noise -/
noncomputable section
namespace ADM.Gowdy.VolumeUVGamma
open MeasureTheory Set Filter
open scoped Topology ENNReal
set_option maxHeartbeats 600000

variable {α l u : ℝ}

theorem noise_Ioi (ha : 0 < α) (c : ℝ) :
    (noise α).real (Ioi c) =
      Real.exp (-Real.exp (c/α - Real.eulerMascheroniConstant)) := by
  let f (x : ℝ) := α * (Real.log x + Real.eulerMascheroniConstant)
  have hf : Measurable f := by unfold f; fun_prop
  have hpre : f ⁻¹' Ioi c ∩ Ioi 0 = Ioi (Real.exp (c/α - Real.eulerMascheroniConstant)) := by
    ext x
    have he (hx : 0 < x) : x ∈ f ⁻¹' Ioi c ↔
        Real.exp (c/α - Real.eulerMascheroniConstant) < x := by
      rw [← Real.lt_log_iff_exp_lt hx,sub_lt_iff_lt_add,div_lt_iff₀' ha]
      rfl
    constructor
    · exact fun h => (he h.2).mp h.1
    · intro h
      have hx := (Real.exp_pos _).trans h
      exact ⟨(he hx).mpr h,hx⟩
  rw [noise,measureReal_def,Measure.map_apply hf measurableSet_Ioi,expo,
    withDensity_apply _ (measurableSet_Ioi.preimage hf),
    Measure.restrict_restrict (measurableSet_Ioi.preimage hf),hpre,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi _)
      (ae_of_all _ fun x => (Real.exp_pos _).le),
    integral_exp_neg_Ioi,ENNReal.toReal_ofReal (Real.exp_pos _).le]

theorem noise_Iic (ha : 0 < α) (c : ℝ) :
    (noise α).real (Iic c) =
      1 - Real.exp (-Real.exp (c/α - Real.eulerMascheroniConstant)) := by
  rw [← compl_Ioi,measureReal_compl measurableSet_Ioi,measureReal_univ_eq_one,noise_Ioi ha]

theorem noise_Iic_deriv (ha : 0 < α) (c : ℝ) :
    HasDerivAt (fun t => (noise α).real (Iic t))
      (Real.exp ((c/α - Real.eulerMascheroniConstant) -
        Real.exp (c/α - Real.eulerMascheroniConstant)) / α) c := by
  simp only [noise_Iic ha]
  refine (((((hasDerivAt_id' c).div_const α).sub_const
    Real.eulerMascheroniConstant).exp.neg.exp).const_sub 1).congr_deriv ?_
  rw [Pi.neg_apply,sub_eq_add_neg _ (Real.exp _),Real.exp_add]
  ring

theorem noise_Iic_peak (ha : 0 < α) :
    HasDerivAt (fun t => (noise α).real (Iic t))
      (1/(Real.exp 1*α)) (α*Real.eulerMascheroniConstant) := by
  refine (noise_Iic_deriv ha _).congr_deriv ?_
  rw [mul_div_cancel_left₀ _ ha.ne',sub_self,Real.exp_zero,zero_sub,Real.exp_neg]
  ring

theorem noise_Ioc (ha : 0 < α) (h : l ≤ u) :
    (noise α).real (Ioc l u) ≤ (u-l)/(Real.exp 1*α) := by
  let F (x : ℝ) := (noise α).real (Iic x)
  have hd (x : ℝ) (_ : x ∈ Icc l u) : ‖deriv F x‖ ≤ 1 / (Real.exp 1*α) := by
    unfold F
    rw [(noise_Iic_deriv ha x).deriv,Real.norm_eq_abs,abs_of_nonneg (by positivity),
      ← div_div,one_div,← Real.exp_neg]
    apply div_le_div_of_nonneg_right _ ha.le
    apply Real.exp_le_exp.mpr
    linarith only [Real.add_one_le_exp (x/α - Real.eulerMascheroniConstant)]
  have hm := (convex_Icc l u).norm_image_sub_le_of_norm_deriv_le
    (f := F) (fun x _ => (noise_Iic_deriv ha x).differentiableAt)
    hd (left_mem_Icc.mpr h) (right_mem_Icc.mpr h)
  rw [← Iic_diff_Iic,measureReal_diff (Iic_subset_Iic.mpr h) measurableSet_Iic]
  refine (le_abs_self _).trans ?_
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h)] at hm
  exact hm.trans_eq (by ring)

/-- The coefficient of width cannot be reduced, even just for intervals
starting at the mode of the distribution. -/
theorem noise_Ioc_optimal (ha : 0 < α) {B : ℝ}
    (h : ∀ l u : ℝ, l ≤ u → (noise α).real (Ioc l u) ≤ B * (u-l)) :
    1/(Real.exp 1*α) ≤ B := by
  let m := α*Real.eulerMascheroniConstant
  have ht := (hasDerivAt_iff_tendsto_slope_left_right.mp (noise_Iic_peak ha)).2
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with t ht'
  have hm : m < t := ht'
  have hb := h m t hm.le
  rw [← Iic_diff_Iic,measureReal_diff (Iic_subset_Iic.mpr hm.le) measurableSet_Iic] at hb
  rw [slope_def_field]
  exact (div_le_iff₀ (sub_pos.mpr hm)).mpr hb

#print axioms noise_Ioc_optimal
#print axioms noise_Ioi
#print axioms noise_Iic
#print axioms noise_Iic_deriv
#print axioms noise_Iic_peak
#print axioms noise_Ioc

end ADM.Gowdy.VolumeUVGamma
