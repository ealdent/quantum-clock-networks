import GravConditionalState

/-! # Commuting spectral and coherent tests at finite clock resolution -/

noncomputable section
namespace ADM.Quantum.GravJoint.Conditional
open MeasureTheory Set Filter Polynomial
open HalfFock.Dilation (Weighted μ WJ WJ_ae WJ_dense poly_mem norm_weighted)
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2160

variable {S T : Set ℝ}

/-- Restrict to a measurable window of the actual variance T via its
sharp log-variance projection. -/
def window (hs : MeasurableSet S) : Space →L[ℂ] Space :=
  Rate.logEvent (hs.preimage Real.measurable_exp)

theorem window_ae (hs : MeasurableSet S) (v : Space) :
    ⇑(window hs v) =ᵐ[μ] S.indicator ⇑v := by
  filter_upwards [Rate.logEvent_ae (hs.preimage Real.measurable_exp) v,
    HalfFock.Dilation.law_pos] with t h ht
  by_cases he : t ∈ S <;> simp [window,h,Real.exp_log ht,he]

theorem window_norm (hs : MeasurableSet S) (v : Space) :
    ‖window hs v‖^2 = ∫ t in S, ‖v t‖^2 ∂μ := by
  rw [Rate.norm_sq,← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [window_ae hs v] with t e
  by_cases h : t ∈ S <;> simp [e,h]

theorem window_probability (hs : MeasurableSet S) (k : ℝ) :
    ‖window hs (state k)‖^2 = μ.real S := by
  rw [window_norm]
  have e : (∫ _ in S, (1:ℝ) ∂μ) = μ.real S := by rw [setIntegral_const,smul_eq_mul,mul_one]
  refine Eq.trans ?_ e
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (state_ae k)] with t h
  rw [h,ray_norm,one_pow]

def coherent (r : ℝ) : Space →L[ℂ] Space := (reference r).compLpL 2 μ

theorem coherent_ae (r : ℝ) (v : Space) :
    ⇑(coherent r v) =ᵐ[μ] fun t => reference r (v t) := (reference r).coeFn_compLpL v

theorem coherent_idem (r : ℝ) (v : Space) : coherent r (coherent r v) = coherent r v := by
  apply Lp.ext
  filter_upwards [coherent_ae r (coherent r v),coherent_ae r v] with t a b
  rw [a,b,reference_idem]

theorem coherent_selfAdjoint (r : ℝ) : IsSelfAdjoint (coherent r) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro v w
  simp only [ContinuousLinearMap.coe_coe]
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coherent_ae r v,coherent_ae r w] with t a b
  rw [a,b,reference_symmetric]

theorem commute (hs : MeasurableSet S) (r : ℝ) (v : Space) :
    coherent r (window hs v) = window hs (coherent r v) := by
  apply Lp.ext
  filter_upwards [coherent_ae r (window hs v),window_ae hs (coherent r v),coherent_ae r v,
    window_ae hs v] with t a b c d
  by_cases ht : t ∈ S <;> simp [a,b,c,d,ht]

theorem joint_probability (hs : MeasurableSet S) (k r : ℝ) :
    ‖coherent r (window hs (state k))‖^2 = ∫ t in S, response r (k * clock t) ∂μ := by
  rw [commute,window_norm]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (state_ae k),ae_restrict_of_ae (coherent_ae r (state k))]
    with t a b
  rw [b,a,born]

/-- Unit vector after a successful window test. The normalization
statement below requires a positive-mass window. -/
def selected (hs : MeasurableSet S) (k : ℝ) : Space :=
  (‖window hs (state k)‖:ℂ)⁻¹ • window hs (state k)

theorem selected_norm (hs : MeasurableSet S) (hpos : 0 < μ.real S) (k : ℝ) :
    ‖selected hs k‖ = 1 := by
  have h : ‖window hs (state k)‖ ≠ 0 := by
    exact fun he => hpos.ne' (by rw [← window_probability hs k,he]; norm_num)
  rw [selected,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _),inv_mul_cancel₀ h]

theorem selected_probability (hs : MeasurableSet S) (k r : ℝ) :
    ‖coherent r (selected hs k)‖^2 =
      (∫ t in S, response r (k * clock t) ∂μ) / μ.real S := by
  rw [selected,map_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _),mul_pow,inv_pow,window_probability,joint_probability,div_eq_mul_inv,mul_comm]

theorem coherent_split (r : ℝ) (v : Space) :
    ‖v - coherent r v‖^2 + ‖coherent r v‖^2 = ‖v‖^2 := by
  have h : ⟪v - coherent r v,coherent r v⟫_ℂ = 0 := by
    rw [inner_sub_left]
    have e := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (coherent_selfAdjoint r))
      v (coherent r v)
    change ⟪coherent r v,coherent r v⟫_ℂ = ⟪v,coherent r (coherent r v)⟫_ℂ at e
    rw [e,coherent_idem,sub_self]
  simpa only [sub_add_cancel,pow_two] using (norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h).symm

theorem normalized_outcomes (hs : MeasurableSet S) (hpos : 0 < μ.real S) (k r : ℝ) :
    ‖selected hs k - coherent r (selected hs k)‖^2 + ‖coherent r (selected hs k)‖^2 = 1 := by
  rw [coherent_split,selected_norm hs hpos,one_pow]

#print axioms window_probability
#print axioms coherent_selfAdjoint
#print axioms coherent_idem
#print axioms commute
#print axioms joint_probability
#print axioms selected_norm
#print axioms selected_probability
#print axioms normalized_outcomes
end ADM.Quantum.GravJoint.Conditional
