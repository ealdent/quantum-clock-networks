import GravConditionalWindow

/-! # Diagonal observations see no conditional gravitational motion -/

noncomputable section
namespace ADM.Quantum.GravJoint.Conditional
open MeasureTheory Set Filter Polynomial
open HalfFock.Dilation (Weighted μ WJ WJ_ae WJ_dense poly_mem norm_weighted)
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2160

open Cone.KG.Observe.Measurement (project project_square)
variable {S T : Set ℝ}

theorem diagonal_blind (f : ℝ → ℂ) (B : Weighted →L[ℂ] Weighted)
    (h : ∀ v, ⇑(B v) =ᵐ[μ] fun z => f z * v z) (a : ℝ) :
    ⟪ray a,B (ray a)⟫_ℂ = ∫ z, f z ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h (ray a),ray_ae a] with z e d
  rw [e,d,RCLike.inner_apply,mul_assoc,phase_conj,← phase_add,add_neg_cancel,phase_zero,mul_one]

theorem diagonal_probability (ht : MeasurableSet T) (a : ℝ) :
    ‖project μ ht (ray a)‖^2 = μ.real T := by
  rw [project_square]
  have e : (∫ _ in T, (1:ℝ) ∂μ) = μ.real T := by rw [setIntegral_const,smul_eq_mul,mul_one]
  refine Eq.trans ?_ e
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (ray_ae a)] with z h
  rw [h,phase_norm,one_pow]

/-- The joint position distribution factors exactly for every slope k. -/
theorem independent (hs : MeasurableSet S) (ht : MeasurableSet T) (k : ℝ) :
    ‖Rate.thetaEvent ht (window hs (state k))‖^2 = μ.real S * μ.real T := by
  rw [window,← Rate.event_commute]
  change ‖window hs (Rate.thetaEvent ht (state k))‖^2 = _
  rw [window_norm]
  have e : (∫ _ in S, μ.real T ∂μ) = μ.real S * μ.real T := by
    rw [setIntegral_const,smul_eq_mul]
  refine Eq.trans ?_ e
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (state_ae k),
    ae_restrict_of_ae (Rate.thetaEvent_ae ht (state k))] with t a b
  rw [b,a,diagonal_probability]

theorem conditional_diagonal (hs : MeasurableSet S) (ht : MeasurableSet T)
    (hpos : 0 < μ.real S) (k : ℝ) :
    ‖Rate.thetaEvent ht (selected hs k)‖^2 = μ.real T := by
  rw [selected,map_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _),mul_pow,inv_pow,window_probability,independent,
    inv_mul_cancel_left₀ hpos.ne']

theorem reference_off_diagonal (r : ℝ) (f : ℝ → ℂ) :
    ¬ (∀ v, ⇑(reference r v) =ᵐ[μ] fun z => f z * v z) := by
  intro h
  apply reference_not_diagonal r (a:=1) one_ne_zero
  apply Lp.ext
  filter_upwards [h (rotate 1 (ray r)),h (ray r),rotate_ae 1 (reference r (ray r)),
    rotate_ae 1 (ray r)] with z a b c d
  rw [a,c,b,d,mul_left_comm]

#print axioms diagonal_blind
#print axioms independent
#print axioms conditional_diagonal
#print axioms reference_off_diagonal
end ADM.Quantum.GravJoint.Conditional
