import TorusAntiWickOrder

/-! # Volume-sensitive operator bound, independent of particle count -/
noncomputable section
namespace ADM.Quantum.AntiWick
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open Bargmann (coherentCoeff mono weight weight_pos)
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 900000

theorem norm_of_inner_bound {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A : E →L[ℂ] E) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ x y, ‖⟪x,A y⟫_ℂ‖ ≤ ‖x‖ * (B*‖y‖)) : ‖A‖ ≤ B := by
  refine A.opNorm_le_bound hB fun y => ?_
  by_cases hy : A y = 0
  · rw [hy,norm_zero]; positivity
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hy)
  have e := h (A y) y
  simpa [inner_self_eq_norm_sq_to_K,norm_pow,pow_two] using e


variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable (f : (ι → ℂ) → ℝ) (hf : Measurable f) {C : ℝ} (hC : ∀ z, |f z| ≤ C)

include hf hC

theorem operator_area {E : Set (ι → ℂ)} (hE : volume E ≠ ⊤)
    (hs : ∀ z ∉ E, f z = 0) :
    ‖operator f hf hC‖ ≤ C * (area ι).real E := by
  have hc := bound_nonneg f hC
  refine norm_of_inner_bound _ (by positivity) fun x y => ?_
  have he (z : ι → ℂ) (hz : z ∉ E) :
      ⟪x,coherent z⟫_ℂ * (f z : ℂ) * ⟪coherent z,y⟫_ℂ = 0 := by simp [hs z hz]
  rw [operator_inner,← setIntegral_eq_integral_of_forall_compl_eq_zero he]
  refine (norm_setIntegral_le_of_norm_le_const (C:=‖x‖*C*‖y‖) (area_lt_top hE) ?_).trans_eq ?_
  · intro z _
    have hx : ‖⟪x,coherent z⟫_ℂ‖ ≤ ‖x‖ := by
      simpa using norm_inner_le_norm (𝕜:=ℂ) x (coherent z)
    have hy : ‖⟪coherent z,y⟫_ℂ‖ ≤ ‖y‖ := by
      simpa using norm_inner_le_norm (𝕜:=ℂ) (coherent z) y
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul (mul_le_mul hx (hC z) (abs_nonneg _) (norm_nonneg _)) hy
      (norm_nonneg _) (by positivity)
  · ring

theorem operator_small {E : Set (ι → ℂ)} (hE : volume E ≠ ⊤)
    (hs : ∀ z ∉ E, f z = 0) :
    ‖operator f hf hC‖ ≤ C * volume.real E / π ^ Fintype.card ι := by
  rw [mul_div_assoc,← area_real]
  exact operator_area f hf hC hE hs

theorem matrix_norm (μ ν : Multiset ι) : ‖matrix f μ ν‖ ≤ C := by
  rw [← operator_matrix f hf hC]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [(basis ι).orthonormal.1,one_mul]
  simpa only [(basis ι).orthonormal.1,mul_one] using
    (operator f hf hC).le_of_opNorm_le (operator_norm f hf hC) (basis ι ν)

variable (g : (ι → ℂ) → ℝ) (hg : Measurable g) {D : ℝ} (hD : ∀ z, |g z| ≤ D)
include hg hD

theorem operator_sub {K : ℝ} (h : ∀ z, |f z - g z| ≤ K) :
    operator f hf hC - operator g hg hD = operator (fun z => f z - g z) (hf.sub hg) h := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  rw [ContinuousLinearMap.sub_apply,inner_sub_right,operator_inner,operator_inner,operator_inner,
    ← integral_sub (weak_integrable f hf hC x y) (weak_integrable g hg hD x y)]
  refine integral_congr_ae ?_
  filter_upwards with z
  rw [Complex.ofReal_sub]
  ring

theorem operator_distance {K : ℝ} (h : ∀ z, |f z - g z| ≤ K) :
    ‖operator f hf hC - operator g hg hD‖ ≤ K := by
  rw [operator_sub f hf hC g hg hD h]
  exact operator_norm _ _ _

#print axioms operator_small
#print axioms matrix_norm
#print axioms operator_distance

end ADM.Quantum.AntiWick
