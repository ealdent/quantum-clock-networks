import TorusAntiWickGlobalBasis

/-! # Bounded operators on Fock space over an unrestricted set of modes -/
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

omit [DecidableEq ι] in
include hf hC in
private theorem product_mem (v : Lp ℂ 2 (law ι)) :
    MemLp (fun z => (f z : ℂ) * v z) 2 (law ι) := by
  apply (Lp.memLp v).of_le_mul (c:=C)
    ((Complex.continuous_ofReal.measurable.comp hf).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable v))
  filter_upwards with z
  rw [Pi.mul_apply,Function.comp_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hC z) (norm_nonneg _)

private def productMap : Lp ℂ 2 (law ι) →ₗ[ℂ] Lp ℂ 2 (law ι) where
  toFun v := (product_mem f hf hC v).toLp _
  map_add' v w := by
    apply Lp.ext
    filter_upwards [(product_mem f hf hC (v+w)).coeFn_toLp,Lp.coeFn_add v w,
      Lp.coeFn_add ((product_mem f hf hC v).toLp _) ((product_mem f hf hC w).toLp _),
      (product_mem f hf hC v).coeFn_toLp,(product_mem f hf hC w).coeFn_toLp] with z e i j a b
    simp only [e,i,j,a,b,Pi.add_apply,mul_add]
  map_smul' a v := by
    apply Lp.ext
    filter_upwards [(product_mem f hf hC (a • v)).coeFn_toLp,Lp.coeFn_smul a v,
      Lp.coeFn_smul a ((product_mem f hf hC v).toLp _),(product_mem f hf hC v).coeFn_toLp]
      with z e i j b
    simp only [e,i,j,b,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_left_comm]

omit [DecidableEq ι] in
include hf hC in
private theorem product_bound (v : Lp ℂ 2 (law ι)) :
    ‖productMap f hf hC v‖ ≤ C * ‖v‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [(product_mem f hf hC v).coeFn_toLp] with z e
  change ‖(product_mem f hf hC v).toLp _ z‖ ≤ _
  rw [e,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hC z) (norm_nonneg _)

private def productCLM : Lp ℂ 2 (law ι) →L[ℂ] Lp ℂ 2 (law ι) :=
  (productMap f hf hC).mkContinuous C (product_bound f hf hC)

def operator : Fock ι →L[ℂ] Fock ι :=
  ((analyze ι).toContinuousLinearMap.adjoint).comp
    ((productCLM f hf hC).comp (analyze ι).toContinuousLinearMap)

include hf hC

theorem operator_norm : ‖operator f hf hC‖ ≤ C := by
  have hA : ‖(analyze ι).toContinuousLinearMap‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (by simp)
  have hD : ‖(analyze ι).toContinuousLinearMap.adjoint‖ ≤ 1 := by
    rwa [LinearIsometryEquiv.norm_map]
  apply ContinuousLinearMap.opNorm_le_bound _ (bound_nonneg f hC)
  intro x
  refine ((analyze ι).toContinuousLinearMap.adjoint.le_of_opNorm_le hD
    (productCLM f hf hC (analyze ι x))).trans ?_
  rw [one_mul]
  simpa only [LinearIsometry.norm_map] using product_bound f hf hC (analyze ι x)


private theorem weak_ae (x y : Fock ι) :
    ∀ᵐ z ∂law ι, ⟪analyze ι x z,productCLM f hf hC (analyze ι y) z⟫_ℂ =
      conj (analyze ι x z) * (f z : ℂ) * analyze ι y z := by
  filter_upwards [(product_mem f hf hC (analyze ι y)).coeFn_toLp] with z he
  change ⟪analyze ι x z,(product_mem f hf hC (analyze ι y)).toLp _ z⟫_ℂ = _
  rw [he,RCLike.inner_apply]
  ring

theorem weak_integrable (x y : Fock ι) :
    Integrable (fun z => conj (analyze ι x z) * (f z : ℂ) * analyze ι y z) (law ι) :=
  (L2.integrable_inner (𝕜:=ℂ) _ _).congr (weak_ae f hf hC x y)

theorem operator_inner (x y : Fock ι) :
    ⟪x,operator f hf hC y⟫_ℂ =
      ∫ z, conj (analyze ι x z) * (f z : ℂ) * analyze ι y z ∂law ι := by
  rw [operator,ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right,L2.inner_def]
  exact integral_congr_ae (weak_ae f hf hC x y)

theorem operator_matrix (μ ν : Multiset ι) :
    ⟪basis ι μ,operator f hf hC (basis ι ν)⟫_ℂ = matrix f μ ν := by
  rw [operator_inner,analyze_basis,analyze_basis,matrix]
  apply integral_congr_ae
  filter_upwards [mode_ae μ,mode_ae ν] with z hm hn
  rw [hm,hn,starRingEnd_self_apply]

theorem operator_selfAdjoint : IsSelfAdjoint (operator f hf hC) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  change ⟪operator f hf hC x,y⟫_ℂ = ⟪x,operator f hf hC y⟫_ℂ
  rw [← inner_conj_symm,operator_inner,operator_inner,← integral_conj]
  apply integral_congr_ae
  filter_upwards with z
  rw [map_mul,map_mul,Complex.conj_ofReal,starRingEnd_self_apply]
  ring

theorem matrix_symmetric (μ ν : Multiset ι) :
    matrix f μ ν = conj (matrix f ν μ) := by
  rw [← operator_matrix f hf hC,← operator_matrix f hf hC,inner_conj_symm,
    ← ContinuousLinearMap.adjoint_inner_left,(operator_selfAdjoint f hf hC).adjoint_eq]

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


#print axioms operator_matrix
#print axioms operator_selfAdjoint
#print axioms operator_norm
#print axioms operator_distance

end ADM.Quantum.AntiWick.Infinite
