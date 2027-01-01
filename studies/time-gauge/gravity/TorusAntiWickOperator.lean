import TorusAntiWickFrame
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Full Fock anti-Wick operator for bounded measurable real symbols -/
noncomputable section
namespace ADM.Quantum.AntiWick
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open Bargmann (coherentCoeff mono weight weight_pos)
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 900000

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable (f : (ι → ℂ) → ℝ) (hf : Measurable f) {C : ℝ} (hC : ∀ z, |f z| ≤ C)

omit [Fintype ι] [DecidableEq ι] in
theorem bound_nonneg (h : ∀ z, |f z| ≤ C) : 0 ≤ C :=
  (abs_nonneg _).trans (h 0)

omit [DecidableEq ι] in
include hf hC in
private theorem product_mem (v : Lp ℂ 2 (area ι)) :
    MemLp (fun z => (f z : ℂ) * v z) 2 (area ι) := by
  apply (Lp.memLp v).of_le_mul (c:=C)
    ((Complex.continuous_ofReal.measurable.comp hf).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable v))
  filter_upwards with z
  rw [Pi.mul_apply,Function.comp_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hC z) (norm_nonneg _)

private def productMap : Lp ℂ 2 (area ι) →ₗ[ℂ] Lp ℂ 2 (area ι) where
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
private theorem product_bound (v : Lp ℂ 2 (area ι)) :
    ‖productMap f hf hC v‖ ≤ C * ‖v‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [(product_mem f hf hC v).coeFn_toLp] with z e
  change ‖(product_mem f hf hC v).toLp _ z‖ ≤ _
  rw [e,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hC z) (norm_nonneg _)

private def productCLM : Lp ℂ 2 (area ι) →L[ℂ] Lp ℂ 2 (area ι) :=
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

private theorem product_ae (y : Fock ι) :
    ∀ᵐ z ∂area ι, productCLM f hf hC (analyze ι y) z = (f z : ℂ) * ⟪coherent z,y⟫_ℂ := by
  filter_upwards [(product_mem f hf hC (analyze ι y)).coeFn_toLp,analyze_ae y] with z he hy
  exact he.trans (congrArg ((f z : ℂ) * ·) hy)

private theorem weak_ae (x y : Fock ι) :
    ∀ᵐ z ∂area ι, ⟪analyze ι x z,productCLM f hf hC (analyze ι y) z⟫_ℂ =
      ⟪x,coherent z⟫_ℂ * (f z : ℂ) * ⟪coherent z,y⟫_ℂ := by
  filter_upwards [analyze_ae x,product_ae f hf hC y] with z hx hy
  rw [hx,hy,RCLike.inner_apply,inner_conj_symm]
  ring

theorem weak_integrable (x y : Fock ι) :
    Integrable (fun z => ⟪x,coherent z⟫_ℂ * (f z : ℂ) * ⟪coherent z,y⟫_ℂ) (area ι) :=
  (L2.integrable_inner (𝕜:=ℂ) _ _).congr (weak_ae f hf hC x y)

theorem operator_inner (x y : Fock ι) :
    ⟪x,operator f hf hC y⟫_ℂ =
      ∫ z, ⟪x,coherent z⟫_ℂ * (f z : ℂ) * ⟪coherent z,y⟫_ℂ ∂area ι := by
  rw [operator,ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right,L2.inner_def]
  exact integral_congr_ae (weak_ae f hf hC x y)

theorem operator_matrix (μ ν : Multiset ι) :
    ⟪basis ι μ,operator f hf hC (basis ι ν)⟫_ℂ = matrix f μ ν := by
  rw [operator_inner]
  simp only [basis_left,basis_right,coherent_apply,matrix]

#print axioms operator_norm
#print axioms operator_inner
#print axioms operator_matrix

end ADM.Quantum.AntiWick
