import TorusAntiWickOperator

/-! # Positivity, order bounds and unit normalization -/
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

include hf hC

theorem operator_selfAdjoint : IsSelfAdjoint (operator f hf hC) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  change ⟪operator f hf hC x,y⟫_ℂ = ⟪x,operator f hf hC y⟫_ℂ
  rw [← inner_conj_symm,operator_inner,operator_inner,← integral_conj]
  apply integral_congr_ae
  filter_upwards with z
  rw [map_mul,map_mul,Complex.conj_ofReal,inner_conj_symm,inner_conj_symm]
  ring

theorem matrix_symmetric (μ ν : Multiset ι) :
    matrix f μ ν = conj (matrix f ν μ) := by
  rw [← operator_matrix f hf hC,← operator_matrix f hf hC,inner_conj_symm,
    ← ContinuousLinearMap.adjoint_inner_left,(operator_selfAdjoint f hf hC).adjoint_eq]

theorem diagonal (x : Fock ι) : ⟪x,operator f hf hC x⟫_ℂ =
    ((∫ z, f z * ‖⟪coherent z,x⟫_ℂ‖^2 ∂area ι : ℝ) : ℂ) := by
  rw [operator_inner,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with z
  rw [Complex.ofReal_mul,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,
    ← inner_conj_symm x (coherent z)]
  ring

theorem diagonal_integrable (x : Fock ι) :
    Integrable (fun z => f z * ‖⟪coherent z,x⟫_ℂ‖^2) (area ι) := by
  refine (weak_integrable f hf hC x x).re.congr ?_
  filter_upwards with z
  have e : ⟪x,coherent z⟫_ℂ * (f z : ℂ) * ⟪coherent z,x⟫_ℂ =
      ((f z * ‖⟪coherent z,x⟫_ℂ‖^2:ℝ):ℂ) := by
    rw [Complex.ofReal_mul,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,
      ← inner_conj_symm x (coherent z)]
    ring
  exact congrArg Complex.re e

theorem operator_mono {g : (ι → ℂ) → ℝ} {D : ℝ} (hg : Measurable g)
    (hD : ∀ z, |g z| ≤ D) (h : ∀ z, f z ≤ g z) (x : Fock ι) :
    (⟪x,operator f hf hC x⟫_ℂ).re ≤ (⟪x,operator g hg hD x⟫_ℂ).re := by
  rw [diagonal,diagonal,Complex.ofReal_re,Complex.ofReal_re]
  exact integral_mono (diagonal_integrable f hf hC x) (diagonal_integrable g hg hD x)
    fun z => mul_le_mul_of_nonneg_right (h z) (sq_nonneg _)

theorem operator_positive (hp : ∀ z, 0 ≤ f z) (x : Fock ι) :
    0 ≤ (⟪x,operator f hf hC x⟫_ℂ).re := by
  rw [diagonal,Complex.ofReal_re]
  exact integral_nonneg fun z => mul_nonneg (hp z) (sq_nonneg _)

omit hf hC in
theorem operator_const (a : ℝ) (x : Fock ι) :
    operator (fun _ => a) measurable_const (C:=|a|) (fun _ => le_rfl) x = (a:ℂ) • x := by
  apply ext_inner_left ℂ
  intro y
  rw [operator_inner,inner_smul_right,← resolution y x,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  ring

omit hf hC in
theorem operator_one (ι : Type) [Fintype ι] [DecidableEq ι] :
    operator (ι:=ι) (fun _ => 1) measurable_const (C:=1) (fun _ => by simp) = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  rw [operator_inner]
  simp only [Complex.ofReal_one,mul_one,resolution,ContinuousLinearMap.one_apply]

theorem order_bounds {a b : ℝ} (ha : ∀ z, a ≤ f z) (hb : ∀ z, f z ≤ b) (x : Fock ι) :
    a * ‖x‖^2 ≤ (⟪x,operator f hf hC x⟫_ℂ).re ∧ (⟪x,operator f hf hC x⟫_ℂ).re ≤ b * ‖x‖^2 := by
  have e (d : ℝ) :
      (⟪x,operator (fun _ => d) measurable_const (C:=|d|) (fun _ => le_rfl) x⟫_ℂ).re =
      d * ‖x‖^2 := by
    rw [diagonal,Complex.ofReal_re,integral_const_mul,resolution_sq]
  rw [← e a,← e b]
  exact ⟨operator_mono _ _ _ hf hC ha x,operator_mono f hf hC _ _ hb x⟩

#print axioms operator_selfAdjoint
#print axioms operator_one
#print axioms order_bounds
#print axioms operator_positive

end ADM.Quantum.AntiWick
