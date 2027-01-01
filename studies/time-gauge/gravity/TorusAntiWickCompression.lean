import TorusAntiWickProjection

/-! # Finite particle compression, strong convergence and coherent observations -/
noncomputable section
namespace ADM.Quantum.AntiWick
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open Bargmann (coherentCoeff mono weight weight_pos)
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 900000

open Bargmann (cutoff coherentForm)
variable {ι : Type}

def compress (E : Finset (Multiset ι)) (A : Fock ι →L[ℂ] Fock ι) : Fock ι →L[ℂ] Fock ι :=
  (project E).comp (A.comp (project E))

theorem compress_inner (E : Finset (Multiset ι)) (A : Fock ι →L[ℂ] Fock ι) (x y : Fock ι) :
    ⟪x,compress E A y⟫_ℂ = ⟪project E x,A (project E y)⟫_ℂ :=
  project_inner E x _

variable [DecidableEq ι]

theorem compress_norm_le (E : Finset (Multiset ι)) (A : Fock ι →L[ℂ] Fock ι) :
    ‖compress E A‖ ≤ ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  exact (project_contract E (A (project E x))).trans ((A.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (project_contract E x) (norm_nonneg _)))

variable [Fintype ι]

theorem project_moving {x : ℕ → Fock ι} {y : Fock ι} (h : Tendsto x atTop (𝓝 y)) :
    Tendsto (fun n => project (cutoff ι n) (x n)) atTop (𝓝 y) := by
  have hz : Tendsto (fun n => project (cutoff ι n) (x n - y)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun _ => project_contract _ _)
      (tendsto_iff_norm_sub_tendsto_zero.mp h)
  simpa only [map_sub,sub_add_cancel,zero_add] using hz.add (project_limit y)

theorem compress_strong (A : Fock ι →L[ℂ] Fock ι) (x : Fock ι) :
    Tendsto (fun n => compress (cutoff ι n) A x) atTop (𝓝 (A x)) :=
  project_moving ((A.continuous.tendsto _).comp (project_limit x))

variable (f : (ι → ℂ) → ℝ) (hf : Measurable f) {C : ℝ} (hC : ∀ z, |f z| ≤ C)
include hf hC

theorem coherent_diagonal (w : ι → ℂ) :
    ⟪coherent w,operator f hf hC (coherent w)⟫_ℂ =
      ((∫ z, f z * Real.exp (-(∑ i, ‖w i-z i‖^2)) ∂area ι : ℝ) : ℂ) := by
  simp only [diagonal,kernel_sq]

theorem compressed_coherent (E : Finset (Multiset ι)) (w : ι → ℂ) (r : ℝ) :
    ⟪coherent w,compress E (operator f hf hC) (coherent w)⟫_ℂ =
      (envelope w : ℂ)^2 * coherentForm E (matrix f) (r,w) := by
  simp only [compress_inner,project_apply,coherent_apply,sum_inner,map_sum,map_smul,
    inner_sum,inner_smul_left,inner_smul_right,operator_matrix,coherentForm,Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro μ _
  apply Finset.sum_congr rfl
  intro ν _
  simp only [phi,envelope,map_mul,Complex.conj_ofReal]
  ring

theorem coherent_limit (w : ι → ℂ) (r : ℝ) :
    Tendsto (fun n => (envelope w : ℂ)^2 *
      coherentForm (cutoff ι n) (matrix f) (r,w)) atTop
      (𝓝 ((∫ z, f z * Real.exp (-(∑ i, ‖w i-z i‖^2)) ∂area ι : ℝ) : ℂ)) := by
  simp only [← compressed_coherent f hf hC,← coherent_diagonal f hf hC]
  exact tendsto_const_nhds.inner (compress_strong _ _)

#print axioms compress_norm_le
#print axioms compress_strong
#print axioms coherent_limit

end ADM.Quantum.AntiWick
