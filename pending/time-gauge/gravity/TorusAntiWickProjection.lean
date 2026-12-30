import TorusAntiWickSupport
import TorusAntiWickOverlap
import BargmannCutoff

/-! # Occupation projections and convergence on the full Fock space -/
noncomputable section
namespace ADM.Quantum.AntiWick
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open Bargmann (coherentCoeff mono weight weight_pos)
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 900000

open Bargmann (cutoff)

variable {ι : Type}

def rank (x : Fock ι) : Fock ι →L[ℂ] Fock ι := (innerSL ℂ x).smulRight x

@[simp] theorem rank_apply (x y : Fock ι) : rank x y = ⟪x,y⟫_ℂ • x := rfl

theorem rank_norm (x : Fock ι) : ‖rank x‖ = ‖x‖ * ‖x‖ := by
  rw [rank,ContinuousLinearMap.norm_smulRight_apply,innerSL_apply_norm]

theorem rank_continuous : Continuous (rank (ι:=ι)) :=
  ((ContinuousLinearMap.smulRightL ℂ (Fock ι) (Fock ι)).continuous.comp
    (innerSL ℂ).continuous).clm_apply continuous_id

def project (E : Finset (Multiset ι)) : Fock ι →L[ℂ] Fock ι :=
  ∑ μ ∈ E, rank (basis ι μ)

theorem project_apply (E : Finset (Multiset ι)) (x : Fock ι) :
    project E x = ∑ μ ∈ E, x μ • basis ι μ := by
  simp [project,ContinuousLinearMap.sum_apply]

theorem project_inner (E : Finset (Multiset ι)) (x y : Fock ι) :
    ⟪x,project E y⟫_ℂ = ⟪project E x,y⟫_ℂ := by
  simp only [project_apply,inner_sum,sum_inner,inner_smul_right,inner_smul_left,
    basis_left,basis_right,mul_comm]

variable [DecidableEq ι]

theorem project_basis (E : Finset (Multiset ι)) (μ : Multiset ι) :
    project E (basis ι μ) = if μ ∈ E then basis ι μ else 0 := by
  simp only [project,ContinuousLinearMap.sum_apply,rank_apply,
    orthonormal_iff_ite.mp (basis ι).orthonormal,ite_smul,one_smul,zero_smul,
    Finset.sum_ite_eq']

theorem project_coeff (E : Finset (Multiset ι)) (x : Fock ι) (μ : Multiset ι) :
    project E x μ = if μ ∈ E then x μ else 0 := by
  rw [← basis_left,project_inner,project_basis]
  split <;> simp

theorem project_twice (E : Finset (Multiset ι)) (x : Fock ι) :
    project E (project E x) = project E x := by
  apply lp.ext
  funext μ
  by_cases h : μ ∈ E <;> simp [project_coeff,h]

theorem project_contract (E : Finset (Multiset ι)) (x : Fock ι) :
    ‖project E x‖ ≤ ‖x‖ := by
  by_cases h : project E x = 0
  · rw [h,norm_zero]; exact norm_nonneg _
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr h)
  have e := norm_inner_le_norm (𝕜:=ℂ) x (project E x)
  rw [← project_twice E x,project_inner,project_twice] at e
  simpa [inner_self_eq_norm_sq_to_K,norm_pow,pow_two] using e

variable [Fintype ι]

theorem cutoff_cofinal : Tendsto (cutoff ι) atTop atTop := by
  refine tendsto_atTop.mpr fun E => ?_
  filter_upwards [eventually_ge_atTop (E.sup Multiset.card)] with n hn
  intro μ hm
  exact (Bargmann.mem_cutoff μ n).mpr ((Finset.le_sup (f:=Multiset.card) hm).trans hn)

theorem project_limit (x : Fock ι) :
    Tendsto (fun n => project (cutoff ι n) x) atTop (𝓝 x) := by
  simp only [project_apply]
  exact ((basis ι).hasSum_repr x).comp cutoff_cofinal

#print axioms rank_continuous
#print axioms project_contract
#print axioms project_limit

end ADM.Quantum.AntiWick
