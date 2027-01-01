import JetStatesRadical
import HalfClassificationKernel

/-! # Exactly two kernels on the cyclic seed domain -/
noncomputable section
namespace ADM.Quantum.JetStates
open TorusSpace hiding field
open JetWard HalfFock HalfFock.Moments HalfFock.Variance MeasureTheory
open Half.Classification (fibre fibre_faithful norm_integrable)
open scoped InnerProductSpace NNReal
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1230000

variable {u : Interaction} {Λ : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {J : Cyclic u Λ →ₗ[ℂ] E} {μ : Measure ℝ≥0}

/-- Squared norm of the transition at unit smearing. -/
def response (J : Cyclic u Λ →ₗ[ℂ] E) := ‖J (cyclicWord u Λ [1])‖^2

theorem Represents.transition (h : Represents J μ) (hm : HasMoments μ) (N M : R) :
    ⟪J (cyclicWord u Λ [N]),J (cyclicWord u Λ [M])⟫_ℂ =
      (↑(∫ t : ℝ≥0, (t:ℝ) ∂μ):ℂ) * B N M := by
  rw [(represents_iff hm).mp h,symbol_word,symbol_word,mixture_apply]
  simp only [mon,mul_one,adj_field]
  have hc (t : ℝ≥0) : moment (Real.sqrt (t:ℝ)) (field N*field M) =
      ((t:ℝ) : ℂ) * B N M := by
    rw [moment_pair,← Complex.ofReal_pow,Real.sq_sqrt (NNReal.coe_nonneg _)]
  simp only [hc,integral_mul_const,integral_complex_ofReal]

theorem Represents.mean (h : Represents J μ) (hm : HasMoments μ) :
    response J = ∫ t : ℝ≥0, (t:ℝ) ∂μ := by
  have e := h.transition hm 1 1
  rw [unit_B,mul_one,inner_self_eq_norm_sq_to_K] at e
  apply Complex.ofReal_injective
  rw [response,Complex.ofReal_pow]
  exact e

namespace Kinematic
variable (h : Kinematic J)
include h

theorem transition (N M : R) :
    ⟪J (cyclicWord u Λ [N]),J (cyclicWord u Λ [M])⟫_ℂ =
      (response J:ℂ) * B N M := by
  obtain ⟨μ,hm,_,hr⟩ := h.classify
  rw [hr.transition hm,hr.mean hm]

theorem minimal_kernel (hv : response J ≠ 0) : LinearMap.ker J = defects u Λ := by
  rw [defects_eq]
  refine le_antisymm ?_ (drops _ _ h.core)
  intro p hp
  change J p = 0 at hp
  change symbol u Λ p = 0
  obtain ⟨μ,hm,_,hr⟩ := h.classify
  have hi := (represents_iff hm).mp hr p p
  rw [hp,inner_zero_left,mixture_apply] at hi
  simp only [moment_sq,integral_complex_ofReal] at hi
  have hz : (∫ t : ℝ≥0, ‖fibre (symbol u Λ p) t‖^2 ∂μ) = 0 :=
    Complex.ofReal_eq_zero.mp hi.symm
  have hae := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
    (norm_integrable hm (symbol u Λ p))).mp hz
  by_contra hne
  apply hv
  rw [hr.mean hm]
  apply integral_eq_zero_of_ae
  filter_upwards [hae] with t ht
  have he : t = 0 := by
    by_contra hnt
    exact hne (fibre_faithful _ hnt (norm_eq_zero.mp (sq_eq_zero_iff.mp ht)))
  rw [he]
  rfl

theorem single_zero (hv : response J = 0) (N : R) : J (cyclicWord u Λ [N]) = 0 := by
  apply (inner_self_eq_zero (𝕜:=ℂ)).mp
  rw [h.transition,hv,Complex.ofReal_zero,zero_mul]

theorem normal_zero (hv : response J = 0) (f : R) (p : Cyclic u Λ) :
    J (Hcyc u Λ f p) = 0 := by
  induction p using cyclic_induction u Λ with
  | h0 => rw [map_zero,map_zero]
  | hadd p q ih ik => rw [map_add,map_add,ih,ik,zero_add]
  | hsmul c p ih => rw [map_smul,map_smul,ih,smul_zero]
  | hword xs =>
    induction xs with
    | nil => exact h.single_zero hv f
    | cons g gs ih =>
      rw [cyclicWord_cons,h.core.commute]
      exact h.core.normal _ _ ih

theorem rank_one (hv : response J = 0) (p : Cyclic u Λ) :
    J p = amplitude u Λ p • J (cyclicUnit u Λ) :=
  factor_amplitude _ _ J (h.normal_zero hv) p

theorem zero_kernel (hv : response J = 0) : LinearMap.ker J = normalSpan u Λ := by
  have hu : J (cyclicUnit u Λ) ≠ 0 := by
    intro he
    have eq := h.unit
    rw [he,inner_zero_left] at eq
    exact zero_ne_one eq
  rw [JetWard.normalSpan_eq]
  ext p
  change J p = 0 ↔ amplitude u Λ p = 0
  rw [h.rank_one hv,smul_eq_zero,or_iff_left hu]

theorem dichotomy :
    (response J = 0 ∧ LinearMap.ker J = normalSpan u Λ) ∨
    (0 < response J ∧ LinearMap.ker J = defects u Λ) := by
  rcases (sq_nonneg ‖J (cyclicWord u Λ [1])‖).eq_or_lt with e|e
  · exact Or.inl ⟨e.symm,h.zero_kernel e.symm⟩
  · exact Or.inr ⟨e,h.minimal_kernel e.ne'⟩
end Kinematic

variable (u Λ)

def standard : Cyclic u Λ →ₗ[ℂ] HalfFock.Space := embed.comp (symbol u Λ)

theorem standard_kinematic : Kinematic (standard u Λ) where
  unit := by simp only [standard,LinearMap.comp_apply,symbol_unit,embed_inner,form_one]
  normal f p q := by
    simp only [standard,LinearMap.comp_apply,symbol_normal,symmetric_field]
  spatial X p q := by
    simp only [standard,LinearMap.comp_apply,symbol_spatial,symmetric_D]

theorem standard_response : response (standard u Λ) = 1 := by
  have h := (standard_kinematic u Λ).transition 1 1
  rw [unit_B,mul_one] at h
  apply Complex.ofReal_injective
  rw [← h,standard,LinearMap.comp_apply,symbol_word,mon,mon,mul_one,embed_field,
    one_mul,avg_one]

theorem standard_kernel : LinearMap.ker (standard u Λ) = defects u Λ :=
  (standard_kinematic u Λ).minimal_kernel (by rw [standard_response]; exact one_ne_zero)

theorem trivial_kinematic : Kinematic (amplitude u Λ) where
  unit := by rw [amplitude_unit,inner_self_eq_norm_sq_to_K]; simp
  normal f p q := by rw [amplitude_normal,amplitude_normal,inner_zero_left,inner_zero_right]
  spatial X p q := by rw [amplitude_spatial,amplitude_spatial,inner_zero_left,inner_zero_right]

#print axioms Represents.mean
#print axioms Kinematic.transition
#print axioms Kinematic.dichotomy
#print axioms Kinematic.rank_one
#print axioms standard_kinematic
#print axioms standard_response
#print axioms standard_kernel
#print axioms trivial_kinematic
end ADM.Quantum.JetStates
