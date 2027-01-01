import JetStatesModel
import HalfMomentsRepresentation

/-! # Necessity of a Gaussian variance mixture on the full cyclic Gram matrix -/
noncomputable section
namespace ADM.Quantum.JetStates
open TorusSpace hiding field
open JetWard HalfFock HalfFock.Moments MeasureTheory
open scoped InnerProductSpace NNReal ComplexConjugate
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1230000

def mon : List R → P
  | [] => 1
  | f::fs => field f * mon fs

variable {u : Interaction} {Λ : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {J : Cyclic u Λ →ₗ[ℂ] E}

namespace Kinematic
variable (h : Kinematic J)

theorem model_word (xs : List R) : h.model.apply (mon xs) = J (cyclicWord u Λ xs) := by
  induction xs with
  | nil => exact h.model.apply_one
  | cons f fs ih => rw [mon,Model.apply_field,ih,h.action_normal,cyclicWord_cons]

def moments : P →ₗ[ℂ] ℂ := (innerSL ℂ (J (cyclicUnit u Λ))).toLinearMap.comp h.model.apply

theorem moments_apply (p : P) : h.moments p = ⟪J (cyclicUnit u Λ),h.model.apply p⟫_ℂ := rfl

theorem normalized : h.moments 1 = 1 := by
  rw [moments_apply,h.model.apply_one]
  exact h.unit

theorem invariant : Invariant h.moments := by
  intro X p
  obtain ⟨q,_,eq⟩ := h.preimage X p
  have e : Dcyc u Λ X (cyclicUnit u Λ) = 0 := Subtype.ext (HJ.D_seed X)
  rw [moments_apply,← eq,← h.spatial,e,map_zero,inner_zero_left]

theorem symmetry (f : R) (p q : P) :
    ⟪h.model.apply (field f*p),h.model.apply q⟫_ℂ =
      ⟪h.model.apply p,h.model.apply (field f*q)⟫_ℂ := by
  obtain ⟨a,ha,_⟩ := h.preimage 0 p
  obtain ⟨b,hb,_⟩ := h.preimage 0 q
  rw [Model.apply_field,Model.apply_field,← ha,← hb,h.action_normal,h.action_normal,h.normal]

theorem pairing (p q : P) :
    ⟪h.model.apply p,h.model.apply q⟫_ℂ = h.moments (adj p*q) := by
  induction p using polys_induction generalizing q with
  | constant z =>
    rw [Model.apply_lit,inner_smul_left,adj_lit,lit_mul,map_smul,smul_eq_mul]
    rfl
  | add p r ih ik =>
    rw [map_add,inner_add_left,ih,ik,map_add,add_mul,map_add]
  | step f p ih =>
    rw [h.symmetry,ih,adj_mul,adj_field,mul_comm (field f) (adj p),mul_assoc]

theorem positive : Positive h.moments := by
  intro p
  rw [← h.pairing,inner_self_eq_norm_sq_to_K]
  change Nonnegative ((‖h.model.apply p‖:ℂ)^2)
  rw [← Complex.ofReal_pow]
  exact ⟨Complex.ofReal_im _,by rw [Complex.ofReal_re]; positivity⟩

theorem represent : ∃ (μ : Measure ℝ≥0) (hm : HasMoments μ), IsProbabilityMeasure μ ∧
    ∀ p q : P, ⟪h.model.apply p,h.model.apply q⟫_ℂ = mixture hm (adj p*q) := by
  obtain ⟨μ,hm,hp,he⟩ := (states _).mp ⟨h.invariant,h.positive,h.normalized⟩
  exact ⟨μ,hm,hp,fun p q => by rw [h.pairing,he]⟩

include h in
theorem gram : ∃ (μ : Measure ℝ≥0) (hm : HasMoments μ), IsProbabilityMeasure μ ∧
    ∀ xs ys, ⟪J (cyclicWord u Λ xs),J (cyclicWord u Λ ys)⟫_ℂ =
      mixture hm (adj (mon xs) * mon ys) := by
  obtain ⟨μ,hm,hp,he⟩ := h.represent
  exact ⟨μ,hm,hp,fun xs ys => by rw [← h.model_word,← h.model_word,he]⟩

include h in
theorem integral_gram : ∃ μ : Measure ℝ≥0, HasMoments μ ∧ IsProbabilityMeasure μ ∧
    ∀ xs ys, ⟪J (cyclicWord u Λ xs),J (cyclicWord u Λ ys)⟫_ℂ =
      ∫ t, Variance.moment (Real.sqrt (t:ℝ)) (adj (mon xs) * mon ys) ∂μ := by
  obtain ⟨μ,hm,hp,he⟩ := h.gram
  exact ⟨μ,hm,hp,fun xs ys => (he xs ys).trans (mixture_apply hm _)⟩

#print axioms model_word
#print axioms invariant
#print axioms pairing
#print axioms positive
#print axioms represent
#print axioms gram
#print axioms integral_gram
end Kinematic
end ADM.Quantum.JetStates
