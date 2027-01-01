import ConeHilbertDense
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Operator.Completeness

/-! # Explicit unitary identification of the abstract completion with L² -/
noncomputable section
namespace ADM.Cone.KG.Observe
open MeasureTheory Set Filter
open scoped Topology ContDiff InnerProductSpace
set_option maxHeartbeats 850000
variable {κ v : ℝ} {U : ℝ × ℝ → ℝ}

open UniformSpace

private theorem completeIsometry {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (a : E →ₗᵢ[ℂ] H) (hd : DenseRange a) :
    ∃ A : Completion E ≃ₗᵢ[ℂ] H, ∀ x : E, A (x : Completion E) = a x := by
  let e : E →ₗᵢ[ℂ] Completion E := Completion.toComplₗᵢ
  have he : DenseRange e.toContinuousLinearMap := Completion.denseRange_coe
  let A := a.toContinuousLinearMap.extend e.toContinuousLinearMap he
    e.isometry.isUniformInducing
  have ha (x : E) : A (x : Completion E) = a x :=
    ContinuousLinearMap.extend_eq _ _ _ _ x
  have hn (x : Completion E) : ‖A x‖ = ‖x‖ := by
    refine he.induction_on x (isClosed_eq A.continuous.norm continuous_norm) ?_
    intro y
    change ‖A (y : Completion E)‖ = ‖(y : Completion E)‖
    rw [ha, a.norm_map, Completion.norm_coe]
  let W : Completion E →ₗᵢ[ℂ] H := ⟨A.toLinearMap,hn⟩
  have hw : Function.Surjective W := by
    intro y
    refine hd.induction_on (p := fun z => z ∈ Set.range W) y
      W.isometry.isClosedEmbedding.isClosed_range ?_
    exact fun x => ⟨(x : Completion E),ha x⟩
  exact ⟨LinearIsometryEquiv.ofSurjective W hw,ha⟩

/-- Canonical completion in the conserved charge norm, with its action
on the dense set of embedded solutions recorded explicitly. -/
theorem completion_equiv (hv : v ≠ 0) (hu : ContDiff ℝ 1 U) (hk : κ ≠ 0) :
    letI := normed hk (trace_injective hv hu κ)
    letI := preHilbert hk (trace_injective hv hu κ)
    letI := (normed hk (trace_injective hv hu κ)).toUniformSpace
    ∃ A : Completion (State v U κ) ≃ₗᵢ[ℂ] H,
      ∀ f : State v U κ, A (f : Completion (State v U κ)) = position 0 f := by
  letI := normed hk (trace_injective hv hu κ)
  letI := preHilbert hk (trace_injective hv hu κ)
  letI := (normed hk (trace_injective hv hu κ)).toUniformSpace
  exact completeIsometry (initialIsometry hv hu hk) (position_dense hv hu κ)

#print axioms completion_equiv
end ADM.Cone.KG.Observe
