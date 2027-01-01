import JetStatesAtom
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! # Sharp zero-variance mass via projection onto the weak normal solutions -/
noncomputable section
namespace ADM.Quantum.JetStates
open TorusSpace hiding field
open JetWard HalfFock.Moments MeasureTheory
open scoped InnerProductSpace NNReal
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1240000

variable {u : Interaction} {Λ : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (J : Cyclic u Λ →ₗ[ℂ] E)

/-- Orthogonal complement of the normal-constraint images in the realization. -/
def solutions : Submodule ℂ E := ((JetWard.normalSpan u Λ).map J)ᗮ

theorem mem_solutions_iff (v : E) :
    v ∈ solutions J ↔ ∀ N p, ⟪v,J (Hcyc u Λ N p)⟫_ℂ = 0 := by
  rw [solutions,Submodule.mem_orthogonal']
  constructor
  · intro h N p
    exact h _ ⟨_,Submodule.subset_span ⟨N,p,rfl⟩,rfl⟩
  · intro h w hw
    obtain ⟨p,hp,rfl⟩ := hw
    rw [JetWard.normalSpan_eq] at hp
    have e := factor_amplitude u Λ ((innerSL ℂ v).toLinearMap.comp J) h p
    rw [LinearMap.mem_ker.mp hp,zero_smul] at e
    exact e

theorem solution_apply {v : E} (hv : v ∈ solutions J) (p : Cyclic u Λ) :
    ⟪v,J p⟫_ℂ = amplitude u Λ p * ⟪v,J (cyclicUnit u Λ)⟫_ℂ :=
  factor_amplitude u Λ ((innerSL ℂ v).toLinearMap.comp J)
    ((mem_solutions_iff J v).mp hv) p

theorem solution_joint {v : E} (hv : v ∈ solutions J) :
    (∀ X p, ⟪v,J (Dcyc u Λ X p)⟫_ℂ = 0) ∧
    (∀ N M p, ⟪v,J (Scyc u Λ N M p)⟫_ℂ = 0) := by
  exact ⟨fun X p => by rw [solution_apply J hv,amplitude_spatial,zero_mul],
    fun N M p => by rw [solution_apply J hv,amplitude_structure,zero_mul]⟩

variable [CompleteSpace E]

instance : (solutions J).HasOrthogonalProjection := by
  unfold solutions
  infer_instance

/-- Projection of the cyclic vector, including the possibility of zero. -/
def physical : E := (solutions J).starProjection (J (cyclicUnit u Λ))

def weight : ℝ := ‖physical J‖^2

theorem physical_mem : physical J ∈ solutions J := Submodule.starProjection_apply_mem _ _

theorem projection (p : Cyclic u Λ) :
    (solutions J).starProjection (J p) = amplitude u Λ p • physical J := by
  apply factor_amplitude u Λ ((solutions J).starProjection.toLinearMap.comp J) _ p
  intro N q
  apply Submodule.starProjection_orthogonal_apply_eq_zero
  exact ⟨_,Submodule.subset_span ⟨N,q,rfl⟩,rfl⟩

theorem physical_pair (p : Cyclic u Λ) :
    ⟪physical J,J p⟫_ℂ = amplitude u Λ p * (weight J : ℂ) := by
  have h := Submodule.inner_right_of_mem_orthogonal (physical_mem J)
    ((solutions J).sub_starProjection_mem_orthogonal (J (cyclicUnit u Λ)))
  change ⟪physical J,J (cyclicUnit u Λ) - physical J⟫_ℂ = 0 at h
  rw [inner_sub_right,sub_eq_zero] at h
  rw [solution_apply J (physical_mem J),h,inner_self_eq_norm_sq_to_K,weight,Complex.ofReal_pow]
  rfl

theorem weight_dominates : Dominates J (weight J) := by
  intro p
  have h := (solutions J).norm_starProjection_apply_le (J p)
  rw [projection,norm_smul] at h
  rw [weight,mul_comm,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) h _

theorem weight_max {r : ℝ} (hr : Dominates J r) : r ≤ weight J := by
  let S := (JetWard.normalSpan u Λ).map J
  let e := J (cyclicUnit u Λ)
  have hcl : e - physical J ∈ closure (S : Set E) := by
    rw [← Submodule.topologicalClosure_coe,← S.orthogonal_orthogonal_eq_closure]
    exact (solutions J).sub_starProjection_mem_orthogonal e
  have hsub : (S : Set E) ⊆ {x : E | r ≤ ‖e-x‖^2} := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := hx
    rw [JetWard.normalSpan_eq] at hp
    have h := hr (cyclicUnit u Λ - p)
    erw [map_sub (amplitude u Λ) (cyclicUnit u Λ) p,amplitude_unit,
      LinearMap.mem_ker.mp hp,sub_zero,norm_one,one_pow,mul_one,
      map_sub J (cyclicUnit u Λ) p] at h
    exact h
  have hc : IsClosed {x : E | r ≤ ‖e-x‖^2} :=
    isClosed_le continuous_const ((continuous_const.sub continuous_id).norm.pow 2)
  have he : r ≤ ‖e-(e-physical J)‖^2 := closure_minimal hsub hc hcl
  rw [sub_sub_cancel] at he
  exact he

/-- In a cyclic completion the projected vector spans the entire solution space. -/
theorem solutions_eq (hd : DenseRange J) : solutions J = ℂ ∙ physical J := by
  refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).mpr (physical_mem J))
  intro v hv
  have hc : IsClosed (↑(ℂ ∙ physical J) : Set E) := Submodule.closed_of_finiteDimensional _
  have hp : (solutions J).starProjection v ∈ ℂ ∙ physical J := by
    refine hd.induction_on (p := fun x => (solutions J).starProjection x ∈ ℂ ∙ physical J) v
      (hc.preimage (solutions J).starProjection.continuous) ?_
    intro p
    rw [projection]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  rwa [(solutions J).starProjection_eq_self_iff.mpr hv] at hp

/-- The maximum is attained even when the variance moment problem is indeterminate. -/
theorem maximal_atom (h : Kinematic J) : IsGreatest
    {r : ℝ | ∃ μ : Measure ℝ≥0, HasMoments μ ∧ IsProbabilityMeasure μ ∧
      Represents J μ ∧ μ.real {0} = r} (weight J) := by
  have hupper {μ : Measure ℝ≥0} (hm : HasMoments μ) (he : Represents J μ) :
      μ.real {0} ≤ weight J := weight_max J (he.dominates hm)
  obtain ⟨μ,hm,hu,he,hl⟩ :=
    (h.dominates_iff (show 0 ≤ weight J from sq_nonneg _)).mp (weight_dominates J)
  refine ⟨⟨μ,hm,hu,he,(hupper hm he).antisymm hl⟩,?_⟩
  rintro _ ⟨ν,hn,_,hv,rfl⟩
  exact hupper hn hv

#print axioms mem_solutions_iff
#print axioms solution_joint
#print axioms physical_pair
#print axioms weight_dominates
#print axioms weight_max
#print axioms solutions_eq
#print axioms maximal_atom
end ADM.Quantum.JetStates
