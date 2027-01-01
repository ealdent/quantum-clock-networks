import TorusCanonicalConventionField

/-! # Bounded operators in the traveling convention -/

noncomputable section
namespace ADM.Slice.Tidal.Fock.Convention
open scoped Real Topology ComplexConjugate InnerProductSpace Classical
open ADM.Quantum.TensorForm (Forward forward_iff forward_ne)
open ADM.Quantum.AntiWick (basis)
open ADM.Slice.WaveSharp (Momentum phase phase_add phase_norm phase_neg)
open ADM.Slice.WaveSharp.Particles (rot rot_apply rot_add rot_zero turn)
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1000000

variable (B G : Space →L[ℂ] Space)

/-- Apply the same change of convention to both ends of the operation. -/
def convert : Space →L[ℂ] Space :=
  V.toContinuousLinearEquiv.toContinuousLinearMap * B *
    V.symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem convert_eq (x : Space) : convert B x = V (B (V.symm x)) := rfl

theorem convert_apply (x : Space) : convert B (V x) = V (B x) := by
  rw [convert_eq,LinearIsometryEquiv.symm_apply_apply]

theorem convert_norm : ‖convert B‖ = ‖B‖ := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun x => ?_)
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (convert B)) fun x => ?_)
  · rw [convert_eq,LinearIsometryEquiv.norm_map]
    exact (B.le_opNorm _).trans_eq (by rw [LinearIsometryEquiv.norm_map])
  have h := (convert B).le_opNorm (V x)
  rwa [convert_apply,LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map] at h

theorem convert_mul : convert (B * G) = convert B * convert G := by
  refine ContinuousLinearMap.ext fun x => ?_
  obtain ⟨y,rfl⟩ := V.surjective x
  rw [ContinuousLinearMap.mul_apply,convert_apply,convert_apply,convert_apply,
    ContinuousLinearMap.mul_apply]

theorem convert_star : convert (star B) = star (convert B) := by
  refine ContinuousLinearMap.ext fun x => ext_inner_left ℂ fun y => ?_
  obtain ⟨v,rfl⟩ := V.surjective x
  obtain ⟨w,rfl⟩ := V.surjective y
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right,convert_apply,convert_apply,
    V.inner_map_map,V.inner_map_map,ContinuousLinearMap.adjoint_inner_right]

theorem convert_self (hB : IsSelfAdjoint B) : IsSelfAdjoint (convert B) := by
  rw [isSelfAdjoint_iff,← convert_star,show star B = B from hB]

theorem convert_continuous {T : Type*} [TopologicalSpace T]
    {B : T → Space →L[ℂ] Space} (hc : ∀ x, Continuous (fun i => B i x)) (x : Space) :
    Continuous (fun i => convert (B i) x) :=
  V.continuous.comp (hc (V.symm x))

theorem convert_inner (x y : Space) : ⟪V x,convert B (V y)⟫_ℂ = ⟪x,B y⟫_ℂ := by
  rw [convert_apply,V.inner_map_map]

#print axioms convert_norm
#print axioms convert_star
#print axioms convert_mul
#print axioms convert_continuous

end ADM.Slice.Tidal.Fock.Convention
