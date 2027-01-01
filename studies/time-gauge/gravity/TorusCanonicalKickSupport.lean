import TorusCanonicalKickBase

/-! # Exponentials preserve active slots exactly, before the nonlinear evolution -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open AntiWick.Infinite (neutral End)
open ADM.Slice (X kick kick_norm kick_unitary kick_intertwine)
open ADM.Slice.Tidal
open Smear (Profile)
open Fock.Bounded (meter_sa meter_uniform meterBound)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1400000

namespace Kick
variable {E G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

theorem through (A : E →L[ℂ] E) (B : G →L[ℂ] G) (J : E →L[ℂ] G)
    (he : ∀ x, J (A x) = B (J x)) (l : ℝ) (x : E) :
    J (kick l A x) = kick l B (J x) := by
  let c := Complex.I * (l:ℂ)
  have hp (n : ℕ) : J (((c • A) ^ n) x) = ((c • B) ^ n) (J x) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ' (c • A),pow_succ' (c • B),ContinuousLinearMap.mul_apply,
        ContinuousLinearMap.mul_apply,ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.smul_apply,map_smul,he,ih]
  rw [kick,kick,NormedSpace.exp_eq_exp ℝ ℂ,NormedSpace.exp_eq_exp ℝ ℂ]
  have hA := (ContinuousLinearMap.apply ℂ E x).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂:=ℂ) (c • A))
  have hB := (ContinuousLinearMap.apply ℂ G (J x)).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂:=ℂ) (c • B))
  refine (J.hasSum hA).unique (hB.congr_fun fun n => ?_)
  simp only [ContinuousLinearMap.apply_apply,map_smul,hp]

open LatticeCharge (Site)
open AntiWick.Infinite (Space)

theorem supported {A : Finset Site} {P : End} (h : Supported A P) (l : ℝ) :
    Supported A (kick l P) := by
  obtain ⟨F,hF,hc⟩ := h
  refine ⟨kick l F,through P F neutral.subtypeL hF l,fun i hi n m => ?_⟩
  exact (kick_intertwine l (hc i hi n m).symm.eq).symm

theorem supported_star {A : Finset Site} {P : End} (h : Supported A P)
    (hp : IsSelfAdjoint P) (l : ℝ) :
    Supported A (star (kick l P)) := by
  have he := left_inv_eq_right_inv (unitary.mem_iff.mp (kick_unitary l hp)).1
    (ADM.Slice.GroupLaw.pulse_kick hp l).right
  rw [he]
  exact supported h (-l)

theorem observe_kick (W : Physical) (P : End) (l : ℝ) :
    observe W (kick l P) = kick l (observe W P) := by
  have he (x : ↥neutral) : W.symm (P x) = observe W P (W.symm x) := by
    rw [observe_apply,LinearIsometryEquiv.apply_symm_apply]
  refine ContinuousLinearMap.ext fun x => ?_
  rw [observe_apply,show W.symm (kick l P (W x)) = _ from
    through P (observe W P) W.symm.toContinuousLinearEquiv.toContinuousLinearMap he l (W x)]
  change kick l (observe W P) (W.symm (W x)) = _
  rw [LinearIsometryEquiv.symm_apply_apply]

#print axioms through
#print axioms supported
#print axioms supported_star
#print axioms observe_kick
end Kick

end ADM.Quantum.Osgood.Quadratic.Canonical
