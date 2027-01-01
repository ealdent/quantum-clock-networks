import TorusCanonicalWitness
import SliceWeylPulse

/-! # Exact unitary perturbations across an isometric encoding -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open AntiWick.Infinite (neutral End)
open ADM.Slice (X kick kick_norm kick_unitary kick_intertwine)
open ADM.Slice.Tidal
open Smear (Profile)
open Fock.Bounded (meter meter_sa meter_uniform meterBound)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1400000

namespace Kick
open ADM.Slice.GroupLaw (phase_deriv kick_add kick_zero)
variable {E G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

theorem tangent (A : E →L[ℂ] E) (x : E) (r : ℝ) :
    HasDerivAt (fun s => kick s A x) (Complex.I • A (kick r A x)) r := by
  have hd := ((ContinuousLinearMap.apply ℂ E x).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
    r (phase_deriv A r)
  change HasDerivAt (fun s => kick s A x) (kick r A (Complex.I • A x)) r at hd
  rw [map_smul,← ContinuousLinearMap.mul_apply,
    ← kick_intertwine r (show A * A = A * A from rfl),ContinuousLinearMap.mul_apply] at hd
  exact hd

theorem transport_deriv (A : E →L[ℂ] E) (B : G →L[ℂ] G) (J : E →ₗᵢ[ℂ] G) (x : E) (r : ℝ) :
    HasDerivAt (fun s => kick (-s) B (J (kick s A x)))
      (Complex.I • kick (-r) B (J (A (kick r A x)) - B (J (kick r A x)))) r := by
  have hd : HasDerivAt (fun s => kick (-s) B) (-(kick (-r) B * (Complex.I • B))) r := by
    simpa only [Function.comp_def,neg_smul,one_smul] using
      (phase_deriv B (-r)).scomp (h:=fun s : ℝ => -s) r (hasDerivAt_id' r).fun_neg
  let L := ContinuousLinearMap.restrictScalarsL ℂ G G ℝ ℝ
  have hj := (J.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt r
    (tangent A x r)
  have h := (L.hasFDerivAt.comp_hasDerivAt r hd).clm_apply hj
  change HasDerivAt (fun s => kick (-s) B (J (kick s A x)))
    (-(kick (-r) B (Complex.I • B (J (kick r A x)))) +
     kick (-r) B (J (Complex.I • A (kick r A x)))) r at h
  rw [map_smul, map_smul J, map_smul, neg_add_eq_sub, ← smul_sub, ← map_sub] at h
  exact h

/-- An encoding error for the generators on the unperturbed orbit gives a linear
bound for the error of the exponentials. Only the output generator must be Hermitian. -/
theorem bound (A : E →L[ℂ] E) {B : G →L[ℂ] G} (hb : IsSelfAdjoint B)
    (J : E →ₗᵢ[ℂ] G) (x : E) {l C ε : ℝ} (hl : |l| ≤ C)
    (he : ∀ r : ℝ, |r| ≤ C → ‖B (J (kick r A x)) - J (A (kick r A x))‖ ≤ ε) :
    ‖kick l B (J x) - J (kick l A x)‖ ≤ ε * |l| := by
  let f (r : ℝ) := kick (-r) B (J (kick r A x))
  have hd (r : ℝ) : DifferentiableAt ℝ f r := (transport_deriv A B J x r).differentiableAt
  have hv (r : ℝ) (hr : r ∈ Icc (-C) C) : ‖deriv f r‖ ≤ ε := by
    rw [(transport_deriv A B J x r).deriv,norm_smul,Complex.norm_I,one_mul,
      kick_norm _ hb,norm_sub_rev]
    exact he r (abs_le.mpr hr)
  have hC : 0 ≤ C := (abs_nonneg _).trans hl
  have h := (convex_Icc (-C) C).norm_image_sub_le_of_norm_deriv_le
    (fun r _ => hd r) hv (show (0:ℝ) ∈ Icc (-C) C from ⟨neg_nonpos.mpr hC,hC⟩) (abs_le.mp hl)
  dsimp only [f] at h
  rw [neg_zero,kick_zero,kick_zero,ContinuousLinearMap.one_apply,ContinuousLinearMap.one_apply,
    sub_zero,Real.norm_eq_abs] at h
  rw [← kick_norm (-l) hb, map_sub,← ContinuousLinearMap.mul_apply,← kick_add,
    neg_add_cancel,kick_zero,ContinuousLinearMap.one_apply,norm_sub_rev]
  exact h

#print axioms tangent
#print axioms transport_deriv
#print axioms bound

end Kick

end ADM.Quantum.Osgood.Quadratic.Canonical
