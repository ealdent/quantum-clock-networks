import TorusCanonicalEncode

/-! # Phase cancellation for physical carrier observations -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Classical
open AntiWick.Infinite (neutral End)
open ADM.Slice.Tidal
open ADM.Slice.Tidal.Fock (WaveMode)
open ADM.Slice.Tidal.Fock.Lift (Reserve dynamics_law)
open ADM.Slice.WaveSharp (phase phase_norm phase_add)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1200000
variable {E : Fock.Lift.Scheme} {K K' : Set Fock.Space} {ε C : ℝ}

/-- Free unitary conjugation at a conformal-time separation. -/
def radiate (r : ℝ) (B : Fock.Space →L[ℂ] Fock.Space) : Fock.Space →L[ℂ] Fock.Space :=
  Fock.flow (-r) * B * Fock.flow r

/-- The free Heisenberg reading from log-time zero. -/
def radiation (s c t : ℝ) (B : Fock.Space →L[ℂ] Fock.Space) : Fock.Space →L[ℂ] Fock.Space :=
  radiate (elapsed s c t) B

theorem radiate_apply (r : ℝ) (B : Fock.Space →L[ℂ] Fock.Space) (x : Fock.Space) :
    radiate r B x = Fock.flow (-r) (B (Fock.flow r x)) := rfl

theorem radiate_undo (r : ℝ) (B : Fock.Space →L[ℂ] Fock.Space) (x : Fock.Space) :
    Fock.flow r (radiate r B x) = B (Fock.flow r x) := by
  rw [radiate_apply,← ContinuousLinearMap.mul_apply,← Fock.flow_law.add,
    add_neg_cancel,Fock.flow_law.zero,ContinuousLinearMap.one_apply]

theorem light_physical (s c t : ℝ) (J : Reserve E) (R : ℕ) (x : Fock.Space) :
    phase (E.fee R * elapsed s c t) • light s c t (J.physical R x) =
      J.physical R (Fock.Lift.dynamics E R (elapsed s c t) x) :=
  Subtype.ext (rotate_physical s c t J R x)

/-- No relation on the order of the two readings is required. -/
theorem beam_physical (s c p q : ℝ) (J : Reserve E) (R : ℕ) (x : Fock.Space) :
    phase (E.fee R * (elapsed s c q - elapsed s c p)) • beam s c p q (J.physical R x) =
      J.physical R (Fock.Lift.dynamics E R (elapsed s c q - elapsed s c p) x) := by
  have h := light_physical s c p J R (Fock.Lift.dynamics E R (-elapsed s c p) x)
  rw [← ContinuousLinearMap.mul_apply,← (dynamics_law E R).add,add_neg_cancel,
    (dynamics_law E R).zero,ContinuousLinearMap.one_apply] at h
  have hi := congrArg (light s c p).symm h
  rw [map_smul,LinearIsometryEquiv.symm_apply_apply] at hi
  rw [beam,LinearIsometryEquiv.trans_apply,← hi,map_smul,smul_smul,← phase_add,
    ← mul_add,sub_add_cancel,light_physical,← ContinuousLinearMap.mul_apply,
    ← (dynamics_law E R).add,sub_eq_add_neg]

/-- Phase cancellation before taking the carrier limit. The finite operation
only needs to approximate the limiting input and output. -/
theorem radiate_estimate (J : Reserve E) (R : ℕ) (U : Physical) (r : ℝ)
    (hu : ∀ x, phase (E.fee R * r) • U (J.physical R x) = J.physical R (Fock.Lift.dynamics E R r x))
    (P : End) (B : Fock.Space →L[ℂ] Fock.Space) (x : Fock.Space) :
    ‖observe U P (J.physical R x) - J.physical R (radiate r B x)‖ ≤
      ‖P‖ * ‖Fock.Lift.dynamics E R r x - Fock.flow r x‖ +
      ‖P (J.physical R (Fock.flow r x)) - J.physical R (B (Fock.flow r x))‖ +
      ‖Fock.Lift.dynamics E R r (radiate r B x) - Fock.flow r (radiate r B x)‖ := by
  have h (x y : ↥neutral) : ‖observe U P x - y‖ =
      ‖P (phase (E.fee R * r) • U x) - phase (E.fee R * r) • U y‖ := by
    rw [← U.norm_map (observe U P x - y),map_sub,observe_apply,
      LinearIsometryEquiv.apply_symm_apply,map_smul,← smul_sub,norm_smul,phase_norm,one_mul]
  rw [h,hu,hu]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (J.physical R (B (Fock.flow r x))) _).trans
    (add_le_add ?_ ?_)
  · refine (norm_sub_le_norm_sub_add_norm_sub _ (P (J.physical R (Fock.flow r x))) _).trans
      (add_le_add ?_ le_rfl)
    rw [← map_sub,← map_sub]
    exact (P.le_opNorm _).trans_eq (by rw [LinearIsometry.norm_map])
  rw [norm_sub_rev,← map_sub,LinearIsometry.norm_map,radiate_undo]

#print axioms beam_physical
#print axioms radiate_estimate

end ADM.Quantum.Osgood.Quadratic.Canonical
