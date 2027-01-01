import GowdyVolumeSubtractCandidate
import GowdyVolumeKickTest

/-! # Bare-model bounds on discrimination after arbitrary scalar cuts

A common unitary input cancels the first cut exactly. The remaining
reciprocal phase involves only the difference of integrated actions.
The right half-line probability is monotone in the parameter of run,
whose scalar phase is exp(-i r/k). -/
noncomputable section
namespace ADM.Gowdy.VolumePhaseContrast
open History MeasureTheory VolumeProp VolumeFlow VolumeSubtract
open VolumeCrossing (crossing event_by)
open VolumeKickTest (probability_le)
open ArealFourier (fourier)
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1100000
set_option maxRecDepth 3200
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3400

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {A B : Model E} (D : Cut A) (H : Cut B)

theorem right_mono (c : ℝ) (x : Kin E) :
    Monotone (fun r => ‖right c (fourier (run r x))‖^2) := by
  intro a b hab
  have hle : ‖left c (fourier (run b x))‖^2 ≤ ‖left c (fourier (run a x))‖^2 :=
    mass_antitone c x hab
  have ha := partition c (fourier (run a x))
  have hb := partition c (fourier (run b x))
  rw [LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map] at ha hb
  dsimp only
  linarith only [hle,ha,hb]

/-- A common input with reciprocal phase parameter s changes the residual
parameter in each model to s minus that model's integrated action. -/
theorem event_run (c t s : ℝ) (x : Kin E) :
    ‖(crossing D.model c).event (measurableSet_Iic (a := t)) (run s x)‖^2 =
      ‖right c (fourier (run (s - D.action 0 t) ((history A).U 0 t x)))‖^2 := by
  rw [event_by,LinearIsometryEquiv.norm_map,slice_apply,run_total,D.history_eq,
    ← run_add,sub_eq_add_neg]

theorem event_cancel (c t : ℝ) (x : Kin E) :
    ‖(crossing D.model c).event (measurableSet_Iic (a := t)) (run (D.action 0 t) x)‖^2 =
      ‖right c (slice A t x)‖^2 := by
  rw [event_run,sub_self,run_zero,slice_apply]

variable (c t : ℝ) {x : Kin E} {r : ℝ}

/-- For a unit bare input the absolute probability difference, with its
exact remaining scalar phase, bounds the operator distance from below. -/
theorem exact_gap (hx : ‖x‖ = 1) :
    |‖right c (slice A t x)‖^2 -
      ‖right c (fourier (run (D.action 0 t - H.action 0 t) ((history B).U 0 t x)))‖^2| ≤
    ‖(crossing D.model c).event (measurableSet_Iic (a := t)) -
      (crossing H.model c).event (measurableSet_Iic (a := t))‖ := by
  have hv : ‖run (D.action 0 t) x‖ = 1 := (LinearIsometryEquiv.norm_map _ _).trans hx
  rw [← event_cancel D,← event_run H]
  refine abs_sub_le_iff.mpr ⟨probability_le _ _ _ hv,?_⟩
  rw [norm_sub_rev]
  exact probability_le _ _ _ hv

/-- Any scalar comparison parameter r is allowed, including negative ones. -/
theorem lower (hx : ‖x‖ = 1) (hr : r ≤ H.action 0 t - D.action 0 t) :
    ‖right c (slice A t x)‖^2 - ‖right c (fourier (run (-r) ((history B).U 0 t x)))‖^2 ≤
    ‖(crossing D.model c).event (measurableSet_Iic (a := t)) -
      (crossing H.model c).event (measurableSet_Iic (a := t))‖ := by
  refine le_trans ?_ ((le_abs_self _).trans (exact_gap D H c t hx))
  apply sub_le_sub_left
  exact right_mono c ((history B).U 0 t x) (by linarith only [hr])

#print axioms right_mono
#print axioms event_run
#print axioms event_cancel
#print axioms exact_gap
#print axioms lower

end ADM.Gowdy.VolumePhaseContrast
