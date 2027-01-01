import GowdyVolumeGapCovNorm
import GowdyArealHardyPacket

/-! # Optimal discrimination at any volume threshold -/
noncomputable section
namespace ADM.Gowdy.VolumeGapCov
open History MeasureTheory Set VolumeProp VolumeCrossing
open scoped InnerProductSpace
set_option maxHeartbeats 960000
set_option maxRecDepth 3200
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3400
open VolumeFlow (right slice)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [Nontrivial E] (P Q : Model E) (c : ℝ)

theorem event_eq_sSup {S : Set ℝ} (hS : MeasurableSet S) :
    ‖(crossing P c).event hS - (crossing Q c).event hS‖ =
      sSup {r : ℝ | ∃ x : Kin E, ‖x‖ = 1 ∧ r =
        |‖(crossing P c).event hS x‖^2 - ‖(crossing Q c).event hS x‖^2|} := by
  obtain ⟨x,_,hx⟩ := ArealHardy.positive_unit (E := E)
  exact norm_eq_sSup _ _ _ ⟨x,hx⟩

/-- The optimal absolute probability contrast on a single input state. -/
theorem gap_eq_sSup (t : ℝ) :
    ‖(crossing P c).event (measurableSet_Iic (a := t)) -
      (crossing Q c).event (measurableSet_Iic (a := t))‖ =
    sSup {r : ℝ | ∃ x : Kin E, ‖x‖ = 1 ∧ r =
      |‖right c (slice P t x)‖^2 - ‖right c (slice Q t x)‖^2|} := by
  rw [event_eq_sSup]
  simp only [event_by,LinearIsometryEquiv.norm_map]

#print axioms event_eq_sSup
#print axioms gap_eq_sSup

end ADM.Gowdy.VolumeGapCov
