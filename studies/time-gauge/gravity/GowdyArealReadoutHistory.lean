import GowdyArealReadoutBound
import GowdyHistoryObservable

/-! # Measuring the mean on the group-averaged history -/
noncomputable section
namespace ADM.Gowdy.ArealReadout
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory ArealHilbert ArealFree ArealNested
open ArealMass (M)
open Physical (fixed)
open Real
open scoped InnerProductSpace ENNReal
variable (e : Sign)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- This is the same slice operator at every unknown reading. -/
def projector {S : Set ℝ} (hS : MeasurableSet S) : Kin (Kin E) →L[ℂ] Kin (Kin E) :=
  position.symm.toLinearIsometry.toContinuousLinearMap.comp
    ((event hS).comp position.toLinearIsometry.toContinuousLinearMap)

theorem position_projector {S : Set ℝ} (hS : MeasurableSet S) (x : Kin (Kin E)) :
    position (projector hS x) = event hS (position x) :=
  position.apply_symm_apply _

theorem projector_idem {S : Set ℝ} (hS : MeasurableSet S) (x : Kin (Kin E)) :
    projector hS (projector hS x) = projector hS x := by
  apply position.injective
  rw [position_projector,position_projector,event_idem]

theorem state_probability {S : Set ℝ} (hS : MeasurableSet S)
    (D : Dynamics (Kin (Kin E))) (a b : ℝ) (x : Kin (Kin E)) :
    law (output D a b x) S = ENNReal.ofReal
      (‖D.observable b (projector hS) ((D.read a).symm x)‖^2) := by
  have hy := D.read_transport a b ((D.read a).symm x)
  rw [LinearIsometryEquiv.apply_symm_apply] at hy
  rw [law_apply hS,←(D.read b).norm_map (D.observable b (projector hS) _),
    D.read_observable,← hy,← position.norm_map (projector hS _),position_projector]
  rfl

theorem history_probability {S : Set ℝ} (hS : MeasurableSet S)
    (a b B : ℝ) (x : Full) :
    law (output (dynamics e) a b (boost e B x)) S = ENNReal.ofReal
      (‖(dynamics e).observable b (projector hS) ((atLog e a).symm (boost e B x))‖^2) :=
  state_probability hS (dynamics e) a b (boost e B x)

#print axioms position_projector
#print axioms projector_idem
#print axioms state_probability
#print axioms history_probability

end ADM.Gowdy.ArealReadout
