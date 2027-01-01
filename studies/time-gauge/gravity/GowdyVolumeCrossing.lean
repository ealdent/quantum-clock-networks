import GowdyVolumeCrossingSwitch

/-! # Unitary equivalence of the two group-averaged history spaces, with their clock statistics -/
noncomputable section
namespace ADM.Gowdy.VolumeCrossing
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory Set VolumeFlow VolumeProp
open scoped InnerProductSpace ENNReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (A : Model E)

/-- Between the two averaged history quotients, the switch is fixed by
its value at a single log volume. -/
def switchClock : PhysicalSpace A ≃ₗᵢ[ℂ] (byVolume (E := E)).Reduced :=
  (view A 0).trans (byVolume.read 0).symm

theorem evaluation (c : ℝ) (z : PhysicalSpace A) :
    byVolume.read c (switchClock A z) = view A c z := by
  refine ((byVolume (E := E)).read_transport 0 c _).symm.trans ?_
  have h : byVolume.read 0 (switchClock A z) = view A 0 z :=
    (byVolume.read 0).apply_symm_apply _
  rw [h,view_move]

theorem inverse_evaluation (c : ℝ) (z : (byVolume (E := E)).Reduced) :
    view A c ((switchClock A).symm z) = byVolume.read c z := by
  rw [← evaluation,LinearIsometryEquiv.apply_symm_apply]

theorem switch_unique (z : PhysicalSpace A) (y : (byVolume (E := E)).Reduced)
    (c : ℝ) (h : byVolume.read c y = view A c z) :
    y = switchClock A z := (byVolume.read c).injective (h.trans (evaluation A c z).symm)

theorem history_reciprocal (c b : ℝ) (z : PhysicalSpace A) :
    (crossing A 0).μ (byVolume.read c (switchClock A z)) (Iic b) =
      ArealWindow.law (ArealFourier.fourier ((history A).read b z)) (Ioi c) := by
  rw [evaluation,reciprocal]

#print axioms switchClock
#print axioms evaluation
#print axioms inverse_evaluation
#print axioms switch_unique
#print axioms history_reciprocal

end ADM.Gowdy.VolumeCrossing
