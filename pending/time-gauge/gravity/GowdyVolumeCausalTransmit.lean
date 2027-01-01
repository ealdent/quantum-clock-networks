import GowdyVolumeCausalWave

/-! # Area transfer is an exact two-outcome amplitude on the original state -/
noncomputable section
namespace ADM.Gowdy.VolumeCausal
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory Set VolumeFlow VolumeProp VolumeTrace VolumeCrossing
open VolumeChart VolumeCurrent VolumeUnitary ArealWindow
open scoped InnerProductSpace ENNReal
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {A : Model E} (G : Factor A F) {a b c d : ℝ}

open VolumeSequence VolumeChannel

theorem first_cut (a c : ℝ) (x : Kin E) :
    left a (frame G c x).val = (frame G c (project A (above a c) x)).val := by
  rw [frame_val,frame_val,left,intertwine,project_above]

theorem last_cut (b d : ℝ) (x : Kin E) :
    right b (frame G d x).val = (frame G d (project A (above b d).neg x)).val := by
  have h (y : Kin (Fibre E F)) : right b y = y - left b y := by
    simpa only [right,left,compl_Iic] using event_neg (measurableSet_Iic (a := b)) y
  rw [h,first_cut,project_neg,map_sub]
  rfl

theorem transmit {x : Kin E} (a b c d : ℝ) :
    let X := frame G c (project A (above a c) x)
    (‖X‖ ≤ ‖x‖) ∧ left a X.val = X.val ∧
      ‖right b (move G c d X).val‖ = ‖run A [above a c,(above b d).neg] x‖ := by
  dsimp only
  refine ⟨((frame G c).norm_map _).trans_le (project_le _ _ _),?_,?_⟩
  · rw [← first_cut,left,event_idem]
  · rw [move_frame,last_cut]
    exact (frame G d).norm_map _

#print axioms first_cut
#print axioms last_cut
#print axioms transmit

end ADM.Gowdy.VolumeCausal
