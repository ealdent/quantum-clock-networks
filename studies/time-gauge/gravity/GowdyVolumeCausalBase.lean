import GowdyVolumeUnitary

/-! # Bounds in both directions for area distributions in the volume chart -/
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

theorem area (c b : ℝ) (x : Kin E) :
    ‖left b (frame G c x).val‖^2 = ‖right c (slice A b x)‖^2 := by
  rw [frame_val,left,chart_event,event_by,LinearIsometryEquiv.norm_map]

theorem no_retreat (h : c ≤ d) (b : ℝ) (X : Data G) :
    ‖left b (move G c d X).val‖^2 ≤ ‖left b X.val‖^2 := by
  obtain ⟨x,rfl⟩ := (frame G c).surjective X
  rw [move_frame,area,area]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (event_mono measurableSet_Ioi measurableSet_Ioi (Ioi_subset_Ioi h) _) 2

theorem forward (h : c ≤ d) (a : ℝ) (X : Data G) :
    ‖left a X.val‖^2 ≤ ‖left (a + 4/3*(d-c)) (move G c d X).val‖^2 := by
  obtain ⟨x,rfl⟩ := (frame G c).surjective X
  rw [move_frame,area,area]
  exact slice_cone_right A (by linarith) (by linarith) x

theorem backward (h : d ≤ c) (a : ℝ) (X : Data G) :
    ‖left (a + 4/3*(d-c)) (move G c d X).val‖^2 ≤ ‖left a X.val‖^2 := by
  have he := forward G h (a+4/3*(d-c)) (move G c d X)
  rwa [move_comp,move_self,show a+4/3*(d-c)+4/3*(c-d)=a by ring] at he

theorem no_advance (h : d ≤ c) (b : ℝ) (X : Data G) :
    ‖left b X.val‖^2 ≤ ‖left b (move G c d X).val‖^2 := by
  have he := no_retreat G h b (move G c d X)
  rwa [move_comp,move_self] at he

#print axioms area
#print axioms no_retreat
#print axioms forward
#print axioms backward
#print axioms no_advance

end ADM.Gowdy.VolumeCausal
