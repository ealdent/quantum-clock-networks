import GowdyVolumeUnitaryRange

/-! # Unitary change of clock and evolution on the fixed space of allowed pairs -/
noncomputable section
namespace ADM.Gowdy.VolumeUnitary
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory Set VolumeFlow VolumeProp VolumeTrace VolumeCrossing
open VolumeChart VolumeCurrent
open scoped InnerProductSpace ENNReal
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {A : Model E} (G : Factor A F) {x z : Kin E} {R : ℝ}

theorem same_image (c d : ℝ) : image G c = image G d := by
  ext y
  change (∃ x, chart G c x = y) ↔ ∃ x, chart G d x = y
  rw [range_iff,range_iff]

abbrev Data := ↥(image G 0)

instance complete_data : CompleteSpace (Data G) :=
  (image_closed G 0).completeSpace_coe

/-- Data at every volume use a common, closed Hilbert subspace. -/
def frame (c : ℝ) : Kin E ≃ₗᵢ[ℂ] Data G :=
  LinearIsometryEquiv.ofSurjective
    (⟨(chart G c).toLinearMap.codRestrict (image G 0) (fun x =>
      in_image G 0 (admissible G c x)), fun x => (chart G c).norm_map x⟩ :
        Kin E →ₗᵢ[ℂ] Data G)
    (by
      rintro ⟨y,hy⟩
      rw [same_image G 0 c] at hy
      obtain ⟨x,hx⟩ := hy
      exact ⟨x,Subtype.ext hx⟩)

theorem frame_val (c : ℝ) (x : Kin E) : (frame G c x).val = chart G c x := rfl

def move (c d : ℝ) : Data G ≃ₗᵢ[ℂ] Data G :=
  (frame G c).symm.trans (frame G d)

theorem move_frame (c d : ℝ) (x : Kin E) :
    move G c d (frame G c x) = frame G d x := by
  change frame G d ((frame G c).symm (frame G c x)) = _
  rw [LinearIsometryEquiv.symm_apply_apply]

theorem move_self (c : ℝ) (Y : Data G) : move G c c Y = Y := by
  obtain ⟨x,rfl⟩ := (frame G c).surjective Y
  rw [move_frame]

theorem move_comp (c d e : ℝ) (Y : Data G) :
    move G d e (move G c d Y) = move G c e Y := by
  obtain ⟨x,rfl⟩ := (frame G c).surjective Y
  rw [move_frame,move_frame,move_frame]

theorem move_stationary (c d t : ℝ) (Y : Data G) :
    move G (c+t) (d+t) Y = move G c d Y := by
  have hh (a : ℝ) (x : Kin E) : frame G (a+t) (ArealFree.W 0 t x) = frame G a x := by
    apply Subtype.ext
    rw [frame_val,frame_val,covariance,add_sub_cancel_right]
  obtain ⟨x,rfl⟩ := (frame G c).surjective Y
  rw [move_frame,← hh c,move_frame,hh]

theorem data_event {S : Set ℝ} (hs : MeasurableSet S) (Y : Data G) :
    ArealWindow.event hs Y.val ∈ image G 0 := by
  obtain ⟨x,rfl⟩ := (frame G 0).surjective Y
  rw [frame_val,intertwine]
  exact ⟨_,rfl⟩

#print axioms same_image
#print axioms Data
#print axioms complete_data
#print axioms frame
#print axioms frame_val
#print axioms move
#print axioms move_frame
#print axioms move_self
#print axioms move_comp
#print axioms move_stationary
#print axioms data_event

end ADM.Gowdy.VolumeUnitary
