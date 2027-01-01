import GowdyVolumeCrossingCovariant

/-! # Common changes of volume threshold preserve crossing distances

Each of the two models transforms by exactly the same unitary,
including for an arbitrary measurable set of log areas. -/
noncomputable section
namespace ADM.Gowdy.VolumeGapCov
open History MeasureTheory Set VolumeProp VolumeCrossing
open scoped InnerProductSpace
set_option maxHeartbeats 960000
set_option maxRecDepth 3200
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3400

private theorem norm_intertwine {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (L R : E →L[ℂ] E) (V : E ≃ₗᵢ[ℂ] E) (h : ∀ x, V (L x) = R (V x)) :
    ‖L‖ = ‖R‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg R)
    intro x
    rw [← V.norm_map (L x),h]
    exact (R.le_opNorm (V x)).trans_eq (by rw [V.norm_map])
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L)
    intro y
    obtain ⟨x,rfl⟩ := V.surjective y
    rw [← h,V.norm_map,V.norm_map]
    exact L.le_opNorm x

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (P Q : Model E) (c d : ℝ)

/-- The operator distance between crossing events is independent of the threshold. -/
theorem event_eq {S : Set ℝ} (hS : MeasurableSet S) :
    ‖(crossing P c).event hS - (crossing Q c).event hS‖ =
      ‖(crossing P d).event hS - (crossing Q d).event hS‖ := by
  apply norm_intertwine _ _ (ArealFree.W 0 (d-c))
  intro x
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.sub_apply,map_sub,
    VolumeCrossing.move P,VolumeCrossing.move Q,show c + (d-c) = d by ring]

theorem gap_eq (t : ℝ) :
    ‖(crossing P c).event (measurableSet_Iic (a := t)) -
      (crossing Q c).event (measurableSet_Iic (a := t))‖ =
    ‖(crossing P d).event (measurableSet_Iic (a := t)) -
      (crossing Q d).event (measurableSet_Iic (a := t))‖ :=
  event_eq P Q c d measurableSet_Iic

#print axioms event_eq
#print axioms gap_eq

end ADM.Gowdy.VolumeGapCov
