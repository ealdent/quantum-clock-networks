import GowdyVolumeCrossingBase

/-! # A normalized spectral measure for the area of a volume crossing -/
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

def crossing (c : ℝ) : VolumeSpectral.Family (Kin E) where
  P := passed A c
  continuous := passed_continuous A c
  self := passed_self A c
  idem := passed_idem A c
  mono x := by
    simp_rw [passed_norm]
    exact right_grows A c x
  bot x := by
    simp_rw [passed_norm]
    exact right_zero A c x
  top x := by
    simp_rw [passed_norm]
    exact right_full A c x

theorem crossed_by (c b : ℝ) (x : Kin E) :
    (crossing A c).μ x (Iic b) = ArealWindow.law (slice A b x) (Ioi c) := by
  rw [VolumeSpectral.Family.μ_Iic,ArealWindow.law_apply measurableSet_Ioi]
  exact congrArg (fun r : ℝ => ENNReal.ofReal (r^2)) (passed_norm A c b x)

theorem crossed_between (c a b : ℝ) (x : Kin E) :
    (crossing A c).μ x (Ioc a b) = ENNReal.ofReal
      (‖right c (slice A b x)‖^2 - ‖right c (slice A a x)‖^2) := by
  rw [VolumeSpectral.Family.μ_Ioc]
  change ENNReal.ofReal (‖passed A c b x‖^2 - ‖passed A c a x‖^2) = _
  rw [passed_norm,passed_norm]

theorem event_by (c b : ℝ) (x : Kin E) :
    (crossing A c).event (measurableSet_Iic (a := b)) x =
      (slice A b).symm (right c (slice A b x)) := by
  rw [VolumeSpectral.Family.event_Iic]
  rfl

#print axioms crossing
#print axioms crossed_by
#print axioms crossed_between
#print axioms event_by

end ADM.Gowdy.VolumeCrossing
