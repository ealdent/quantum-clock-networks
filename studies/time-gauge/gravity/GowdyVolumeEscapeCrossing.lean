import GowdyVolumeEscapeLimit

/-! # Late and early tails of the reciprocal crossing measurement -/
noncomputable section
namespace ADM.Gowdy.VolumeEscape
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory Set VolumeFlow VolumeProp VolumeTrace
open ArealFourier (fourier)
open scoped InnerProductSpace ENNReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {x z w : Kin E} {R c : ℝ} {a b l r t D : ℝ}
open VolumeCurrent
variable (A : Model E)

open VolumeCrossing

theorem real_crossed (c b : ℝ) (x : Kin E) :
    ((crossing A c).μ x).real (Iic b) = ‖right c (slice A b x)‖^2 := by
  rw [VolumeSpectral.Family.real_Iic]
  exact congrArg (fun t : ℝ => t^2) (passed_norm A c b x)

theorem real_waiting (c b : ℝ) (x : Kin E) :
    ((crossing A c).μ x).real (Ioi b) = below A x b c := by
  rw [measureReal_def,VolumeSpectral.Family.μ_Ioi]
  change (ENNReal.ofReal (‖x‖^2 - ‖passed A c b x‖^2)).toReal = _
  rw [passed_norm,← below_add A x b c,add_sub_cancel_right,
    ENNReal.toReal_ofReal (below_nonneg _ _ _ _)]

theorem real_between (c : ℝ) (hab : a ≤ b) (x : Kin E) :
    ((crossing A c).μ x).real (Ioc a b) =
      ‖x‖^2 - ‖right c (slice A a x)‖^2 - below A x b c := by
  rw [measureReal_def,crossed_between,ENNReal.toReal_ofReal (sub_nonneg.mpr (right_grows A c x hab))]
  linarith only [below_add A x b c]

theorem monotone_volume (x : Kin E) (a : ℝ) (h : l ≤ r) :
    below A x a l ≤ below A x a r := slice_cone A le_rfl (by simpa only [sub_self,
      mul_zero,add_zero] using h) x

theorem monotone_right (x : Kin E) (a : ℝ) (h : l ≤ r) :
    ‖right r (slice A a x)‖^2 ≤ ‖right l (slice A a x)‖^2 := by
  linarith only [monotone_volume A x a h,below_add A x a r,below_add A x a l]

theorem crossed_as_late (hab : a < b) (hlr : l ≤ r) (hD : 0 < D) (hc : Floor A a b D)
    (hR : 0 ≤ R) (hx : ‖x‖ ≤ 1) :
    ((crossing A r).μ x).real (Ioi b) ≤ below A x a l +
      (4 * ‖x - cut R x‖ + (r-l)*R^2 / ((b-a)*D)) := by
  rw [real_waiting,add_comm]
  exact sub_le_iff_le_add.mp (tail_residence A hab hlr hD hc hR hx)

theorem crossed_as_early (hab : a < b) (hlr : l ≤ r) (hD : 0 < D) (hc : Floor A a b D)
    (hR : 0 ≤ R) (hx : ‖x‖ ≤ 1) :
    ((crossing A l).μ x).real (Iic a) ≤ ‖right r (slice A b x)‖^2 +
      (4 * ‖x - cut R x‖ + (r-l)*R^2 / ((b-a)*D)) := by
  rw [real_crossed]
  linarith only [below_add A x a l,below_add A x b r,tail_residence A hab hlr hD hc hR hx]

#print axioms real_crossed
#print axioms real_waiting
#print axioms real_between
#print axioms monotone_volume
#print axioms monotone_right
#print axioms crossed_as_late
#print axioms crossed_as_early

end ADM.Gowdy.VolumeEscape
