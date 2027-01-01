import GowdyVolumeChoiceTest
import GowdyVolumeCostRange

/-! # Leaving a positive gap makes the local volume chart onto -/
noncomputable section
namespace ADM.Gowdy.VolumeChoice
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory Set VolumeFlow VolumeProp VolumeTrace VolumeEscape VolumeSubtract
open VolumeUnitary VolumeChart
open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {A : Model E} (d : Cut A) {r : ℝ}

def lower (hr : 0 ≤ r) : Cut A where
  amount t := d.amount t - r
  cont := d.cont.sub continuous_const
  le t x := (mul_le_mul_of_nonneg_right (sub_le_self _ hr) (sq_nonneg _)).trans (d.le t x)

theorem difference (hr : 0 ≤ r) (a b : ℝ) :
    d.action a b - (lower d hr).action a b = (b-a)*r := by
  unfold Cut.action lower
  simp only
  rw [intervalIntegral.integral_sub (d.cont.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const,smul_eq_mul,sub_sub_cancel]

theorem unrestricted (hr : 0 < r) (c : ℝ) :
    Function.Surjective (chart (canonical (lower d hr.le).model) c) := by
  refine onto _ _ (Eventually.of_forall fun b =>
    (root_dense_iff _ b).mpr (kernel_zero _ b ?_))
  intro x hx
  rw [Cut.form]
  have hp := mul_pos hr (sq_pos_of_pos (norm_pos_iff.mpr hx))
  change 0 < (⟪x,A.C b x⟫_ℂ).re - (d.amount b - r) * ‖x‖^2
  linarith only [d.le b x,hp]

#print axioms lower
#print axioms difference
#print axioms unrestricted

end ADM.Gowdy.VolumeChoice
