import GowdyVolumeCostFubini
import GowdyVolumeEscapeFamily
import GowdyVolumeSubtract

/-! # Integrated difference between ordered gravitational energy subtractions -/
noncomputable section
namespace ADM.Gowdy.VolumeCost
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory Set VolumeFlow VolumeProp VolumeTrace VolumeEscape VolumeSubtract
open VolumeCurrent
open scoped InnerProductSpace ENNReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {A : Model E} {x z w : Kin E} {R a b l r t : ℝ} (d e : Cut A)

theorem residual (t : ℝ) (x : E) :
    (e.amount t - d.amount t) * ‖x‖^2 ≤ (⟪x,d.model.C t x⟫_ℂ).re := by
  rw [d.form,sub_mul]
  exact sub_le_sub (e.le t x) le_rfl

theorem action_le (hab : a ≤ b) (he : ∀ t ∈ Icc a b, d.amount t ≤ e.amount t) :
    d.action a b ≤ e.action a b :=
  intervalIntegral.integral_mono_on hab (d.cont.intervalIntegrable a b)
    (e.cont.intervalIntegrable a b) he

theorem residence (hab : a ≤ b) (hlr : l ≤ r)
    (he : ∀ t ∈ Icc a b, d.amount t ≤ e.amount t)
    (hR : 0 ≤ R) (hx : Band R x) (hw : TimesK x w) (hb : Band R w) :
    (e.action a b - d.action a b) * (below d.model x b r - below d.model x a l) ≤
      (r-l) * ‖w‖^2 := by
  unfold Cut.action
  rw [← intervalIntegral.integral_sub (e.cont.intervalIntegrable _ _)
    (d.cont.intervalIntegrable _ _),← intervalIntegral.integral_mul_const]
  refine integrate (F := VolumeCurrent.flux d.model R w x 0) (flux_joint d.model R w x 0)
    ((e.cont.sub d.cont).mul continuous_const) hab hlr ?_
    (fun c _ => flux_le d.model 0 a b c hR hw hb hx)
  intro t ht
  have hz := sub_nonneg.mpr (he t ht)
  have hc : Floor d.model t t (e.amount t - d.amount t) := by
    intro s hs
    rw [le_antisymm hs.2 hs.1]
    exact residual d e t
  exact (mul_le_mul_of_nonneg_left (sub_le_sub (below_antitone d.model x r ht.2)
    (below_antitone d.model x l ht.1)) hz).trans
    (VolumeEscape.row d.model hz hc (show t ∈ Icc t t from ⟨le_rfl,le_rfl⟩) hlr hx w)

#print axioms residual
#print axioms action_le
#print axioms residence

end ADM.Gowdy.VolumeCost
