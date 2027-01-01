import GowdyVolumeSpanBase

/-! # Volume translations preserve the ready test domain -/

noncomputable section
namespace ADM.Gowdy.VolumeSpan
open Filter History MeasureTheory Set VolumeProp VolumeTrace VolumeFlow VolumeCurrent VolumeChart
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

open ArealFree (W)

variable {x z : Kin E} {R : ℝ}

theorem modulate_times (r : ℝ) (h : TimesK z x) :
    TimesK (W 0 r z) (W 0 r x) := by
  filter_upwards [h,ArealFree.W_ae 0 r z,ArealFree.W_ae 0 r x] with k hk hz hx
  rw [hz,hx,sub_zero,smul_comm (k : ℂ),hk]

theorem modulate_band (r : ℝ) (h : Band R x) : Band R (W 0 r x) := by
  filter_upwards [h,ArealFree.W_ae 0 r x] with k hk hx h₁
  rw [hx,sub_zero,hk h₁,smul_zero]

theorem modulate_ready (r : ℝ) (i : Bool) (e : E) :
    TimesK (W 0 r (Z i e)) (W 0 r (X i e)) ∧ Band 1 (W 0 r (X i e)) ∧
      Band 1 (W 0 r (Z i e)) ∧ ∃ w : Kin E, TimesK (W 0 r (X i e)) w ∧ Band 1 w := by
  obtain ⟨ht,hx,hz,w,hw,hb⟩ := ready i e
  exact ⟨modulate_times r ht,modulate_band r hx,modulate_band r hz,
    W 0 r w,modulate_times r hw,modulate_band r hb⟩

#print axioms modulate_times
#print axioms modulate_band
#print axioms modulate_ready

end ADM.Gowdy.VolumeSpan
