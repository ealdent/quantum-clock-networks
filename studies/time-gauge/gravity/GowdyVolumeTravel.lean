import GowdyVolumeTravelEstimate

/-! # Upper tails from a bounded reciprocal energy

Far positive volume at later log area and far negative volume at
earlier log area each cost at least the distance from the launch
window. The same bounds describe the reciprocal crossing laws. -/

noncomputable section
namespace ADM.Gowdy.VolumeTravel
open Filter History MeasureTheory Set VolumeFlow VolumeProp VolumeTrace VolumeCurrent VolumeEscape
open ArealFourier (fourier)
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 950000
set_option maxRecDepth 3000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {x z : Kin E} {R a b l r t H : ℝ}

open VolumeCrossing
variable (A : Model E)

theorem past_zero (ha : a ≤ 0) (hlr : l < r)
    (hz : TimesK z x) (hx : Band R x) (hb : Band R z)
    (hH : ∀ t ∈ Icc a 0, energy A z t ≤ H) :
    below A x a l ≤ ‖left r (fourier x)‖^2 + (-a)*(3/4*‖x‖^2+H)/(r-l) := by
  have h := past A ha hlr hz hx hb hH
  simpa only [below,slice_zero,zero_sub] using h

theorem future_zero (hb₀ : 0 ≤ b) (hlr : l < r)
    (hz : TimesK z x) (hx : Band R x) (hb : Band R z)
    (hH : ∀ t ∈ Icc 0 b, energy A z t ≤ H) :
    ‖right r (slice A b x)‖^2 ≤ ‖right l (fourier x)‖^2 + b*(3/4*‖x‖^2+H)/(r-l) := by
  have h := future A hb₀ hlr hz hx hb hH
  rw [slice_zero,sub_zero] at h
  exact h

theorem waiting (hab : a ≤ b) (hlr : l < r)
    (hz : TimesK z x) (hx : Band R x) (hb : Band R z)
    (hH : ∀ t ∈ Icc a b, energy A z t ≤ H) :
    ((crossing A l).μ x).real (Ioi a) ≤ ((crossing A r).μ x).real (Ioi b) +
      (b-a)*(3/4*‖x‖^2+H)/(r-l) := by
  rw [real_waiting,real_waiting]
  exact past A hab hlr hz hx hb hH

theorem crossed (hab : a ≤ b) (hlr : l < r)
    (hz : TimesK z x) (hx : Band R x) (hb : Band R z)
    (hH : ∀ t ∈ Icc a b, energy A z t ≤ H) :
    ((crossing A r).μ x).real (Iic b) ≤ ((crossing A l).μ x).real (Iic a) +
      (b-a)*(3/4*‖x‖^2+H)/(r-l) := by
  rw [real_crossed,real_crossed]
  exact future A hab hlr hz hx hb hH

theorem propagation {h L D : ℝ} (hh : 0 ≤ h) (hD : 0 < D)
    (hz : TimesK z x) (hx : Band R x) (hb : Band R z)
    (hH : ∀ t ∈ Icc (-h) h, energy A z t ≤ H) :
    below A x (-h) (-(L+D)) + ‖right (L+D) (slice A h x)‖^2 ≤
      ‖left (-L) (fourier x)‖^2 + ‖right L (fourier x)‖^2 + 2*h*(3/4*‖x‖^2+H)/D := by
  have h₁ := past_zero A (neg_nonpos.mpr hh) (show -(L+D) < -L by linarith) hz hx hb
    (fun t ht => hH t (Icc_subset_Icc le_rfl hh ht))
  have h₂ := future_zero A hh (show L < L+D by linarith) hz hx hb
    (fun t ht => hH t (Icc_subset_Icc (neg_nonpos.mpr hh) le_rfl ht))
  rw [neg_neg,show -L - -(L+D) = D by ring] at h₁
  rw [add_sub_cancel_left] at h₂
  refine (add_le_add h₁ h₂).trans_eq ?_
  ring

#print axioms past_zero
#print axioms future_zero
#print axioms waiting
#print axioms crossed
#print axioms propagation

end ADM.Gowdy.VolumeTravel
