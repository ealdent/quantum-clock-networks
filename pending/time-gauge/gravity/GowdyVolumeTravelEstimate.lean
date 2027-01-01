import GowdyVolumeTravelFlux
import GowdyVolumeEscapeCrossing

/-! # Integrated upper bound for travel in log volume

A crossing through each threshold between l and r costs the width r-l
in integrated current. The energy bound is imposed only on the packet
actually propagated from log area zero. -/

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

variable (A : Model E)

theorem through (a b : ℝ) (ht : t ∈ Icc l r) (hR : 0 ≤ R)
    (hz : TimesK z x) (hx : Band R x) (hb : Band R z) :
    below A x a l - below A x b r ≤ ∫ s in a..b, VolumeCurrent.flux A R x z 0 s t := by
  rw [flux_interval A 0 a b t hR hz hx hb]
  have h := sub_le_sub (monotone_volume A x a ht.1) (monotone_volume A x b ht.2)
  simp only [below,slice_apply] at h
  exact h

private theorem rectangle_swap {F : ℝ → ℝ → ℝ} {u v : ℝ}
    (hF : Continuous (fun p : ℝ × ℝ => F p.1 p.2)) (hab : a ≤ b) (hlr : l ≤ r)
    (hrow : ∀ q ∈ Icc l r, u ≤ ∫ t in a..b, F t q)
    (hcol : ∀ t ∈ Icc a b, (∫ q in l..r, F t q) ≤ v) :
    (r-l)*u ≤ (b-a)*v :=
  rectangle (F := fun q t => F t q) (hF.comp continuous_swap) hlr hab hrow hcol

theorem estimate (hab : a ≤ b) (hlr : l ≤ r)
    (hz : TimesK z x) (hx : Band R x) (hb : Band R z)
    (hH : ∀ t ∈ Icc a b, energy A z t ≤ H) :
    (r-l)*(below A x a l - below A x b r) ≤ (b-a)*(3/4*‖x‖^2 + H) := by
  let S := max R 0
  have hS : 0 ≤ S := le_max_right _ _
  have hs : R ≤ S := le_max_left _ _
  have h₁ := band_mono hs hx
  have h₂ := band_mono hs hb
  refine rectangle_swap (F := VolumeCurrent.flux A S x z 0)
    (flux_joint A S x z 0) hab hlr ?_ ?_
  · intro q hq
    exact through A a b hq hS hz h₁ h₂
  intro t ht
  exact (column A t hlr h₁ h₂).trans (add_le_add le_rfl (hH t ht))

theorem past (hab : a ≤ b) (hlr : l < r)
    (hz : TimesK z x) (hx : Band R x) (hb : Band R z)
    (hH : ∀ t ∈ Icc a b, energy A z t ≤ H) :
    below A x a l ≤ below A x b r + (b-a)*(3/4*‖x‖^2 + H)/(r-l) := by
  rw [add_comm,← sub_le_iff_le_add,le_div_iff₀' (sub_pos.mpr hlr)]
  exact estimate A hab hlr.le hz hx hb hH

theorem future (hab : a ≤ b) (hlr : l < r)
    (hz : TimesK z x) (hx : Band R x) (hb : Band R z)
    (hH : ∀ t ∈ Icc a b, energy A z t ≤ H) :
    ‖right r (slice A b x)‖^2 ≤ ‖right l (slice A a x)‖^2 +
      (b-a)*(3/4*‖x‖^2 + H)/(r-l) := by
  linarith only [below_add A x a l,below_add A x b r,past A hab hlr hz hx hb hH]

#print axioms through
#print axioms estimate
#print axioms past
#print axioms future

end ADM.Gowdy.VolumeTravel
