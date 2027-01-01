import GowdyArealSpeedIntegral
import GowdyArealSpeedEvents

/-! # Resolution and mean clock energy for the covariant area measurement

The bound is uniform over arbitrary joint states, including superpositions
of log scales and both signs of the homogeneous momentum. The energy refers
to the clock, with the radiation Hilbert space carried as a spectator.
-/
noncomputable section
namespace ADM.Gowdy.ArealSpeed
open History MeasureTheory Set Filter Real ArealFree ArealCovariant ArealNested
open ArealReadout (position position_ae)
open ArealFourier (fourier fourier_shift_ae)
open scoped Topology ENNReal InnerProductSpace
set_option maxHeartbeats 820000
set_option maxRecDepth 2800
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable [CompleteSpace E] {δ η K : ℝ} {x : Packet E}

omit [CompleteSpace E] [InnerProductSpace ℂ E] [NormedAddCommGroup E] in
theorem gap_pos (hη : 0 ≤ η) (hh : η < 1/2) : 0 < gap η :=
  pow_pos (sub_pos.mpr (Real.sqrt_lt_sqrt hη (by linarith))) 2

/-- Any measurable decision region separated from its translate gives a speed limit. -/
theorem cost {S : Set ℝ} (hS : MeasurableSet S) (d : ℝ)
    (hs : (fun q : ℝ => q+d) ⁻¹' S ⊆ Sᶜ) (hη : 0 ≤ η) (hh : η ≤ 1/2)
    (hx : ‖x‖ = 1) (hm : mean x ≠ ⊤) (hp : probability x Sᶜ ≤ ENNReal.ofReal η) :
    gap η ≤ |d| * (mean x).toReal := by
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm)
    (separated_cost hS d hs hη hh hx hp)
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by unfold gap; positivity),
    ENNReal.toReal_ofReal (by positivity)] at h
  linarith only [h]

/-- A unit input localized to resolution δ with failure probability at most η
must pay the indicated mean energy, with no finite band assumption. -/
theorem resolution (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hh : η ≤ 1/2)
    (hx : ‖x‖ = 1) (hm : mean x ≠ ⊤)
    (hp : probability x {q | δ ≤ |q|} ≤ ENNReal.ofReal η) :
    gap η ≤ 2*δ * (mean x).toReal := by
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm)
    (resolution_extended hδ hη hh hx hp)
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by unfold gap; positivity),
    ENNReal.toReal_ofReal (by positivity)] at h
  linarith only [h]

theorem resolution_integral (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hh : η ≤ 1/2)
    (hx : ‖x‖ = 1) (hm : mean x ≠ ⊤)
    (hp : probability x {q | δ ≤ |q|} ≤ ENNReal.ofReal η) :
    (√(1-η)-√η)^2 ≤ 2*δ *
      ((∫ l : ℝ, ∫ k : ℝ, |k| * ‖channel true x l k‖^2) +
       (∫ l : ℝ, ∫ k : ℝ, |k| * ‖channel false x l k‖^2)) := by
  rw [← mean_toReal hm]
  exact resolution hδ hη hh hx hm hp

/-- In a finite energy band the cutoff itself bounds the first moment. -/
theorem bandwidth (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hh : η ≤ 1/2) (hK : 0 ≤ K)
    (hx : ‖x‖ = 1) (hb : Band K x)
    (hp : probability x {q | δ ≤ |q|} ≤ ENNReal.ofReal η) :
    gap η ≤ 2*δ*K := by
  have h := mean_bound hK hx hb
  have hm := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  exact (resolution hδ hη hh hx hm hp).trans (mul_le_mul_of_nonneg_left
    ((ENNReal.le_ofReal_iff_toReal_le hm hK).mp h) (by positivity))

/-- Directly matches a single-sign preparation with a finite positive spectrum. -/
theorem bandwidth_one (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hh : η ≤ 1/2) (hK : 0 ≤ K)
    (hx : ‖x‖ = 1) (hz : channel false x = 0)
    (hb : ∀ᵐ l : ℝ, ∀ᵐ k : ℝ, k ∉ Icc 0 K → channel true x l k = 0)
    (hp : probability x {q | δ ≤ |q|} ≤ ENNReal.ofReal η) :
    gap η ≤ 2*δ*K :=
  bandwidth hδ hη hh hK hx (band_one hz hb) hp

#print axioms gap_pos
#print axioms cost
#print axioms resolution
#print axioms resolution_integral
#print axioms bandwidth
#print axioms bandwidth_one

end ADM.Gowdy.ArealSpeed
