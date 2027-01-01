import GowdyVolumeChartCalculus
import GowdyVolumeChartRoot
import GowdyVolumePack
import GowdyVolumeTravelFlux

/-! # Carrier-independent bound on the crossing density

Each trace is controlled by the unit width of the signed momentum
support. For the weighted part, the continuous square root acts in
the Hilbert fibre and preserves this same support. -/

noncomputable section
namespace ADM.Gowdy.VolumeRegular
open Filter History MeasureTheory Set VolumeFlow VolumeProp VolumeTrace VolumeCurrent VolumeEscape
open VolumePack (OnInterval)
open scoped Topology InnerProductSpace ENNReal
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1050000
set_option maxRecDepth 3200

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {x z : Kin E} {s R a b c t H : ℝ}

omit [CompleteSpace E] in
theorem reciprocal_support (hx : OnInterval s x) (hz : TimesK z x) : OnInterval s z := by
  have he : ∀ᵐ k : ℝ, k ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not,setOf_eq_eq_singleton] using
      (measure_singleton (μ := (volume : Measure ℝ)) (0:ℝ))
  filter_upwards [he,hx,hz] with k hk hu hv h
  apply smul_right_injective E (Complex.ofReal_ne_zero.mpr hk)
  exact hv.trans ((hu h).trans (smul_zero (k:ℂ)).symm)

omit [CompleteSpace E] in
theorem lift_support (B : E →L[ℂ] E) (hx : OnInterval s x) : OnInterval s (Lift B x) := by
  filter_upwards [hx,lift_ae B x] with k hk he h
  rw [he,hk h,map_zero]

omit [CompleteSpace E] in
theorem cut_support (R : ℝ) (hx : OnInterval s x) : OnInterval s (cut R x) := by
  filter_upwards [hx,cut_ae R x] with k hk he h
  rw [he]
  by_cases hu : k ∈ Icc (-R) R
  · rw [indicator_of_mem hu,hk h]
  rw [indicator_of_notMem hu]

theorem trace_bound (R c : ℝ) (hx : OnInterval s x) :
    ‖T R c x‖^2 ≤ ‖x‖^2 / (2*Real.pi) := by
  have he := cut_support R hx
  rw [← T_cut R c x,T_eq (cut_band R x) he.band c]
  exact (he.trace_sq c).trans (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (cut_le R x) 2) (by positivity))

variable (A : Model E)

theorem lift_square (t : ℝ) (x : Kin E) :
    (⟪x,Lift (A.C t) x⟫_ℂ).re =
      ‖Lift ((VolumeChart.canonical A).B t) x‖^2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
  apply congrArg Complex.re
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [lift_ae (A.C t) x,lift_ae ((VolumeChart.canonical A).B t) x]
    with k h₁ h₂
  rw [h₁,h₂,← ContinuousLinearMap.adjoint_inner_right,
    (VolumeChart.canonical A).square_apply]

theorem weighted_bound (R t c : ℝ) (hz : OnInterval s z) :
    (⟪T R c z,A.C t (T R c z)⟫_ℂ).re ≤
      (⟪z,Lift (A.C t) z⟫_ℂ).re / (2*Real.pi) := by
  have h := trace_bound R c (lift_support ((VolumeChart.canonical A).B t) hz)
  rw [VolumeChart.T_lift] at h
  rw [lift_square,← (VolumeChart.canonical A).square_apply,
    ContinuousLinearMap.adjoint_inner_right]
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).le.trans h

theorem flux_support (R t c : ℝ) (hx : OnInterval s x) (hz : OnInterval s z) :
    VolumeCurrent.flux A R x z 0 t c ≤
      (3/4 * ‖x‖^2 + VolumeTravel.energy A z t) / (2*Real.pi) := by
  have h₁ := trace_bound R c (hx.evolve A 0 t)
  rw [LinearIsometryEquiv.norm_map] at h₁
  have h₂ := weighted_bound A R t c (hz.evolve A 0 t)
  unfold VolumeCurrent.flux current VolumeTravel.energy
  rw [add_div,mul_div_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num)) h₂

theorem flux_bound (R t c : ℝ) (hx : OnInterval s x) (hz : TimesK z x) :
    VolumeCurrent.flux A R x z 0 t c ≤
      (3/4 * ‖x‖^2 + VolumeTravel.energy A z t) / (2*Real.pi) :=
  flux_support A R t c hx (reciprocal_support hx hz)

#print axioms reciprocal_support
#print axioms lift_support
#print axioms cut_support
#print axioms trace_bound
#print axioms lift_square
#print axioms weighted_bound
#print axioms flux_support
#print axioms flux_bound

end ADM.Gowdy.VolumeRegular
