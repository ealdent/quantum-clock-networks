import GowdyVolumeUVConcentrationBase
import Mathlib.MeasureTheory.Group.Convolution

/-! # Sharp interval concentration after an arbitrary random translation

Each section of the addition preimage is an interval of the same width.
The bound survives averaging over any probability law. A point mass at
zero recovers the original distribution, so the uniform constant is sharp.
-/
noncomputable section
namespace ADM.Gowdy.VolumeUVGamma
open MeasureTheory Set Filter
open scoped Topology ENNReal
set_option maxHeartbeats 600000

variable {α l u : ℝ}

theorem conv_noise_Ioc (μ : Measure ℝ) [IsProbabilityMeasure μ] (ha : 0 < α) (h : l ≤ u) :
    (μ ∗ noise α).real (Ioc l u) ≤ (u-l)/(Real.exp 1*α) := by
  let D := (u-l)/(Real.exp 1*α)
  have hD : 0 ≤ D := div_nonneg (sub_nonneg.mpr h) (by positivity)
  have hm : Measurable (fun x : ℝ × ℝ => x.1 + x.2) := by fun_prop
  rw [measureReal_def,Measure.conv,Measure.map_apply hm measurableSet_Ioc,
    Measure.prod_apply (measurableSet_Ioc.preimage hm)]
  apply ENNReal.toReal_le_of_le_ofReal hD
  refine le_trans (b := ∫⁻ _ : ℝ, ENNReal.ofReal D ∂μ) (lintegral_mono ?_) ?_
  · intro x
    have he : Prod.mk x ⁻¹' ((fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' Ioc l u) =
        Ioc (l-x) (u-x) := by
      ext y
      simp only [mem_preimage,mem_Ioc]
      constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith only [h₁,h₂]
    dsimp only
    rw [he]
    refine (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hD).mpr ?_
    exact (noise_Ioc ha (sub_le_sub_right h x)).trans_eq (by unfold D; ring)
  · rw [lintegral_const,measure_univ,mul_one]

theorem conv_noise_Ioc_optimal (ha : 0 < α) {B : ℝ}
    (h : ∀ μ : Measure ℝ, IsProbabilityMeasure μ → ∀ l u : ℝ, l ≤ u →
      (μ ∗ noise α).real (Ioc l u) ≤ B * (u-l)) :
    1/(Real.exp 1*α) ≤ B := by
  apply noise_Ioc_optimal ha
  simpa only [Measure.dirac_zero_conv] using h (Measure.dirac 0) inferInstance

theorem conv_noise_Icc (μ : Measure ℝ) [IsProbabilityMeasure μ] (ha : 0 < α) (h : l ≤ u) :
    (μ ∗ noise α).real (Icc l u) ≤ (u-l)/(Real.exp 1*α) := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  let d := ε * (Real.exp 1*α) / 2
  have hd : 0 < d := by unfold d; positivity
  have hs : Icc l u ⊆ Ioc (l-d) u := fun _ hx => ⟨(sub_lt_self l hd).trans_le hx.1,hx.2⟩
  refine (measureReal_mono hs).trans_lt ((conv_noise_Ioc μ ha
    ((sub_lt_self l hd).le.trans h)).trans_lt ?_)
  unfold d
  field_simp
  linarith only [mul_pos (mul_pos hε (Real.exp_pos 1)) ha]

theorem noise_Icc (ha : 0 < α) (h : l ≤ u) :
    (noise α).real (Icc l u) ≤ (u-l)/(Real.exp 1*α) := by
  simpa only [Measure.dirac_zero_conv] using conv_noise_Icc (Measure.dirac 0) ha h

#print axioms conv_noise_Ioc
#print axioms conv_noise_Ioc_optimal
#print axioms conv_noise_Icc
#print axioms noise_Icc

end ADM.Gowdy.VolumeUVGamma
