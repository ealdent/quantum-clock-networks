import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import ModularTime.AreaNoiseIntegral

/-! The retained overlap is strictly increasing, and mixing bounds is
never advantageous when one needs a single mark. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.PhaseNoise
open Real Set MeasureTheory
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

open Filter
theorem response_zero : response 0 = 0 := by simp [response]
theorem response_pi : response π = 1 := by simp [response,pi_ne_zero]
theorem response_cont : Continuous response := by unfold response; fun_prop

theorem response_strict : StrictMono response := by
  intro a b hab
  have hp : 0 < (b-a)/2 := by linarith only [hab]
  have hd : |sin b - sin a| < b-a := by
    rw [sin_sub_sin,abs_mul,abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num)]
    have h₁ := mul_le_of_le_one_right (show 0 ≤ 2*|sin ((b-a)/2)| by positivity)
      (abs_cos_le_one ((b+a)/2))
    have h₂ := abs_sin_lt_abs hp.ne'
    rw [abs_of_pos hp] at h₂
    linarith
  unfold response
  exact div_lt_div_of_pos_right (by linarith only [(abs_lt.mp hd).1]) pi_pos

theorem threshold {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    ∃! b : ℝ, b ∈ Icc (0:ℝ) π ∧ response b = r := by
  obtain ⟨b,hb,he⟩ := intermediate_value_Icc pi_pos.le response_cont.continuousOn
    (show r ∈ Icc (response 0) (response π) by rwa [response_zero,response_pi])
  exact ⟨b,⟨hb,he⟩,fun _ h => response_strict.injective (h.2.trans he.symm)⟩

variable {I : Type*} [MeasurableSpace I] {ν : Measure I} [IsProbabilityMeasure ν]
    {b : I → ℝ}

theorem sin_int (hm : Measurable b) : Integrable (fun i => sin (b i)) ν := by
  apply Integrable.of_bound hm.sin.aestronglyMeasurable 1
  exact Eventually.of_forall fun i => by rw [norm_eq_abs]; exact abs_sin_le_one _

theorem mix {v : I → ℝ} (hm : Measurable b) (hb : ∀ᵐ i ∂ν, b i ∈ Icc (0:ℝ) π)
    (hi : Integrable v ν) (hv : ∀ᵐ i ∂ν, v i ≤ response (b i)) :
    (∫ i, v i ∂ν) ≤ response (∫ i, b i ∂ν) := by
  have hp : Integrable b ν := by
    apply Integrable.of_bound hm.aestronglyMeasurable π
    filter_upwards [hb] with i h
    rw [norm_eq_abs,abs_of_nonneg h.1]
    exact h.2
  have hj := strictConcaveOn_sin_Icc.concaveOn.le_map_integral
    continuous_sin.continuousOn isClosed_Icc hb hp (sin_int hm)
  apply (integral_mono_ae hi (show Integrable (fun i => response (b i)) ν from
    (hp.add (sin_int hm)).div_const π) hv).trans
  unfold response
  rw [integral_div,integral_add hp (sin_int hm)]
  exact div_le_div_of_nonneg_right (add_le_add le_rfl hj) pi_pos.le

end ModularTime.Gowdy.HistoryReader.PhaseNoise
