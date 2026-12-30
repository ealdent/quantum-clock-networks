import HJSampling
import InvariantVolumeGraphThin

/-! # A test for vanishing outer measure

The subsets in the statement need not be measurable. The measurable
integrated densities of the sampling serve as upper bounds.
-/
noncomputable section
namespace ADM.Quantum.HJ.Oscillation.Sampling
open TorusSpace Wheeler MeasureTheory Filter
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 950000

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem finite_sampling (s : Sampling μ) : IsFiniteMeasure μ := by
  have h : MemLp (fun _ : Ω => (1:ℂ)) 2 μ := by simpa only [seed_apply] using s.mem seed
  exact ⟨((memLp_const_iff (by norm_num) (by norm_num)).mp h).resolve_left one_ne_zero⟩

namespace Thin

theorem null_event [IsFiniteMeasure μ] (E : ℕ → Set Ω)
    (test : ∀ b : ℝ → ℝ, ContDiff ℝ ∞ b → (∀ x, 0 ≤ b x) → (∀ x ≠ 0, 0 < b x) →
      ∃ F : Ω → ℝ, Integrable F μ ∧ (∀ w, 0 ≤ F w) ∧
        ∀ n w, w ∈ E n → ∃ t : ℝ, |t| ≤ radius n ∧ 1 ≤ b t * F w) :
    ∃ n, μ (E n) = 0 := by
  by_contra! h
  have hm (n : ℕ) : 0 < μ.real (E n) := ENNReal.toReal_pos (h n) (measure_ne_top _ _)
  let e := fun n : ℕ => min 1 (μ.real (E n) / ((n:ℝ)+1))
  have he (n : ℕ) : 0 < e n := lt_min zero_lt_one (div_pos (hm n) (by positivity))
  obtain ⟨b,hb,hn,hp,hu⟩ := exists_minorant e he (fun _ => min_le_left _ _)
  obtain ⟨F,hF,hF₀,hF'⟩ := test b hb hn hp
  obtain ⟨n,hbig⟩ := exists_nat_gt (∫ w, F w ∂μ)
  have hsub : E n ⊆ {w | (e n)⁻¹ ≤ F w} := by
    intro w hw
    obtain ⟨t,ht,h'⟩ := hF' n w hw
    exact (inv_le_iff_one_le_mul₀ (he n)).mpr
      ((h'.trans (mul_le_mul_of_nonneg_right (hu n t ht) (hF₀ w))).trans_eq (mul_comm _ _))
  have he' : (n:ℝ)+1 ≤ (e n)⁻¹ * μ.real (E n) := by
    rw [le_inv_mul_iff₀ (he n)]
    exact (le_div_iff₀ (by positivity : 0 < (n:ℝ)+1)).mp (min_le_right _ _)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hF₀) hF (e n)⁻¹
  have hsmall := (he'.trans (mul_le_mul_of_nonneg_left (measureReal_mono hsub)
    (inv_nonneg.mpr (he n).le))).trans hmarkov
  linarith

end Thin
#print axioms finite_sampling
#print axioms Thin.null_event
end ADM.Quantum.HJ.Oscillation.Sampling
