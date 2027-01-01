import ModularTime.AreaNoiseClip

/-! Uniform angular integration of the optimal adjacent overlap. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.PhaseNoise
open Real Set MeasureTheory
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

open Read intervalIntegral
def response (b : ℝ) := (b+sin b)/π

theorem half_mean {b : ℝ} (hb : b ∈ Icc (0:ℝ) π) :
    (∫ t in (0:ℝ)..π, retained b t) = b+sin b := by
  have hi := (retained_cont b).intervalIntegrable (μ := volume)
  have h₀ : (∫ t in (0:ℝ)..b, retained b t) = ∫ _t in (0:ℝ)..b, (1:ℝ) := by
    apply integral_congr
    rw [uIcc_of_le hb.1]
    intro t ht
    rw [retained,abs_of_nonneg ht.1,max_eq_right (sub_nonpos.mpr ht.2),cos_zero]
  have h₁ : (∫ t in b..π, retained b t) = ∫ t in b..π, cos (t-b) := by
    apply integral_congr
    rw [uIcc_of_le hb.2]
    intro t ht
    rw [retained,abs_of_nonneg (hb.1.trans ht.1),max_eq_left (sub_nonneg.mpr ht.1)]
  rw [← integral_add_adjacent_intervals (hi 0 b) (hi b π),h₀,h₁,
    intervalIntegral.integral_const,smul_eq_mul,mul_one,sub_zero,
    integral_comp_sub_right cos,sub_self,
    integral_eq_sub_of_hasDerivAt (f := sin) (fun x _ => hasDerivAt_sin x)
      (continuous_cos.intervalIntegrable _ _),sin_pi_sub,sin_zero,sub_zero]

theorem reflect {f : ℝ → ℝ} (hf : ∀ t, f (-t) = f t) :
    (∫ t in -π..(0:ℝ), f t) = ∫ t in (0:ℝ)..π, f t := by
  have h := integral_comp_neg (a := 0) (b := π) f
  simpa only [hf,neg_zero] using h.symm

theorem unit_mean {b : ℝ} (hb : b ∈ Icc (0:ℝ) π) :
    (∫ t, retained b t ∂circle) = response b := by
  have hi := (retained_cont b).intervalIntegrable (μ := volume)
  rw [circle,MeasureTheory.integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul,
    ← integral_of_le (show -π ≤ π by linarith [pi_pos]),
    ← integral_add_adjacent_intervals (hi (-π) 0) (hi 0 π),
    reflect (f := retained b) (fun t => by simp [retained]), half_mean hb,response]
  ring

theorem clipped_mean {b : ℝ} (hb : b ∈ Icc (0:ℝ) π) :
    (∫ t, cos (clip b t) ∂circle) = response b := by
  simp_rw [fun t => (clip_attain hb.1 t).2,unit_mean hb]

end ModularTime.Gowdy.HistoryReader.PhaseNoise
