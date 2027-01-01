import ModularTime.AreaLevelPropagation

/-! Bounded threshold effects detect an increase in the maximum of
a momentum profile, on any space with full support. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Level
open Real Set MeasureTheory Filter Topology
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

variable {P : Type*} [TopologicalSpace P] [MeasurableSpace P] [OpensMeasurableSpace P]
    {μ : Measure P} [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    {u : P → ℝ → ℝ} {s b : ℝ}

def detector (b x : ℝ) := min 1 (max (x-b) 0)
def score (μ : Measure P) (u : P → ℝ → ℝ) (b s : ℝ) :=
  ∫ p, detector b (u p s) ∂μ

theorem detects (hc : Continuous (fun p => u p s)) :
    score μ u b s = 0 ↔ ∀ p, u p s ≤ b := by
  have h₁ : Continuous (fun p => detector b (u p s)) :=
    continuous_const.min ((hc.sub continuous_const).max continuous_const)
  have h₂ : Integrable (fun p => detector b (u p s)) μ := by
    apply Integrable.of_bound h₁.aestronglyMeasurable 1
    filter_upwards with p
    rw [norm_eq_abs,detector,abs_of_nonneg (le_min zero_le_one (le_max_right _ _))]
    exact min_le_left _ _
  constructor
  · intro he p
    by_contra! hp
    have h₃ : 0 < detector b (u p s) :=
      lt_min one_pos (lt_of_lt_of_le (sub_pos.mpr hp) (le_max_left _ _))
    exact (integral_pos_of_integrable_nonneg_nonzero h₁ h₂
      (fun _ => le_min zero_le_one (le_max_right _ _)) h₃.ne').ne' he
  intro h
  apply integral_eq_zero_of_ae
  filter_upwards with p
  simp [detector,max_eq_right (sub_nonpos.mpr (h p))]

end ModularTime.Gowdy.HistoryReader.Level
