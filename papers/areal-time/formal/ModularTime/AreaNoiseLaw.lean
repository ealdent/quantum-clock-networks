import ModularTime.AreaNoiseOrder

/-! Optimality for any family of couplings with a uniform output angle.
The family can have a general probability law over its labels. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.PhaseNoise
open Real Set MeasureTheory
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

open Read Filter
variable {Ω I : Type*} [MeasurableSpace Ω] [MeasurableSpace I]
    {ν : Measure I} [IsProbabilityMeasure ν]

structure Admissible (μ : Measure Ω) (t a : Ω → ℝ) (b : ℝ) : Prop where
  prob : IsProbabilityMeasure μ
  bound : b ∈ Icc (0:ℝ) π
  angle : Measurable t
  uniform : μ.map t = circle
  input : Measurable a
  cap : ∀ᵐ w ∂μ, |t w-a w| ≤ b

def overlap (μ : Measure Ω) (a : Ω → ℝ) := ∫ w, cos (a w) ∂μ

theorem accessible {μ : Measure Ω} {t a : Ω → ℝ} {b : ℝ}
    (h : Admissible μ t a b) : overlap μ a ≤ response b := by
  haveI := h.prob
  have hh : ∀ᵐ w ∂μ, t w ∈ Ioc (-π) π := by
    rw [← ae_map_iff h.angle.aemeasurable (p := fun x => x ∈ Ioc (-π) π)
        measurableSet_Ioc,h.uniform]
    exact circle_support
  have ha : Integrable (fun w => cos (a w)) μ := by
    apply Integrable.of_bound h.input.cos.aestronglyMeasurable 1
    exact Eventually.of_forall fun i => by rw [norm_eq_abs]; exact abs_cos_le_one _
  have ht : Integrable (retained b) (μ.map t) := by
    rw [h.uniform]
    exact circle_int (retained_cont _)
  rw [← unit_mean h.bound,← h.uniform,integral_map h.angle.aemeasurable
    (retained_cont _).aestronglyMeasurable]
  apply integral_mono_ae ha (ht.comp_measurable h.angle)
  filter_upwards [hh,h.cap] with w hw hc
  exact best_cos (abs_le.mpr ⟨hw.1.le,hw.2⟩) hc

theorem optimum {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    ∃ c : ℝ, Admissible circle id (clip c) c ∧ overlap circle (clip c) = r ∧
    ∀ (μ : I → Measure Ω) (t a : I → Ω → ℝ) (b : I → ℝ),
       Measurable b → Integrable (fun i => overlap (μ i) (a i)) ν →
       (∀ᵐ i ∂ν, Admissible (μ i) (t i) (a i) (b i)) →
       r ≤ (∫ i, overlap (μ i) (a i) ∂ν) → 4*c ≤ ∫ i, 4*b i ∂ν := by
  obtain ⟨c,⟨hc,hrc⟩,_⟩ := threshold hr
  refine ⟨c,⟨inferInstance,hc,measurable_id,Measure.map_id,
    (clip_cont c).measurable,Eventually.of_forall (fun t => (clip_attain hc.1 t).1)⟩,
    (clipped_mean hc).trans hrc,?_⟩
  intro μ t a b hm hi hh hlo
  have hu := mix hm (hh.mono (fun _ h => h.bound)) hi (hh.mono (fun _ h => accessible h))
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact response_strict.le_iff_le.mp (hrc.le.trans (hlo.trans hu))

end ModularTime.Gowdy.HistoryReader.PhaseNoise
