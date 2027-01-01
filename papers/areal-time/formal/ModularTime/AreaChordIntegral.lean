import ModularTime.AreaChordSupport

/-! The prescribed cosine and sine means alone determine the average of
the supporting function. The cost gap is integrated over a general probability law. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.DiskChord
open Real Set MeasureTheory
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

open Filter
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : Ω → ℝ} {p d : ℝ}

structure Data (μ : Measure Ω) (T : Ω → ℝ) (p d : ℝ) : Prop where
  measurable : Measurable T
  nonneg : ∀ᵐ w ∂μ, 0 ≤ T w
  angle : d ∈ arc
  weight : p ∈ Icc (0:ℝ) 1
  real_part : (∫ w, cos (T w) ∂μ) = (1-p)+p*cos d
  imag_part : (∫ w, sin (T w) ∂μ) = p*sin d

theorem Data.cos_int (h : Data μ T p d) :
    Integrable (fun w => cos (T w)) μ := by
  apply Integrable.of_bound h.measurable.cos.aestronglyMeasurable 1
  exact Eventually.of_forall fun w => by rw [norm_eq_abs]; exact abs_cos_le_one _

theorem Data.sin_int (h : Data μ T p d) :
    Integrable (fun w => sin (T w)) μ := by
  apply Integrable.of_bound h.measurable.sin.aestronglyMeasurable 1
  exact Eventually.of_forall fun w => by rw [norm_eq_abs]; exact abs_sin_le_one _

theorem Data.support_int (h : Data μ T p d) (c : Cost) :
    Integrable (fun w => support c d (T w)) μ :=
  (((integrable_const (1:ℝ)).sub h.cos_int).const_mul _).add (h.sin_int.const_mul _)

theorem Data.support_mean (h : Data μ T p d) (c : Cost) :
    (∫ w, support c d (T w) ∂μ) = p*c.f d := by
  unfold support
  have hp : Integrable (fun w => 1-cos (T w)) μ := (integrable_const _).sub h.cos_int
  rw [integral_add (hp.const_mul _) (h.sin_int.const_mul _),
    integral_const_mul,integral_const_mul,integral_sub (integrable_const _) h.cos_int,
    h.real_part,h.imag_part,integral_const,show μ.real univ=1 by simp [measureReal_def],one_smul,← contact c h.angle,support]
  ring

theorem Data.minimum (h : Data μ T p d) (c : Cost)
    (hi : Integrable (fun w => c.f (T w)) μ) :
    p*c.f d ≤ ∫ w, c.f (T w) ∂μ := by
  rw [← h.support_mean]
  exact integral_mono_ae (h.support_int c) hi (h.nonneg.mono (fun _ ht => bound c h.angle ht))

theorem Data.exact (h : Data μ T p d) (c : Cost)
    (hi : Integrable (fun w => c.f (T w)) μ) :
    (∫ w, c.f (T w) ∂μ) = p*c.f d ↔ ∀ᵐ w ∂μ, T w = 0 ∨ T w = d := by
  have ha : ∀ᵐ w ∂μ, 0 ≤ c.f (T w)-support c d (T w) :=
    h.nonneg.mono (fun _ ht => sub_nonneg.mpr (bound c h.angle ht))
  rw [← h.support_mean,← sub_eq_zero,← integral_sub hi (h.support_int c),
    integral_eq_zero_iff_of_nonneg_ae ha (hi.sub (h.support_int c))]
  apply eventually_congr
  filter_upwards [h.nonneg] with w hw
  change c.f (T w)-support c d (T w)=0 ↔ _
  rw [sub_eq_zero,eq_comm,equality c h.angle hw]

end ModularTime.Gowdy.HistoryReader.DiskChord
