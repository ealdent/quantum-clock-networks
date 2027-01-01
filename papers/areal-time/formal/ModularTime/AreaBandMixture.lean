import ModularTime.AreaBandEquality

/-! Mixtures of conditional laws on arbitrary probability spaces. Only the
conditional mean has to be integrable across the tags. The radius estimate
holds without any upper bound away from zero on the actual radius. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Spectral
open Real Set MeasureTheory Marks
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

open Filter

variable {I Ω : Type*} [MeasurableSpace I] [MeasurableSpace Ω]
    {ν : Measure I} [IsProbabilityMeasure ν] {μ : I → Measure Ω}
    {t E : I → Ω → ℝ} {x r : I → ℝ} {d a c : ℝ}

def meanPrice (μ : I → Measure Ω) (E : I → Ω → ℝ) (i : I) :=
  ∫ w, E i w ∂μ i

structure Mixture (ν : Measure I) (μ : I → Measure Ω)
    (t E : I → Ω → ℝ) (x r : I → ℝ) (d : ℝ) : Prop where
  pos : 0 < d
  prob : ∀ i, IsProbabilityMeasure (μ i)
  integrable : Integrable (meanPrice μ E) ν
  slices : ∀ᵐ i ∂ν, Slice (μ i) (t i) (E i) (x i) (r i) d

def Feasible (ν : Measure I) (x : I → ℝ) (a d : ℝ) : Prop :=
  ∀ᵐ i ∂ν, price a d+loss (x i) a ≤ price (x i) d

omit [IsProbabilityMeasure ν] in
theorem Mixture.with_cap (m : Mixture ν μ t E x r d)
    (hc : ∀ᵐ i ∂ν, ∀ᵐ w ∂μ i, E i w ≤ c) : Feasible ν x (opt π c d) d := by
  unfold Feasible
  filter_upwards [m.slices,hc] with i hi h
  exact joint_lower hi.pos m.pos ((le_add_of_nonneg_right hi.extra).trans
    (support_price hi.reaches hi.pos hi.above h))

omit [IsProbabilityMeasure ν] in
theorem Mixture.without_cap (m : Mixture ν μ t E x r d) : Feasible ν x (2*d) d := by
  have hd := m.pos
  have hp : price (2*d) d=4*d := by unfold price; field_simp; ring
  unfold Feasible
  filter_upwards [m.slices] with i hi
  rw [hp,exact_loss hi.pos d]

omit [IsProbabilityMeasure ν] in
theorem Mixture.lower_ae (m : Mixture ν μ t E x r d) (h : Feasible ν x a d) :
    ∀ᵐ i ∂ν, price a d ≤ meanPrice μ E i := by
  filter_upwards [m.slices,h] with i hi hl
  letI := m.prob i
  exact (le_add_of_nonneg_right (loss_nonneg hi.pos a)).trans
    (hl.trans ((le_add_of_nonneg_right hi.extra).trans hi.lower))

theorem Mixture.lower (m : Mixture ν μ t E x r d) (h : Feasible ν x a d) :
    price a d ≤ ∫ i, meanPrice μ E i ∂ν := by
  have ht := integral_mono_ae (integrable_const _) m.integrable (m.lower_ae h)
  simpa [measureReal_def] using ht

theorem Mixture.rigid (m : Mixture ν μ t E x r d) (h : Feasible ν x a d)
    (he : (∫ i, meanPrice μ E i ∂ν) ≤ price a d) :
    ∀ᵐ i ∂ν, Forced (μ i) (t i) (E i) (x i) (r i) d a := by
  have hn : 0 ≤ᵐ[ν] (fun i => meanPrice μ E i-price a d) :=
    (m.lower_ae h).mono fun _ hi => sub_nonneg.mpr hi
  have hz : ∀ᵐ i ∂ν, meanPrice μ E i-price a d=0 := by
    apply (integral_eq_zero_iff_of_nonneg_ae hn (m.integrable.sub (integrable_const _))).mp
    rw [integral_sub m.integrable (integrable_const _),he.antisymm (m.lower h)]
    simp [measureReal_def]
  filter_upwards [m.slices,h,hz] with i hi hl he'
  letI := m.prob i
  exact hi.forced (sub_eq_zero.mp he').le hl

end ModularTime.Gowdy.HistoryReader.Spectral
