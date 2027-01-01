import ModularTime.AreaBandMixture

/-! L¹ concentration of the momentum radius in the limiting problem.
The estimate uses the actual mean price and the slack above its optimum. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Spectral
open Real Set MeasureTheory Marks
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

open Filter
variable {I Ω : Type*} [MeasurableSpace I] [MeasurableSpace Ω]
    {ν : Measure I} [IsProbabilityMeasure ν] {μ : I → Measure Ω}
    {t E : I → Ω → ℝ} {x r : I → ℝ} {d a : ℝ}

theorem pair_loss {u v x a : ℝ} (hx : 0 < x) :
    2*u*v*|x-a| ≤ u^2*x+v^2*loss x a := by
  unfold loss
  field_simp
  have h := sq_nonneg (u*x-v*|x-a|)
  rw [sub_sq,mul_pow,mul_pow,sq_abs] at h
  linarith only [h]

omit [IsProbabilityMeasure ν] in
theorem Mixture.gap_ae (m : Mixture ν μ t E x r d) (h : Feasible ν x a d) :
    ∀ᵐ i ∂ν, x i ≤ meanPrice μ E i ∧
      loss (x i) a+r i ≤ meanPrice μ E i-price a d := by
  filter_upwards [m.slices,h] with i hi hl
  letI := m.prob i
  have hx := hi.pos
  have hp : x i ≤ price (x i) d := le_add_of_nonneg_right (by positivity)
  have hn : price (x i) d+r i ≤ meanPrice μ E i := hi.lower
  constructor <;> linarith only [hn,hl,hi.extra,hp]

theorem Mixture.radius_bound (m : Mixture ν μ t E x r d) (h : Feasible ν x a d)
    (hx : Measurable x) :
    (∫ i, |x i-a| ∂ν)^2 ≤
    (∫ i, meanPrice μ E i ∂ν)*((∫ i, meanPrice μ E i ∂ν)-price a d) := by
  let u := ∫ i, |x i-a| ∂ν
  let v := ∫ i, meanPrice μ E i ∂ν
  have hv : 0 < v := by
    have hpos : ∀ᵐ i ∂ν, 0 < meanPrice μ E i := by
      filter_upwards [m.slices,m.gap_ae h] with i hi he using hi.pos.trans_le he.1
    apply (integral_nonneg_of_ae (hpos.mono fun _ hi => hi.le)).lt_of_ne
    intro he
    have hz := (integral_eq_zero_iff_of_nonneg_ae (hpos.mono fun _ hi => hi.le)
      m.integrable).mp he.symm
    obtain ⟨i,h₁,h₂⟩ := (hpos.and hz).exists
    exact h₁.ne h₂.symm
  have hi : Integrable x ν := by
    apply m.integrable.mono' hx.aestronglyMeasurable
    filter_upwards [m.slices,m.gap_ae h] with i hs he
    rw [norm_eq_abs,abs_of_pos hs.pos]
    exact he.1
  have hc : Integrable (fun i => meanPrice μ E i-price a d) ν :=
    m.integrable.sub (integrable_const _)
  have h₁ := m.integrable.const_mul (u^2)
  have h₂ := hc.const_mul (v^2)
  have h₃ : Integrable (fun i => 2*u*v*|x i-a|) ν :=
    (hi.sub (integrable_const _)).abs.const_mul _
  have hl : (∫ i, 2*u*v*|x i-a| ∂ν) ≤
      ∫ i, u^2*meanPrice μ E i+v^2*(meanPrice μ E i-price a d) ∂ν := by
    apply integral_mono_ae h₃ (h₁.add h₂)
    filter_upwards [m.slices,m.gap_ae h] with i hs he
    exact (pair_loss hs.pos).trans (add_le_add
      (mul_le_mul_of_nonneg_left he.1 (sq_nonneg u))
      (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right hs.extra).trans he.2)
        (sq_nonneg v)))
  rw [integral_const_mul,integral_add h₁ h₂,integral_const_mul,integral_const_mul,
    integral_sub m.integrable (integrable_const _),integral_const] at hl
  simp only [measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at hl
  change 2*u*v*u ≤ u^2*v+v^2*(v-price a d) at hl
  change u^2 ≤ v*(v-price a d)
  apply le_of_mul_le_mul_left _ hv
  linarith only [hl]

end ModularTime.Gowdy.HistoryReader.Spectral
