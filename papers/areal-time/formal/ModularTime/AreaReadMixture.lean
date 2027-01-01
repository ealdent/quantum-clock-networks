import ModularTime.AreaReadOptimum

/-! The converse survives a conditional distribution of energies.
Only integrability of the first energy moment is required. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Read
open Real MeasureTheory Set Filter
open scoped Topology
set_option maxHeartbeats 1200000

theorem blur_limit : Tendsto blur atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => 2*(n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  simpa only [Real.sqrt_zero] using (h.const_div_atTop (π^2)).sqrt

variable {a s : ℝ} {n : ℕ} [NeZero n] {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E] {α ι : Type*} [MeasurableSpace α]
  [MeasurableSpace ι] {μ : Measure ι} [IsProbabilityMeasure μ]
  {P : ι → Fiber α} {v : ι → Fin n → Fin n → E}

theorem mean_orbit (ha : 0 < a) (h : ∀ᵐ i ∂μ, OrbitGram (P i).μ (P i).f (v i))
    (hv : Integrable (fun i => success (v i)) μ)
    (he : Integrable (fun i => (P i).energy) μ)
    (hp : (∫ i, (P i).energy ∂μ) ≤ 4*s) :
    (∫ i, success (v i) ∂μ) ≤ tangent a (s+blur n) := by
  let u := fun i => (P i).energy/4 + blur n
  have hi : Integrable u μ := (he.div_const 4).add (integrable_const _)
  have hm : Integrable (fun i => u i - width a) μ := hi.sub (integrable_const _)
  have hj : Integrable (fun i => tangent a (u i)) μ :=
    (integrable_const _).add (hm.const_mul _)
  refine (integral_mono_ae hv hj (h.mono fun i hh => orbit_bound (P i) hh ha)).trans ?_
  unfold tangent
  rw [integral_add (integrable_const _) (hm.const_mul _),integral_const_mul,
    integral_sub hi (integrable_const _)]
  simp only [u,integral_add (he.div_const 4) (integrable_const _),integral_div,
    integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
  exact tangent_mono ha (by linarith only [hp] :
    (∫ i, (P i).energy ∂μ)/4 + blur n ≤ s + blur n)

theorem mean_linear (h : ∀ᵐ i ∂μ, OrbitGram (P i).μ (P i).f (v i))
    (hv : Integrable (fun i => success (v i)) μ)
    (he : Integrable (fun i => (P i).energy) μ)
    (hp : (∫ i, (P i).energy ∂μ) ≤ 4*s) :
    (∫ i, success (v i) ∂μ) ≤ s+blur n := by
  have hi : Integrable (fun i => (P i).energy/4 + blur n) μ :=
    (he.div_const 4).add (integrable_const _)
  refine (integral_mono_ae hv hi (h.mono fun i hh => orbit_linear (P i) hh)).trans ?_
  rw [integral_add (he.div_const 4) (integrable_const _),integral_div,integral_const,
    measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
  linarith only [hp]

theorem supporting_limit (a : ℝ) :
    Tendsto (fun n => tangent a (width a + blur n)) atTop (𝓝 (peak a)) := by
  have hc : Continuous (tangent a) := by unfold tangent; fun_prop
  have h := (hc.tendsto (width a+0)).comp (tendsto_const_nhds.add blur_limit)
  simpa [Function.comp_def,tangent] using h

end ModularTime.Gowdy.HistoryReader.Read
