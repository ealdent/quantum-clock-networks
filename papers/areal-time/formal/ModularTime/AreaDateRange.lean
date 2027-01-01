import ModularTime.AreaDateContact

/-! Every subthreshold positive derivative norm is represented. The trial family
alone forces the transition at pi/2 and the zero-speed endpoint. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Date
open Real Finset
set_option maxHeartbeats 1350000

open MeasureTheory Filter
open scoped Topology
variable {b s p : ℝ}

theorem rate_onto (hs : s ∈ interiorBand) :
    ∃ b ∈ interiorBand, rate b = s := by
  let f := fun b : ℝ => b^3*sin b-s^2*(b*sin b+cos b)
  have hp := left_pos hs
  have hc : Continuous f := by unfold f; fun_prop
  have h0 : 0 ∈ Set.Ioo (f 0) (f (π/2)) := by
    simp only [f,sin_zero,cos_zero,cos_pi_div_two,sin_pi_div_two,Set.mem_Ioo]
    constructor
    · linarith only [sq_pos_of_pos hp]
    · have ht := mul_pos (half_pos pi_pos) (sub_pos.mpr
        (show s^2 < (π/2)^2 by nlinarith only [hs.1,hs.2,pi_pos]))
      linarith only [ht]
  obtain ⟨b,hb,he⟩ := intermediate_value_Ioo (half_pos pi_pos).le hc.continuousOn h0
  refine ⟨b,hb,?_⟩
  have hd := slope_positive hb
  have ht := sine_pos hb
  have h2 : rate b ^ 2 = s^2 := by
    rw [rate,div_pow,sq_sqrt hd.le,div_eq_iff hd.ne',denominator]
    field_simp
    dsimp [f] at he
    linarith only [congrArg (b * ·) he]
  exact (sq_eq_sq₀ (rate_pos hb).le hp.le).mp h2

theorem below_one (hb : b ∈ interiorBand) : profile b < 1 := by
  have ht : 0 < tailMass b := by
    rw [tails_mass hb]
    have := left_pos hb
    have := cosine_pos hb
    have := tan_pos_of_pos_of_lt_pi_div_two hb.1 hb.2
    positivity
  have hu : 0 < coreMass b+tailMass b := by
    rw [wave_mass hb]
    have := left_pos hb
    have := slope_positive hb
    positivity
  rw [← (trial_attainment hb).1,div_lt_one hu]
  exact lt_add_of_pos_right _ ht

theorem Trial.at_zero (h : Trial p 0) : p ≤ 0 := by
  have he : Tendsto (fun x : ℝ => sin x^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_sin.pow 2).continuousWithinAt :
      ContinuousWithinAt (fun x => sin x^2) (Set.Ioi 0) 0).tendsto
  apply ge_of_tendsto he
  filter_upwards [Ioo_mem_nhdsGT (half_pos pi_pos)] with x hx
  have ht := h x hx
  have hh : 0 < scaleSq x := by
    have := left_pos hx
    have := cosine_pos hx
    unfold scaleSq
    positivity
  apply le_of_mul_le_mul_left _ hh
  simpa only [zero_pow (by decide : (2:ℕ)≠0),add_zero] using ht

theorem mean_threshold {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {P D : α → ℝ}
    (h : ∀ᵐ i ∂μ, Trial (P i) (D i) ∧ 0 ≤ D i)
    (hp : Integrable P μ) (hd : Integrable D μ)
    (hs : (∫ i, D i ∂μ) ≤ s) (hf : 1 ≤ ∫ i, P i ∂μ) : π/2 ≤ s := by
  by_contra! hh
  have h0 := (integral_nonneg_of_ae (h.mono fun _ hi => hi.2)).trans hs
  have hm : (s+π/2)/2 ∈ interiorBand := ⟨by positivity,by linarith⟩
  obtain ⟨b,hb,he⟩ := rate_onto hm
  have hx := trial_mean hb h hp hd
    (hs.trans (show s ≤ rate b by rw [he]; linarith))
  rw [at_rate hb] at hx
  exact (below_one hb).not_ge (hf.trans hx)

end ModularTime.Gowdy.HistoryReader.Date
