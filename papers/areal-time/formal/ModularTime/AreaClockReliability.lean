import ModularTime.AreaClockDiagnostic

/-! Relate a reader designed for excitation y to the worst clipped mean
at one resolution Y. The converse uses a diluted wrong-label input. -/
noncomputable section
namespace ModularTime.Gowdy.Diagnostic
open MeasureTheory Set Filter Real Topology
set_option maxHeartbeats 1400000
variable {Y y J M R c d β : ℝ}

theorem rescale (hy : 0 < Y) (hz : 0 < y) (k : ℝ) :
    clipped y k ≤ (1+Y/y)*clipped Y k := by
  unfold clipped
  by_cases h : Y ≤ max 0 k
  · rw [min_eq_left ((one_le_div hy).mpr h),mul_one]
    exact (clip_mem hz k).2.trans (le_add_of_nonneg_right (by positivity))
  rw [min_eq_right ((div_le_one hy).mpr (le_of_not_ge h)),add_mul,one_mul]
  exact (min_le_right _ _).trans (by
    rw [show Y/y*(max 0 k/Y) = max 0 k/y by field_simp]
    exact le_add_of_nonneg_left (by positivity))

theorem one_scale (hy : 0 < Y) (hz : 0 < y) (hj : 0 < J) (hc : 0 ≤ c)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hm : ∫ k, clipped Y k ∂μ ≤ M)
    (h : Y*M ≤ y) (hr : R ≤ c*(1/J + ∫ k, clipped (y*J) k ∂μ)) :
    R ≤ c*(2*(1/J) + M) := by
  have h0 := mul_pos hz hj
  have hu := integral_mono (clip_int h0 μ)
    ((clip_int hy μ).const_mul (1+Y/(y*J))) (rescale hy h0)
  rw [integral_const_mul] at hu
  have h1 := hu.trans (mul_le_mul_of_nonneg_left hm (by positivity))
  rw [add_mul,one_mul,div_mul_eq_mul_div] at h1
  have h2 : Y*M/(y*J) ≤ 1/J := by
    rw [div_le_div_iff₀ h0 hj,one_mul]
    exact mul_le_mul_of_nonneg_right h hj.le
  exact hr.trans (mul_le_mul_of_nonneg_left (by linarith only [h1,h2]) hc)

theorem power (hm : M ∈ Icc (0:ℝ) 1) (hb : β ∈ Ioc (0:ℝ) 1) (hc : 0 ≤ c)
    (hj : 1/J ≤ d*M^β) (hr : R ≤ c*(2*(1/J) + M)) :
    R ≤ c*(2*d+1)*M^β := by
  have h : M ≤ M^β := by
    rcases hm.1.eq_or_lt with hz|hp
    · rw [← hz,Real.zero_rpow hb.1.ne']
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hp hm.2 hb.2
  rw [mul_assoc]
  exact hr.trans (mul_le_mul_of_nonneg_left (by linarith) hc)

/-- Only the component with the same statistics as the wrong label is
used. There is no fidelity comparison for the diluted state itself. -/
theorem diluted {a b θ η : ℝ} (hθ : θ ∈ Icc (0:ℝ) 1)
    (ha : 0 ≤ a) (hc : c ≤ a+b)
    (hr : a ≤ R) (hr' : θ*b + (1-θ)*η ≤ R) (he : 0 ≤ η) :
    θ*c/2 ≤ R := by
  have h1 := mul_le_mul_of_nonneg_left hc hθ.1
  have h2 := mul_le_of_le_one_left ha hθ.2
  have h3 := mul_nonneg (sub_nonneg.mpr hθ.2) he
  linarith only [h1,h2,hr,hr',h3]

theorem consistency_iff {F : ℕ → Family} {S risk : ℕ → ℝ}
    (hs : ∀ n, 0 < S n) (hc : 0 < c) (hb : 0 < β)
    (hr : ∀ n, c*test (F n) (S n) ≤ risk n)
    (hu : ∀ n, risk n ≤ d*(test (F n) (S n))^β) :
    Tendsto risk atTop (𝓝 0) ↔
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => tail (F n) (S n) ε) atTop (𝓝 0) := by
  rw [← test_iff F S hs]
  have h (n) := (uniform (F n) (hs n) zero_lt_one).1
  constructor
  · intro ht
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun n => risk n/c) atTop (𝓝 0) by simpa using ht.div_const c) h
    intro n
    rw [le_div_iff₀ hc,mul_comm]
    exact hr n
  intro ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun n => (mul_nonneg hc.le (h n)).trans (hr n)) hu
  simpa only [Real.zero_rpow hb.ne',mul_zero] using
    (ht.rpow_const (p:=β) (Or.inr hb.le)).const_mul d

end ModularTime.Gowdy.Diagnostic
