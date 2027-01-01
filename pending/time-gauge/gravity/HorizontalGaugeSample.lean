import HorizontalGaugeShell
import MovingGaugeStatistic

/-! # Non-independent leading Fourier coefficients

Prove shell convergence only for deterministic tests in a countable
dense set. A pathwise operator bound then permits the coefficient to be
taken from the very same realization without conditioning. -/
noncomputable section
namespace ADM.MovingGauge.Horizontal
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
namespace Shell
open MeasureTheory
variable {A E Ω : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a : ℕ → A} {T : ℕ → A →L[ℝ] E} {M : A → ℝ}

theorem extend (hd : DenseRange a) (hm : Continuous M)
    (hb : ∃ C, ∀ j, ‖T j‖ ≤ C)
    (ht : ∀ i, Tendsto (fun j => ‖T j (a i)‖) atTop (𝓝 (M (a i)))) :
    ∀ u, Tendsto (fun j => ‖T j u‖) atTop (𝓝 (M u)) := by
  obtain ⟨C,hC⟩ := hb
  intro u
  refine Metric.tendsto_nhds.mpr (fun ε he => ?_)
  have hs : ∀ᶠ v in 𝓝 u, C * ‖u - v‖ + dist (M v) (M u) < ε/2 := by
    apply (isOpen_lt (by fun_prop :
      Continuous fun v => C * ‖u - v‖ + dist (M v) (M u)) continuous_const).mem_nhds
    simpa using half_pos he
  obtain ⟨v,hv,hv'⟩ := mem_closure_iff_nhds.mp (hd u) _ hs
  obtain ⟨i,rfl⟩ := hv'
  change C * ‖u - a i‖ + dist (M (a i)) (M u) < ε/2 at hv
  filter_upwards [Metric.tendsto_nhds.mp (ht i) (ε/2) (half_pos he)] with j hj
  have h1 := dist_norm_norm_le (T j u) (T j (a i))
  rw [← map_sub] at h1
  have h2 := h1.trans (((T j).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (hC j) (norm_nonneg _)))
  refine (dist_triangle4 _ ‖T j (a i)‖ (M (a i)) _).trans_lt ?_
  linarith only [h2,hv,hj]

variable [MeasurableSpace Ω] {μ : Measure Ω}
    {L : ℕ → Ω → A →L[ℝ] E} {p : ℕ → ℕ → ℝ}

structure Moments (μ : Measure Ω) (L : ℕ → Ω → A →L[ℝ] E)
    (a : ℕ → A) (p : ℕ → ℕ → ℝ) (M : A → ℝ) : Prop where
  dense : DenseRange a
  cont : Continuous M
  pos : ∀ u, 0 ≤ M u
  bound : ∀ᵐ z ∂μ, ∃ C, ∀ j, ‖L j z‖ ≤ C
  mean : ∀ i, Tendsto (p i) atTop (𝓝 (M (a i)^2))
  measurable : ∀ i j, Measurable fun z => ‖L j z (a i)‖^2
  square : ∀ i j, Integrable (fun z => (‖L j z (a i)‖^2-p i j)^2) μ
  variance : ∀ i, Summable fun j => ∫ z, (‖L j z (a i)‖^2-p i j)^2 ∂μ

theorem Moments.samplewise (h : Moments μ L a p M) :
    ∀ᵐ z ∂μ, ∀ u, Tendsto (fun j => ‖L j z u‖) atTop (𝓝 (M u)) := by
  have ht (i : ℕ) : ∀ᵐ z ∂μ, Tendsto (fun j => ‖L j z (a i)‖) atTop (𝓝 (M (a i))) := by
    filter_upwards [vanish (Z:=fun j z => ‖L j z (a i)‖^2-p i j)
      (fun j => (h.measurable i j).sub measurable_const) (h.square i) (h.variance i)] with z hz
    simpa only [sub_add_cancel,zero_add,Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq (h.pos _)] using (hz.add (h.mean i)).sqrt
  filter_upwards [h.bound, ae_all_iff.mpr ht] with z hb ht'
  exact extend (T:=fun j => L j z) h.dense h.cont hb ht'

theorem Moments.regular (h : Moments μ L a p M) {d : Data Ω E} {k : ℕ} {coeff : Ω → A}
    (hy : ∀ᵐ z ∂μ, Summable fun j => Shell.square (k+5+5) j (d.Y j z))
    (hw : ∀ᵐ z ∂μ, Summable fun j => Shell.square k j (d.W j z))
    (hr : ∀ᵐ z ∂μ, Tendsto (fun j => ‖L j z (coeff z) - weight j (k+5) • d.D j z‖)
      atTop (𝓝 0))
    (hb : ∀ᵐ z ∂μ, 0 < M (coeff z)) :
    ∀ᵐ z ∂μ, (d.blocks k).Regular (M ∘ coeff) z := by
  filter_upwards [h.samplewise,hy,hw,hr,hb] with z hl hY hW hR hB
  refine Shell.regular hY hW ?_ hB
  have ha : Tendsto (fun j => ‖weight j (k+5) • d.D j z‖) atTop (𝓝 (M (coeff z))) := by
    apply (hl (coeff z)).congr_dist
    exact squeeze_zero (fun _ => dist_nonneg) (fun _ => dist_norm_norm_le _ _) hR
  exact ha.pow 2

#print axioms extend
#print axioms Moments.samplewise
#print axioms Moments.regular
end Shell
end ADM.MovingGauge.Horizontal
