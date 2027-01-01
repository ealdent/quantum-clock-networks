import HorizontalGaugeWard

/-! # Testing any well-approximated configuration-dependent shift

The approximation is a statement about ordinary real directional rates
on the outcome space. No convergence of unbounded operators is assumed. -/
noncomputable section
namespace ADM.MovingGauge.Horizontal
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
open MeasureTheory Slice.Pair
namespace Blocks
variable {E Ω : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace Ω] {μ : Measure Ω} {d : Blocks Ω E}
    {B : Ω → ℝ} {x : Lp ℂ 2 μ} {h : d.Observed μ B}
    {I : ℕ → Type} [∀ n, Fintype (I n)]

/-- Coefficients are independent of the block j. The two final fields
only concern the joint classical variation for each fixed test. -/
structure Approx (h : d.Observed μ B) (x : Lp ℂ 2 μ)
    (I : ℕ → Type) [∀ n, Fintype (I n)] where
  term : ∀ j n, I n → Term (h.op j) x
  rate : ∀ _j n : ℕ, I n → Ω → ℝ
  coeff : ∀ n, I n → Ω → ℝ
  hr : ∀ j n i, ⇑(term j n i).push =ᵐ[μ] fun z => (rate j n i z : ℂ) * x z
  hw : ∀ j n i, ⇑(term j n i).weight =ᵐ[μ] fun z => (coeff n i z : ℂ) * x z
  classical : ∀ j, ∀ᵐ z ∂μ, Tendsto (fun n => ∑ i, rate j n i z * coeff n i z)
    atTop (𝓝 (d.response j z))
  bound : ∀ j, ∃ C : Ω → ℝ, Integrable (fun z => C z * ‖x z‖ ^ 2) μ ∧
    ∀ n, ∀ᵐ z ∂μ, |∑ i, rate j n i z * coeff n i z| ≤ C z

namespace Approx
variable (A : Approx h x I)

def spatial (j n : ℕ) : ℂ := ∑ i, (A.term j n i).form

/-- Only the real part is forced. Neither the imaginary part nor phase
corrections in the implementing group enter this conclusion. -/
theorem transfer (j : ℕ) :
    Tendsto (fun n => -(2 * (A.spatial j n).re)) atTop (𝓝 (d.current j x)) := by
  let F (n : ℕ) (z : Ω) := (∑ i, A.rate j n i z * A.coeff n i z) * ‖x z‖^2
  have he (n : ℕ) := Term.integral (A.term j n) (h.self j) (A.rate j n) (A.coeff n)
    (A.hr j n) (A.hw j n)
  obtain ⟨C,hi,hb⟩ := A.bound j
  have ht : Tendsto (fun n => ∫ z, F n z ∂μ) atTop (𝓝 (d.current j x)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n => (he n).1.aestronglyMeasurable)
      hi (fun n => ?_) ?_
    · filter_upwards [hb n] with z hz
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg ‖x z‖)]
      exact mul_le_mul_of_nonneg_right hz (sq_nonneg _)
    · filter_upwards [A.classical j] with z hz
      exact hz.mul_const _
  exact ht.congr fun n => (he n).2

def Matches (W : ℕ → ℂ) : Prop := ∀ j, Tendsto (A.spatial j) atTop (𝓝 (W j))

/-- Regardless of the construction of the proposed normal operators,
a matching bracket cannot be continuous on this shrinking sequence. -/
theorem charge (hx : x ≠ 0) {W : ℕ → ℂ} (hw : A.Matches W) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop, C ≤ ‖W j‖ := by
  obtain ⟨hl,hp⟩ := h.paid x
  have hp' := hp hx
  refine ⟨d.payment B x / 4,by positivity,?_⟩
  filter_upwards [hl.eventually (lt_mem_nhds (half_lt_self hp'))] with j hj
  have ht := (Complex.continuous_re.continuousAt.tendsto.comp (hw j)).const_mul 2
  have he : d.current j x = -(2 * (W j).re) := tendsto_nhds_unique (A.transfer j) ht.neg
  have hm := neg_le_abs (W j).re
  linarith only [he,hj,hm,Complex.abs_re_le_norm (W j)]

theorem no_small (hx : x ≠ 0) {W : ℕ → ℂ} (ht : Tendsto W atTop (𝓝 0)) :
    ¬ A.Matches W := by
  intro hw
  obtain ⟨C,hC,hb⟩ := A.charge hx hw
  have he := le_of_tendsto_of_tendsto tendsto_const_nhds ht.norm hb
  exact hC.not_ge (by simpa using he)

theorem no_vector (hx : x ≠ 0) (y : Lp ℂ 2 μ) :
    ¬ A.Matches (fun j => ⟪h.op j x,y⟫_ℂ) := by
  refine A.no_small hx ?_
  have hs : Tendsto (fun j => h.op j x) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun j => (h.op j).le_opNorm x)
      (by simpa using h.small.norm.mul_const ‖x‖)
  simpa using hs.inner (𝕜:=ℂ) (tendsto_const_nhds (x:=y))

/-- Even convergence of the tested matrix elements of vector-valued
regulators would contradict the response. -/
theorem no_weak (hx : x ≠ 0) (Y : ℕ → Lp ℂ 2 μ)
    (hy : ∀ j n, ⟪h.op j x,Y n⟫_ℂ = A.spatial j n) :
    ¬ ∃ y, ∀ j, Tendsto (fun n => ⟪h.op j x,Y n⟫_ℂ) atTop (𝓝 ⟪h.op j x,y⟫_ℂ) := by
  rintro ⟨y,hlim⟩
  exact A.no_vector hx y fun j => (hlim j).congr (hy j)

end Approx
end Blocks
#print axioms Blocks.Approx.transfer
#print axioms Blocks.Approx.charge
#print axioms Blocks.Approx.no_vector
#print axioms Blocks.Approx.no_weak
end ADM.MovingGauge.Horizontal
