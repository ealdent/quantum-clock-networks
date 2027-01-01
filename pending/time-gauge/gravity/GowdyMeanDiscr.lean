import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.Tactic.Linarith

/-! # A single decision event from separated scalar limits

The probabilities refer to arbitrary laws with the indicated second moments.
No independence or repeated sampling is required. -/

noncomputable section
namespace ADM.Gowdy.MeanDiscr
open MeasureTheory Filter
open scoped Topology

variable {c d : ℂ}

/-- A fixed decision event depending only on the two predictions. -/
def threshold (c d : ℂ) : Set ℂ := Metric.ball c (‖c-d‖/2)

theorem threshold_measurable (c d : ℂ) : MeasurableSet (threshold c d) :=
  Metric.isOpen_ball.measurableSet

private theorem tail {μ : Measure ℂ} [IsProbabilityMeasure μ] {S : Set ℂ}
    {r : ℝ} (hr : 0 < r) (hi : Integrable (fun z => ‖z-c‖^2) μ)
    (hs : ∀ z ∈ S, r ≤ ‖z-c‖) :
    μ.real S ≤ (∫ z, ‖z-c‖^2 ∂μ) / r^2 := by
  have hp : 0 ≤ᵐ[μ] fun z => ‖z-c‖^2 := Eventually.of_forall fun _ => sq_nonneg _
  have hm := mul_meas_ge_le_integral_of_nonneg hp hi (r^2)
  rw [le_div_iff₀' (pow_pos hr 2)]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (sq_nonneg r)) hm
  exact fun z hz => (sq_le_sq₀ hr.le (norm_nonneg _)).mpr (hs z hz)

/-- The two misclassification probabilities obey separate second-moment bounds. -/
theorem risk_bound {μ ν : Measure ℂ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hcd : c ≠ d) (hi : Integrable (fun z => ‖z-c‖^2) μ)
    (hj : Integrable (fun z => ‖z-d‖^2) ν) :
    1 - μ.real (threshold c d) ≤ (∫ z, ‖z-c‖^2 ∂μ) / (‖c-d‖/2)^2 ∧
    ν.real (threshold c d) ≤ (∫ z, ‖z-d‖^2 ∂ν) / (‖c-d‖/2)^2 := by
  have hr : 0 < ‖c-d‖/2 := half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hcd))
  constructor
  · rw [← measureReal_univ_eq_one (μ := μ), ← measureReal_compl (threshold_measurable c d)]
    refine tail hr hi ?_
    intro z hz
    simpa only [Set.mem_compl_iff, threshold, Metric.mem_ball, dist_eq_norm, not_lt] using hz
  · refine tail hr hj ?_
    intro z hz
    have hb : dist z c < ‖c-d‖/2 := Metric.mem_ball.mp hz
    have he := dist_triangle c z d
    rw [dist_comm c z, dist_eq_norm c d, dist_eq_norm z d] at he
    linarith

variable {μ ν : ℕ → Measure ℂ} [∀ n, IsProbabilityMeasure (μ n)]
  [∀ n, IsProbabilityMeasure (ν n)]

/-- The same event classifies two sequences of laws with vanishing second moments. -/
theorem separate (hcd : c ≠ d)
    (hi : ∀ n, Integrable (fun z => ‖z-c‖^2) (μ n))
    (hj : ∀ n, Integrable (fun z => ‖z-d‖^2) (ν n))
    (hμ : Tendsto (fun n => ∫ z, ‖z-c‖^2 ∂μ n) atTop (𝓝 0))
    (hν : Tendsto (fun n => ∫ z, ‖z-d‖^2 ∂ν n) atTop (𝓝 0)) :
    Tendsto (fun n => (μ n).real (threshold c d)) atTop (𝓝 1) ∧
    Tendsto (fun n => (ν n).real (threshold c d)) atTop (𝓝 0) := by
  have h := fun n => risk_bound hcd (hi n) (hj n)
  have hp := hμ.div_const ((‖c-d‖/2)^2)
  have hq := hν.div_const ((‖c-d‖/2)^2)
  rw [zero_div] at hp hq
  constructor
  · have h₁ := (tendsto_const_nhds (x := (1 : ℝ))).sub hp
    rw [sub_zero] at h₁
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h₁ tendsto_const_nhds
      (fun n => sub_le_comm.mp (h n).1) (fun _ => measureReal_le_one)
  · exact squeeze_zero (fun _ => measureReal_nonneg) (fun n => (h n).2) hq

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {A : ℕ → H →L[ℂ] H} {B : ℕ → K →L[ℂ] K}

/-- The two input vectors may vary with the experiment. Upper bounds on the
law's second moments by the squared residuals suffice. -/
theorem of_residual (hcd : c ≠ d) (x : ℕ → H) (y : ℕ → K)
    (hx : Tendsto (fun n => ‖A n (x n) - c • x n‖) atTop (𝓝 0))
    (hy : Tendsto (fun n => ‖B n (y n) - d • y n‖) atTop (𝓝 0))
    (hi : ∀ n, Integrable (fun z => ‖z-c‖^2) (μ n))
    (hj : ∀ n, Integrable (fun z => ‖z-d‖^2) (ν n))
    (hμ : ∀ n, (∫ z, ‖z-c‖^2 ∂μ n) ≤ ‖A n (x n) - c • x n‖^2)
    (hν : ∀ n, (∫ z, ‖z-d‖^2 ∂ν n) ≤ ‖B n (y n) - d • y n‖^2) :
    Tendsto (fun n => (μ n).real (threshold c d)) atTop (𝓝 1) ∧
    Tendsto (fun n => (ν n).real (threshold c d)) atTop (𝓝 0) := by
  refine separate hcd hi hj ?_ ?_
  · refine squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _)) hμ ?_
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using hx.pow 2
  · refine squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _)) hν ?_
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using hy.pow 2

/-- Strong scalar limits give discrimination for each pair of fixed inputs.
Only the two moment identities are used about their spectral laws. -/
theorem of_strong (hcd : c ≠ d)
    (hA : ∀ x, Tendsto (fun n => A n x) atTop (𝓝 (c • x)))
    (hB : ∀ y, Tendsto (fun n => B n y) atTop (𝓝 (d • y)))
    (x : H) (y : K)
    (hi : ∀ n, Integrable (fun z => ‖z-c‖^2) (μ n))
    (hj : ∀ n, Integrable (fun z => ‖z-d‖^2) (ν n))
    (hμ : ∀ n, (∫ z, ‖z-c‖^2 ∂μ n) = ‖A n x - c • x‖^2)
    (hν : ∀ n, (∫ z, ‖z-d‖^2 ∂ν n) = ‖B n y - d • y‖^2) :
    Tendsto (fun n => (μ n).real (threshold c d)) atTop (𝓝 1) ∧
    Tendsto (fun n => (ν n).real (threshold c d)) atTop (𝓝 0) := by
  exact of_residual (A := A) (B := B) hcd (fun _ => x) (fun _ => y)
    (tendsto_iff_norm_sub_tendsto_zero.mp (hA x))
    (tendsto_iff_norm_sub_tendsto_zero.mp (hB y))
    hi hj (fun n => (hμ n).le) (fun n => (hν n).le)

/-- A fixed bounded map has an explicit limiting mismatch on each input. -/
theorem mismatch
    (hA : ∀ x, Tendsto (fun n => A n x) atTop (𝓝 (c • x)))
    (hB : ∀ y, Tendsto (fun n => B n y) atTop (𝓝 (d • y)))
    (T : H →L[ℂ] K) (x : H) :
    Tendsto (fun n => ‖T (A n x) - B n (T x)‖) atTop (𝓝 (‖c-d‖ * ‖T x‖)) := by
  have h := ((T.continuous.tendsto _).comp (hA x)).sub (hB (T x))
  rw [map_smul, ← sub_smul] at h
  simpa only [norm_smul] using h.norm

/-- Even a strongly vanishing intertwining error forces the map to vanish. -/
theorem approx_intertwiner_zero (hcd : c ≠ d)
    (hA : ∀ x, Tendsto (fun n => A n x) atTop (𝓝 (c • x)))
    (hB : ∀ y, Tendsto (fun n => B n y) atTop (𝓝 (d • y)))
    {T : H →L[ℂ] K}
    (hT : ∀ x, Tendsto (fun n => ‖T (A n x) - B n (T x)‖) atTop (𝓝 0)) : T = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  have he := tendsto_nhds_unique (mismatch hA hB T x) (hT x)
  exact norm_eq_zero.mp ((mul_eq_zero.mp he).resolve_left
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hcd)))

theorem intertwiner_zero (hcd : c ≠ d)
    (hA : ∀ x, Tendsto (fun n => A n x) atTop (𝓝 (c • x)))
    (hB : ∀ y, Tendsto (fun n => B n y) atTop (𝓝 (d • y)))
    {T : H →L[ℂ] K} (hT : ∀ n x, T (A n x) = B n (T x)) : T = 0 := by
  apply approx_intertwiner_zero hcd hA hB
  intro x
  simp only [hT, sub_self, norm_zero]
  exact tendsto_const_nhds

theorem no_equiv [Nontrivial H] (hcd : c ≠ d)
    (hA : ∀ x, Tendsto (fun n => A n x) atTop (𝓝 (c • x)))
    (hB : ∀ y, Tendsto (fun n => B n y) atTop (𝓝 (d • y)))
    (T : H ≃L[ℂ] K) : ¬ ∀ n x, T (A n x) = B n (T x) := by
  intro hT
  have ht := intertwiner_zero hcd hA hB (T := T.toContinuousLinearMap) hT
  obtain ⟨x,hx⟩ := exists_ne (0 : H)
  apply hx
  apply T.injective
  rw [map_zero]
  exact DFunLike.congr_fun ht x

#print axioms threshold
#print axioms threshold_measurable
#print axioms risk_bound
#print axioms separate
#print axioms of_residual
#print axioms of_strong
#print axioms mismatch
#print axioms approx_intertwiner_zero
#print axioms intertwiner_zero
#print axioms no_equiv

end ADM.Gowdy.MeanDiscr
