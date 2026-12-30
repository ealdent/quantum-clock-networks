import ModularTime.MismatchFilter

noncomputable section
namespace ModularTime.Alarm
open MeasureTheory Set Real Filter
open scoped Topology


def echo (μ : Measure ℝ) (t : ℝ) := ∫ x, cos (x*t) ∂μ
def payoff (μ : Measure ℝ) (t : ℝ) := 2*(μ.real univ - echo μ t)

structure Challenge (a : ℝ) where
  delay : ℕ → ℝ
  atLeast : ∀ j, a ≤ delay j
  w : ℕ → ℝ
  pos : ∀ j, 0 < w j
  total : Summable w

namespace Challenge
variable {a : ℝ} (D : Challenge a)
def sum := ∑' j, D.w j
def value (x : ℝ) := ∑' j, D.w j * cos (x*D.delay j)

theorem total_pos : 0 < D.sum :=
  (D.pos 0).trans_le (D.total.le_tsum 0 (fun j _ => (D.pos j).le))

theorem coefficient (x : ℝ) (j : ℕ) : ‖D.w j*cos (x*D.delay j)‖ ≤ D.w j := by
  rw [norm_mul,Real.norm_of_nonneg (D.pos j).le,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (D.pos j).le (abs_cos_le_one _)

theorem bounded (x : ℝ) : ‖D.value x‖ ≤ D.sum := by
  have h : Summable fun j => D.w j * cos (x*D.delay j) :=
    D.total.of_norm_bounded (D.coefficient x)
  exact (norm_tsum_le_tsum_norm h.norm).trans (h.norm.tsum_le_tsum (D.coefficient x) D.total)

variable (μ : Measure ℝ) [IsFiniteMeasure μ]

theorem ok : Integrable D.value μ := by
  have f : Measurable D.value := by
    let f (n : ℕ) (x : ℝ) := ∑ j ∈ Finset.range n, D.w j*cos (x*D.delay j)
    refine measurable_of_tendsto_metrizable (f := f)
      (fun n => Continuous.measurable (by unfold f; fun_prop)) (tendsto_pi_nhds.mpr fun x => ?_)
    have s : Summable fun j => D.w j * cos (x*D.delay j) :=
      D.total.of_norm_bounded (D.coefficient x)
    exact s.hasSum.tendsto_sum_nat
  exact Integrable.of_bound f.aestronglyMeasurable D.sum (Eventually.of_forall D.bounded)

theorem avg : HasSum (fun j => D.w j * echo μ (D.delay j)) (∫ x, D.value x ∂μ) := by
  let F : ℕ → ℝ → ℝ := fun j x => D.w j * cos (x * D.delay j)
  have z (j : ℕ) : Integrable (F j) μ :=
    (SpectrumTest.integrable_cos μ (D.delay j)).const_mul _
  have r : Summable fun j => ∫ x, ‖F j x‖ ∂μ := by
    refine (D.total.mul_left (μ.real univ)).of_norm_bounded (fun j => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have b := integral_mono (z j).norm (integrable_const (D.w j))
      (show (fun x => ‖F j x‖) ≤ (fun _ => D.w j) from fun x => D.coefficient x j)
    simpa only [integral_const,smul_eq_mul] using b
  simpa only [F,integral_const_mul,echo,value] using hasSum_integral_of_summable_integral_norm z r

variable {c : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]

theorem lower (h : ∀ᵐ x ∂μ, D.sum*c ≤ D.value x) :
    D.sum * (μ.real univ * c) ≤ ∑' j, D.w j * echo μ (D.delay j) := by
  rw [(D.avg μ).tsum_eq]
  have u := integral_mono_ae (integrable_const (D.sum*c)) (D.ok μ) h
  rw [integral_const, smul_eq_mul] at u
  linarith

theorem hit (h : ∀ᵐ x ∂μ, D.sum*c ≤ D.value x) :
    ∃ j, μ.real univ * c ≤ echo μ (D.delay j) := by
  by_contra! hb
  have v (j : ℕ) := mul_lt_mul_of_pos_left (hb j) (D.pos j)
  have u := Summable.tsum_lt_tsum (fun j => (v j).le) (v 0) (D.avg μ).summable
    (D.total.mul_right (μ.real univ*c))
  rw [D.total.tsum_mul_right] at u
  exact (not_lt.mpr (D.lower h)) u

theorem tight (h : ∀ᵐ x ∂μ, D.sum*c ≤ D.value x)
    (v : ∀ j, echo μ (D.delay j) ≤ μ.real univ * c) :
    (∀ j, echo μ (D.delay j) = μ.real univ * c) ∧
    ∀ᵐ x ∂μ, D.value x = D.sum*c := by
  have lo (j : ℕ) := mul_le_mul_of_nonneg_left (v j) (D.pos j).le
  have eq (j : ℕ) : echo μ (D.delay j) = μ.real univ * c := by
    apply (v j).eq_or_lt.resolve_right
    intro less
    have u := Summable.tsum_lt_tsum lo (mul_lt_mul_of_pos_left less (D.pos j))
      (D.avg μ).summable (D.total.mul_right (μ.real univ*c))
    rw [D.total.tsum_mul_right] at u
    exact (not_lt.mpr (D.lower h)) u
  refine ⟨eq,?_⟩
  have d := (D.avg μ).tsum_eq
  simp_rw [eq] at d
  rw [D.total.tsum_mul_right] at d
  have z : (∫ x, D.value x - D.sum*c ∂μ) = 0 := by
    rw [integral_sub (D.ok μ) (integrable_const _),integral_const,smul_eq_mul,← d,sum]
    ring
  have hh := (integral_eq_zero_iff_of_nonneg_ae
    (f := fun x => D.value x - D.sum*c) (h.mono fun _ u => sub_nonneg.mpr u)
    ((D.ok μ).sub (integrable_const _))).mp z
  exact hh.mono fun _ u => sub_eq_zero.mp u

end Challenge

end ModularTime.Alarm

