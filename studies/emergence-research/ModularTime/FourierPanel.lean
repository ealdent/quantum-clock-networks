import ModularTime.Panel
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! A stationary positive kernel. The alternative spectral measure
can be continuous or singular. No moment hypotheses are needed. -/
namespace ModularTime.Comparison
open Real Set Finset MeasureTheory Returns Unwrap Dates
open scoped ComplexConjugate
noncomputable section
variable {d n : ℕ} {J K : Type*}

open Filter
variable [Fintype J]
variable (μ : Measure ℝ) [IsFiniteMeasure μ] (S : J → ℝ)

def beat (S : J → ℝ) (x : ℝ) (i j : J) :=
  turn (x*S i) * conj (turn (x*S j))

def kernel (μ : Measure ℝ) (S : J → ℝ) (i j : J) :=
  ∫ x, beat S x i j ∂μ

def table (μ : Measure ℝ) (S : J → ℝ) (b : ℂ) (i j : J) := kernel μ S i j - b

omit [Fintype J] in
theorem beat_ok (i j : J) : Integrable (fun x => beat S x i j) μ := by
  have c : Continuous (fun x => beat S x i j) := by unfold beat turn phase; fun_prop
  refine Integrable.of_bound c.aestronglyMeasurable 1 (Eventually.of_forall fun x => ?_)
  simp [beat,turn,modulus]

omit [Fintype J] in
theorem difference (x : ℝ) (i j : J) : beat S x i j = turn (x*(S i-S j)) := by
  simp only [beat,turn,← phase_neg,← phase_add]
  congr 1
  ring

theorem check (a : J → ℂ) (x : ℝ) : quad (beat S x) a = (↑(‖wave x S a‖^2) : ℂ) := by
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,wave,map_sum,sum_mul]
  unfold quad
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  rw [map_mul,beat]
  ring

theorem identity (a : J → ℂ) : quad (kernel μ S) a = ↑(∫ x, ‖wave x S a‖^2 ∂μ) := by
  rw [← integral_complex_ofReal]
  simp_rw [← check]
  unfold quad kernel
  have h (i j : J) : Integrable (fun x => a i * conj (a j) * beat S x i j) μ :=
    (beat_ok μ S i j).const_mul _
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ fun j _ => h i j)]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum _ (fun j _ => h i j)]
  exact sum_congr rfl fun j _ => (integral_const_mul _ _).symm

theorem silent (a : J → ℂ) : quad (kernel μ S) a = 0 ↔
    ∀ x ∈ μ.support, wave x S a = 0 := by
  have c : Continuous (fun x => wave x S a) := by unfold wave turn phase;fun_prop
  have h : Integrable (fun x => ‖wave x S a‖^2) μ := by
    refine Integrable.of_bound (c.norm.pow 2).aestronglyMeasurable ((∑ i, ‖a i‖)^2)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    apply pow_le_pow_left₀ (norm_nonneg _)
    refine (norm_sum_le _ _).trans ?_
    simp [turn,modulus]
  rw [identity,Complex.ofReal_eq_zero,
    integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) h]
  have z (x : ℝ) : ‖wave x S a‖^2 = 0 ↔ wave x S a = 0 := by simp
  constructor
  · intro e
    have m : {x | wave x S a = 0} ∈ ae μ :=
      e.mono (fun x b => (z x).mp b)
    exact fun _ hx => Measure.support_subset_of_isClosed (isClosed_eq c continuous_const) m hx
  intro v
  filter_upwards [Measure.support_mem_ae (μ := μ)] with x hx
  exact (z x).mpr (v x hx)

end
end ModularTime.Comparison
