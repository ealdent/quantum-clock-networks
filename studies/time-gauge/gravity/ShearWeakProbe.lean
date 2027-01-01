import ShearSingular
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Bounded sine probes of a single smooth ADM shear -/
noncomputable section
namespace ADM.Quantum.Shear.Weak
open MeasureTheory Filter
open scoped Topology
attribute [local instance] VolumeLaw.cylinders
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 225000

def probe (K : Frequencies) (j : ℕ) (a : ℝ) (z : Q) :=
  Real.sin (a * read K j z)

def slopeProbe (K : Frequencies) (j : ℕ) (a : ℝ) (z : Q) :=
  a * Real.cos (a * read K j z)

variable (K : Frequencies) (j : ℕ) (a : ℝ)

theorem probe_measurable : Measurable (probe K j a) :=
  Real.continuous_sin.measurable.comp (measurable_const.mul (measurable_read K j))

theorem slope_measurable : Measurable (slopeProbe K j a) :=
  measurable_const.mul (Real.continuous_cos.measurable.comp
    (measurable_const.mul (measurable_read K j)))

theorem probe_bound (z : Q) : ‖probe K j a z‖ ≤ 1 := by
  rw [Real.norm_eq_abs]
  exact Real.abs_sin_le_one _

theorem slope_bound (z : Q) : ‖slopeProbe K j a z‖ ≤ |a| := by
  rw [slopeProbe,Real.norm_eq_abs,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

theorem probe_derivative (z : Q) (s : ℝ) :
    HasDerivAt (fun t => probe K j a (pull (sparse K) t z))
      (slopeProbe K j a (pull (sparse K) s z)) s := by
  simp only [probe,slopeProbe,read_shift]
  convert (((hasDerivAt_id' s).const_add (read K j z)).const_mul a).sin using 1
  ring

theorem probe_derivative_zero (z : Q) :
    HasDerivAt (fun t => probe K j a (pull (sparse K) t z)) (slopeProbe K j a z) 0 := by
  simpa only [pull_zero] using probe_derivative K j a z 0

variable (μ : Measure Q) [IsProbabilityMeasure μ]

def power (μ : Measure Q) (K : Frequencies) (j : ℕ) (a : ℝ) :=
  ∫ z, (probe K j a z)^2 ∂μ

def signal (μ : Measure Q) (K : Frequencies) (j : ℕ) (a : ℝ) :=
  ∫ z, slopeProbe K j a z ∂μ

omit [IsProbabilityMeasure μ] in
theorem power_nonneg : 0 ≤ power μ K j a :=
  integral_nonneg fun _ => sq_nonneg _

/-- The derivative also exists for the actual expectation of the pulled probe. -/
theorem signal_derivative :
    HasDerivAt (fun t => ∫ z, probe K j a (pull (sparse K) t z) ∂μ)
      (signal μ K j a) 0 := by
  have e (s : ℝ) : Measurable (fun z => probe K j a (pull (sparse K) s z)) :=
    (probe_measurable K j a).comp (measurable_pull _ _)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (x₀ := (0:ℝ)) (F := fun s z => probe K j a (pull (sparse K) s z))
    (F' := fun s z => slopeProbe K j a (pull (sparse K) s z))
    (bound := fun _ => |a|) zero_lt_one
    (Eventually.of_forall fun s => (e s).aestronglyMeasurable)
    ((integrable_const (1:ℝ)).mono' (e 0).aestronglyMeasurable
      (Eventually.of_forall fun z => probe_bound K j a _))
    ((slope_measurable K j a).comp (measurable_pull _ _)).aestronglyMeasurable
    (Eventually.of_forall fun z _ _ => slope_bound K j a _)
    (integrable_const _) (Eventually.of_forall fun z s _ => probe_derivative K j a z s)
  simpa only [signal,pull_zero] using h.2

def Typical (μ : Measure Q) (K : Frequencies) :=
  ∀ᵐ z ∂μ, Tendsto (fun j => read K j z) atTop (𝓝 0)

theorem exists_typical : ∃ K, Typical μ K := diagonal μ

namespace Typical
variable {K : Frequencies} {μ : Measure Q} [IsProbabilityMeasure μ] (h : Typical μ K)
include h

theorem power_limit (a : ℝ) : Tendsto (fun j => power μ K j a) atTop (𝓝 0) := by
  have h0 : (∫ _ : Q, (0:ℝ) ∂μ) = 0 := integral_zero _ _
  rw [← h0]
  apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
  · exact fun i => ((probe_measurable K i a).pow_const 2).aestronglyMeasurable
  · exact integrable_const _
  · intro i
    apply Eventually.of_forall
    intro z
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (probe_bound K i a z)
  · filter_upwards [h] with z hz
    simpa only [mul_zero,Real.sin_zero,zero_pow (by decide : (2:ℕ) ≠ 0),probe]
      using ((Real.continuous_sin.tendsto _).comp (hz.const_mul a)).pow 2

theorem signal_limit (a : ℝ) : Tendsto (fun j => signal μ K j a) atTop (𝓝 a) := by
  have he : Tendsto (fun j => signal μ K j a) atTop (𝓝 (∫ _ : Q, a ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => |a|)
    · exact fun i => (slope_measurable K i a).aestronglyMeasurable
    · exact integrable_const _
    · exact fun i => Eventually.of_forall (slope_bound K i a)
    · filter_upwards [h] with z hz
      simpa only [mul_zero,Real.cos_zero,mul_one,slopeProbe] using
        ((Real.continuous_cos.tendsto _).comp (hz.const_mul a)).const_mul a
  simpa only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] using he

/-- A fixed shear violates every candidate constant in the weak estimate. -/
theorem exceeds (C : ℝ) {a : ℝ} (ha : a ≠ 0) :
    ∀ᶠ j in atTop, C * power μ K j a < (signal μ K j a)^2 :=
  ((h.power_limit a).const_mul C).eventually_lt ((h.signal_limit a).pow 2)
    (by rw [mul_zero]; exact sq_pos_of_ne_zero ha)

/-- Uniform error threshold for a bounded generator norm. -/
theorem margin (B : ℝ) {a ε : ℝ} (he : ε < |a|) :
    ∀ᶠ j in atTop, ε + 2*B*Real.sqrt (power μ K j a) < |signal μ K j a| :=
  (((h.power_limit a).sqrt.const_mul (2*B)).const_add ε).eventually_lt
    (h.signal_limit a).abs (by rwa [Real.sqrt_zero,mul_zero,add_zero])

end Typical

theorem no_estimate : ∃ K, ∀ C : ℝ, ∀ a : ℝ, a ≠ 0 →
    ¬ ∀ j, (signal μ K j a)^2 ≤ C * power μ K j a := by
  obtain ⟨K,h⟩ := exists_typical μ
  refine ⟨K,fun C _ ha hc => ?_⟩
  obtain ⟨j,hj⟩ := (h.exceeds C ha).exists
  exact hj.not_ge (hc j)

#print axioms probe_derivative_zero
#print axioms signal_derivative
#print axioms Typical.power_limit
#print axioms Typical.signal_limit
#print axioms Typical.exceeds
#print axioms Typical.margin
#print axioms no_estimate
end ADM.Quantum.Shear.Weak
