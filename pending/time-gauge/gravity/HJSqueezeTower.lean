import HJSqueezeLaw
import Mathlib.Analysis.PSeries

/-! # Equivalence of the comoving laws on the one-dimensional tower

There is one centered Gaussian coordinate per frequency k = n+1.
For each real T the variance is 1+(T/k)^2. The infinite product
has a likelihood bounded below by a strictly positive constant
relative to the standard iid law. It has exactly the same null events.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
namespace ADM.Quantum.HJ.Sample.Squeeze
set_option maxHeartbeats 620000

/-- Standard deviation in the normalized comoving coordinate. -/
def ratio (T : ℝ) (n : ℕ) := Real.sqrt (1 + (T/((n:ℝ)+1))^2)

theorem ratio_sq (T : ℝ) (n : ℕ) : ratio T n ^ 2 = 1 + (T/((n:ℝ)+1))^2 :=
  Real.sq_sqrt (by positivity)

theorem ratio_ge_one (T : ℝ) (n : ℕ) : 1 ≤ ratio T n :=
  Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))

/-- A bound on log of each normalizing factor, without taking a log. -/
theorem ratio_bound (T : ℝ) (n : ℕ) :
    ratio T n ≤ Real.exp ((T/((n:ℝ)+1))^2 / 2) := by
  rw [ratio, Real.sqrt_le_iff]
  refine ⟨(Real.exp_pos _).le, ?_⟩
  rw [sq (Real.exp _), ← Real.exp_add, add_halves, add_comm (1:ℝ)]
  exact Real.add_one_le_exp _

theorem summable_excess (T : ℝ) :
    Summable (fun n : ℕ => (T/((n:ℝ)+1))^2 / 2) := by
  have h := (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
  have h' := ((summable_nat_add_iff 1).mpr h).mul_left (T^2 / 2)
  refine h'.congr fun n => ?_
  push_cast
  rw [div_pow]
  ring

theorem normalizer_bound (T : ℝ) :
    normalizer (ratio T) ≤ ENNReal.ofReal (Real.exp (∑' n : ℕ, (T/((n:ℝ)+1))^2 / 2)) := by
  refine iSup_le fun s => ?_
  rw [prefixMass, ← ENNReal.ofReal_prod_of_nonneg (fun i _ => zero_le_one.trans (ratio_ge_one T i))]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans (Finset.prod_le_prod (fun i _ => zero_le_one.trans (ratio_ge_one T i))
    (fun i _ => ratio_bound T i)) ?_
  rw [← Real.exp_sum]
  exact Real.exp_le_exp.mpr ((summable_excess T).sum_le_tsum s (fun _ _ => by positivity))

theorem normalizer_finite (T : ℝ) : normalizer (ratio T) ≠ ∞ :=
  (lt_of_le_of_lt (normalizer_bound T) ENNReal.ofReal_lt_top).ne

theorem uniform_domination (T : ℝ) :
    0 < (normalizer (ratio T))⁻¹ ∧
    ∀ E : Set (ℕ → ℝ), (normalizer (ratio T))⁻¹ * noise E ≤ law (ratio T) E := by
  refine ⟨ENNReal.inv_pos.mpr (normalizer_finite T), fun E => ?_⟩
  exact (dominated (ratio_ge_one T) (normalizer_finite T)) E

theorem tower_density (T : ℝ) : law (ratio T) = noise.withDensity (likelihood (ratio T)) :=
  law_density (ratio_ge_one T) (normalizer_finite T)

theorem tower_equivalent (T : ℝ) : law (ratio T) ≪ noise ∧ noise ≪ law (ratio T) :=
  equivalent (ratio_ge_one T) (normalizer_finite T)

theorem tower_ac (T U : ℝ) : law (ratio T) ≪ law (ratio U) :=
  (tower_equivalent T).1.trans (tower_equivalent U).2

theorem same_null_events (T U : ℝ) (E : Set (ℕ → ℝ)) :
    law (ratio T) E = 0 ↔ law (ratio U) E = 0 :=
  ⟨fun h => tower_ac U T h, fun h => tower_ac T U h⟩

theorem not_singular (T U : ℝ) : ¬ law (ratio T) ⟂ₘ law (ratio U) := by
  rintro ⟨E, hE, hT, hU⟩
  have h := measure_add_measure_compl (μ := law (ratio U)) hE
  rw [tower_ac U T hT, hU, zero_add, measure_univ] at h
  exact zero_ne_one h

/-- No statistic of a single complete sequence can almost surely
return two different readings at the two parameters. -/
theorem no_perfect_clock {β : Type*} (T U : ℝ) (read : (ℕ → ℝ) → β) {b b' : β}
    (ht : ∀ᵐ x ∂law (ratio T), read x = b) (hu : ∀ᵐ x ∂law (ratio U), read x = b') :
    b = b' := by
  have h : ∀ᵐ x ∂law (ratio T), read x = b' := (tower_ac T U).ae_le hu
  obtain ⟨_, e, e'⟩ := (ht.and h).exists
  exact e.symm.trans e'

#print axioms ratio_sq
#print axioms ratio_bound
#print axioms summable_excess
#print axioms normalizer_bound
#print axioms uniform_domination
#print axioms tower_density
#print axioms tower_equivalent
#print axioms tower_ac
#print axioms same_null_events
#print axioms not_singular
#print axioms no_perfect_clock
end ADM.Quantum.HJ.Sample.Squeeze
