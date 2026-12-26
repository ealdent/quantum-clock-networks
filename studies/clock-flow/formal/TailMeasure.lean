import ClockFlow.MutedPair

/-! Integrate the two-polynomial experiment against the spectral
measure of a normalized excited vector. No regularity of the measure. -/
noncomputable section
namespace ClockFlow.Sustained
open Real Filter Topology Finset Distance MeasureTheory

abbrev Band := Set.Icc (-1:ℝ) 1

theorem band (x : Band) : |(x:ℝ)| ≤ 1 := abs_le.mpr x.property

theorem trial_cont (k : ℕ) (u : ℝ) (n : ℕ) :
    Continuous (fun x : Band => trial k u n x ^2) :=
  (((mute_cont _).comp continuous_subtype_val).add
    (continuous_const.mul ((mute_cont _).comp continuous_subtype_val))).pow 2

theorem trial_bound (k : ℕ) (u : ℝ) (n : ℕ) (x : Band) :
    |trial k u n x ^2| ≤ (2+|u| * 2)^2 := by
  rw [abs_pow]
  apply pow_le_pow_left₀ (abs_nonneg _)
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  exact add_le_add (mute_bound (band x) _) (mul_le_mul_of_nonneg_left
    (mute_bound (band x) _) (abs_nonneg _))

variable (μ : Measure Band) [IsProbabilityMeasure μ]

def interior (k : ℕ) := ∫ x : Band, moment k x ∂μ
def score (k : ℕ) (u : ℝ) (n : ℕ) := ∫ x : Band, trial k u n x ^2 ∂μ

theorem int_moment (k : ℕ) : Integrable (fun x : Band => moment k x) μ := by
  have q : MeasurableSet {x : Band | |(x:ℝ)| < 1} :=
    measurableSet_lt (by fun_prop) (by fun_prop)
  exact ((wave_cont k).comp continuous_subtype_val).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _) |>.indicator q

theorem int_trial (k : ℕ) (u : ℝ) (n : ℕ) :
    Integrable (fun x : Band => trial k u n x ^2) μ :=
  (trial_cont k u n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem avg_score (k : ℕ) (u : ℝ) (n : ℕ) : avg (score μ k u) n =
    ∫ x : Band, avg (fun j => trial k u j x ^2) n ∂μ := by
  simp only [avg,score,integral_div]
  rw [integral_finset_sum _ (fun j _ => int_trial μ k u j)]

theorem cost_limit (k : ℕ) (u : ℝ) :
    Tendsto (avg (score μ k u)) atTop
      (𝓝 ((interior μ 0+2*u*interior μ k+u^2*interior μ 0)/2)) := by
  let f := fun n (x : Band) => avg (fun j => trial k u j x ^2) n
  let g := fun x : Band => (moment 0 x+2*u*moment k x+u^2*moment 0 x)/2
  have c (n : ℕ) : Continuous (f n) := by
    unfold f avg
    exact (continuous_finset_sum _ (fun j _ => trial_cont k u j)).div_const _
  have t : Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ => (2+|u| * 2)^2)
      (fun n => (c n).aestronglyMeasurable) (integrable_const _)
      (fun n => .of_forall fun x => by
        rw [Real.norm_eq_abs]
        exact avg_bound (sq_nonneg _) (fun j => trial_bound k u j x) n)
      (.of_forall fun x => trial_limit (band x) k u)
  have h := int_moment μ 0
  have j := (int_moment μ k).const_mul (2*u)
  have l := h.const_mul (u^2)
  have hj : Integrable (fun x : Band => moment 0 x + 2*u*moment k x) μ := h.add j
  unfold g at t
  rw [integral_div,integral_add hj l,integral_add h j,integral_const_mul,
    integral_const_mul] at t
  rw [show avg (score μ k u) = _ from funext (avg_score μ k u)]
  exact t

theorem total_bound : interior μ 0 ≤ 1 := by
  apply (integral_mono (int_moment μ 0) (integrable_const (1:ℝ)) ?_).trans_eq
  · simp
  intro x
  simp [moment,wave]
  split <;> norm_num

end ClockFlow.Sustained
