import GowdyProbeSeries
import GowdyProbeInverse

/-! # Finite-sample error probability on the physical joint experiment -/
noncomputable section
namespace ADM.Gowdy.Operator.Probe
open MeasureTheory Weyl Physical Renorm Product Filter UV Spectrum
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2048
open ProbabilityTheory Calibration
open scoped ENNReal


/-- Finite sample noise and the deterministic modeling remainder are
kept separate. The latter is finite by the integrated counterterm estimate. -/
def spread (R : ℕ → ℕ) (n : ℕ) := ∑ i ∈ Finset.range (3*n), 1/Real.sqrt (R i)
def remainder (s a t : ℝ) := ∑' i, |target s a t i - model a t i|

variable {s a t : ℝ} {hs : 0 < s} {ha : 0 < a} {ht : 0 < t}

theorem combined (hs : 0 < s) (ha : 0 < a) (ht : 0 < t)
    (f : ℕ → ℝ) (n : ℕ) :
    discrepancy f (model a t) n ≤ remainder s a t + discrepancy f (target s a t) n := by
  rw [add_comm]
  have h : Summable (fun i => |target s a t i - model a t i|) :=
    (show Summable _ from fits hs ha ht).abs
  refine (Finset.sum_le_sum (s := Finset.range (3*n))
    (fun i _ => abs_sub_le (f i) (target s a t i) (model a t i))).trans ?_
  rw [Finset.sum_add_distrib]
  exact add_le_add le_rfl (h.sum_le_tsum _ (fun _ _ => abs_nonneg _))

theorem measurable_failure (R : ℕ → ℕ) (n : ℕ) (d : ℕ → ℕ → ℝ)
    (u : ℝ) (p : ℝ × ℝ) :
    MeasurableSet {x : Data | u < dist (endpoints R n (shifted d x)) p} := by
  simp only [offset_free]
  exact measurableSet_lt measurable_const ((measurable_endpoints R n).dist measurable_const)

namespace Trials

variable {μ : Measure Data} [IsProbabilityMeasure μ] (e : Trials hs ha ht μ)
include e

theorem sum_risk (R : ℕ → ℕ) (n : ℕ) (hr : ∀ i < 3*n, 0 < R i)
    {u : ℝ} (hu : 0 < u) :
    μ.real {x | u ≤ discrepancy (readings R x) (target s a t) n} ≤
      scale s a t * spread R n / u := by
  let H := deviation s a t R
  have hi (i : ℕ) (_hi : i ∈ Finset.range (3*n)) : Integrable (H i) μ :=
    (e.deviation_lp R i).integrable (by norm_num)
  have hp : 0 ≤ᵐ[μ] fun x => ∑ i ∈ Finset.range (3*n), H i x :=
    Eventually.of_forall fun x => Finset.sum_nonneg fun i _ => deviation_nonneg _ _ _ _ i x
  have h := mul_meas_ge_le_integral_of_nonneg hp (integrable_finset_sum _ hi) u
  rw [integral_finset_sum _ hi] at h
  rw [le_div_iff₀' hu,spread,Finset.mul_sum]
  exact h.trans (Finset.sum_le_sum fun i hi => e.mean_error R i (hr i (Finset.mem_range.mp hi)))

/-- A bound for an actual event involving both inferred endpoints. The
radius and risk can depend on the true parameters. The estimator cannot. -/
theorem endpoint_risk (hne : t ≠ a) (R : ℕ → ℕ) (d : ℕ → ℕ → ℝ)
    {n : ℕ} (hn : 0 < n) (hr : ∀ i < 3*n, 0 < R i)
    (hT : 0 < triple harmonicSum n) {u : ℝ} (hu : 0 < u)
    (hc : reciprocalRadius (remainder s a t + u) n ≤ |1/a-1/t|/2) :
    μ.real {x | radius a t (remainder s a t + u) n <
      dist (endpoints R n (shifted d x)) (a,t)} ≤ scale s a t * spread R n / u := by
  refine (measureReal_mono ?_).trans (e.sum_risk R n hr hu)
  intro x hx
  change u ≤ discrepancy (readings R x) (target s a t) n
  by_contra! h
  have hb := (combined hs ha ht (readings R x) n).trans (add_le_add le_rfl h.le)
  apply (not_lt.mpr (reconstruction_error ha ht hne hn hT hb hc))
  simp only [Set.mem_setOf_eq,offset_free] at hx
  exact hx

end Trials

/-- Uniform n² shots per arm for frequencies 1 through 3n. -/
def uniform (n : ℕ) (_ : ℕ) := n^2

theorem uniform_spread {n : ℕ} (hn : 0 < n) : spread (uniform n) n = 3 := by
  unfold spread uniform
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  push_cast
  rw [Real.sqrt_sq (by positivity)]
  field_simp

namespace Trials

variable {μ : Measure Data} [IsProbabilityMeasure μ] (e : Trials hs ha ht μ)
include e

theorem uniform_risk (hne : t ≠ a) (d : ℕ → ℕ → ℝ)
    {n : ℕ} (hn : 0 < n) (hT : 0 < triple harmonicSum n) {u : ℝ} (hu : 0 < u)
    (hc : reciprocalRadius (remainder s a t + u) n ≤ |1/a-1/t|/2) :
    μ.real {x | radius a t (remainder s a t + u) n <
      dist (endpoints (uniform n) n (shifted d x)) (a,t)} ≤ (scale s a t * 3) / u := by
  have h := e.endpoint_risk hne (uniform n) d hn
    (fun _ _ => pow_pos hn 2) hT hu hc
  rwa [uniform_spread hn] at h

theorem finite_accuracy (hne : t ≠ a) {ε δ : ℝ} (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ n in atTop, ∀ d : ℕ → ℕ → ℝ,
      μ.real {x | ε < dist (endpoints (uniform n) n (shifted d x)) (a,t)} ≤ δ := by
  let u := (scale s a t * 3) / δ + 1
  have hs' : 0 ≤ scale s a t := Real.sqrt_nonneg _
  have hu : 0 < u := by unfold u; positivity
  have hu' : scale s a t * 3 / u ≤ δ := by
    rw [div_le_iff₀ hu]
    unfold u
    field_simp
    linarith
  have hc : 0 < |1/a-1/t|/2 := half_pos (abs_pos.mpr (separated hne))
  filter_upwards [eventually_gt_atTop 0,triple_diverges.eventually (eventually_gt_atTop 0),
    (reciprocalRadius_limit (remainder s a t + u)).eventually (gt_mem_nhds hc),
    (radius_limit a t (remainder s a t + u)).eventually (gt_mem_nhds he)]
    with n hn hT hq hR
  intro d
  exact (measureReal_mono (fun _ hx => lt_trans hR hx)).trans
    ((e.uniform_risk hne d hn hT hu hq.le).trans hu')

end Trials

#print axioms Trials.sum_risk
#print axioms Trials.endpoint_risk
#print axioms Trials.uniform_risk
#print axioms Trials.finite_accuracy
end ADM.Gowdy.Operator.Probe
