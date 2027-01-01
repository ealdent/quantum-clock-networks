import TorusCanonicalConditionalBase

/-! # A retained flag and a displayed bin in a single, possibly correlated readout -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Quotient
open Filter Set MeasureTheory
open scoped Classical Topology InnerProductSpace ENNReal
open ADM.Gowdy.History (Dynamics Kin tests)
open AntiWick.Infinite (End neutral)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window continuum)
open Pair.Sample (IsPOVM ev)
open Pair.History (Experiment result valid_result record regular_flow uniform_prob
  uniform_window Concentrates BinLaw miss averaged observable_inner)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1400000

variable {s c a h ε : ℝ} {u : Atlas s c} (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
  (w : Window u a) {n : ℝ → ℕ}

variable {v : ℝ → ↥neutral} {E : (h : ℝ) → Fin (n h) → End}
  {d : (h : ℝ) → Fin (n h) → ℝ} {μ : Measure ℝ}
  {keep : (h : ℝ) → Fin (n h) → Prop} {g : ℝ → ℝ} {B : Set ℝ}

open Pair.History (mismatch_meas)

/-- The extra error from reporting a bin instead of using the (unobserved) scale
bin is bounded by the probability of misclassification. No independence is needed. -/
private theorem kernel_error {Q : Experiment} (H : Q.Valid) (K : Fin Q.n → Prop)
    (B : Set ℝ) (t : ℝ) :
    |(∑ i ∈ (Finset.univ.filter (fun i => Q.out i ∈ B)).filter K, Q.p t i) -
        B.indicator (fun r => ∑ i ∈ Finset.univ.filter K, Q.p r i) t| ≤
      Q.likelihood (Pair.History.mismatch B) t := by
  rw [Finset.filter_filter,Finset.sum_filter]
  by_cases ht : t ∈ B
  · rw [Set.indicator_of_mem ht,Finset.sum_filter,← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro i _
    by_cases hi : Q.out i ∈ B <;> by_cases hk : K i <;>
      simp [Experiment.sectionAt,Pair.History.mismatch,ht,hi,hk,abs_of_nonneg (H.nonneg t i),H.nonneg t i]
  rw [Set.indicator_of_notMem ht,sub_zero]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  by_cases hi : Q.out i ∈ B <;> by_cases hk : K i <;>
    simp [Experiment.sectionAt,Pair.History.mismatch,ht,hi,hk,abs_of_nonneg (H.nonneg t i),H.nonneg t i]

theorem selected_error [IsFiniteMeasure μ] (he : IsPOVM (E h)) (hv : ‖v h‖ = 1)
    (d : (h : ℝ) → Fin (n h) → ℝ) (keep : (h : ℝ) → Fin (n h) → Prop)
    (hb : MeasurableSet B) :
    |selected β ρ w v E μ h ((outputs d B h).filter (keep h)) -
        ∫ t in B, ev (clockU (atPlanck β h) ρ w t (v h))
          (∑ i ∈ Finset.univ.filter (keep h), E h i) ∂μ| ≤
      ((trial β ρ w v E d h).joint μ).real (Pair.History.mismatch B) := by
  let Q := trial β ρ w v E d h
  have H : Q.Valid := trial_valid β ρ w v E d he hv
  have hsum (S : Finset (Fin (n h))) :
      Integrable (fun t => ∑ i ∈ S, ev (clockU (atPlanck β h) ρ w t (v h)) (E h i)) μ := by
    refine integrable_finset_sum _ fun i _ => ?_
    have hh := H.integrable (μ:=μ) i
    simp only [Q,trial,result,read_history] at hh
    exact hh
  rw [selected_integral β ρ w v E he hv,H.joint_real (mismatch_meas hb)]
  simp_rw [map_sum]
  rw [← integral_indicator hb,← integral_sub (hsum _) ((hsum _).indicator hb),← Real.norm_eq_abs]
  have hmi : Integrable (Q.likelihood (Pair.History.mismatch B)) μ := by
    refine (integrable_const (1:ℝ)).mono'
      (H.measurable (mismatch_meas hb)).aestronglyMeasurable ?_
    refine ae_of_all _ fun t => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (H.likelihood_range _ t).1]
    exact (H.likelihood_range _ t).2
  refine norm_integral_le_of_norm_le hmi (ae_of_all _ fun t => ?_)
  rw [Real.norm_eq_abs]
  have hk := kernel_error H (keep h) B t
  simp only [Q,trial,result,read_history] at hk
  simpa only [outputs,Q,trial,result,read_history] using hk

/-- Integrate the marginal flag over the actual scale bin. The hypothesis
already supplies the required pointwise limit, with no extra regularity on g. -/
theorem true_flag_limit [IsFiniteMeasure μ] (he : ∀ h > 0, IsPOVM (E h))
    (hv : ∀ h > 0, ‖v h‖ = 1) (hk : TracksFlag β ρ w v E keep g)
    (hm : ∀ᵐ t ∂μ, |t| ≤ a) (B : Set ℝ) :
    Tendsto (fun h => ∫ t in B, ev (clockU (atPlanck β h) ρ w t (v h))
      (∑ i ∈ Finset.univ.filter (keep h), E h i) ∂μ)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ t in B, g t ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
    ?_ ?_ (integrable_const 1) ?_
  · filter_upwards [self_mem_nhdsWithin] with h hh
    have H := trial_valid β ρ w v E (outcomeCode (n:=n)) (he h hh) (hv h hh)
    simp_rw [map_sum]
    refine (Finset.measurable_sum _ fun i _ => ?_).aestronglyMeasurable
    have hi := H.meas i
    simp only [trial,result,read_history] at hi
    exact hi
  · filter_upwards [self_mem_nhdsWithin] with h hh
    have H := trial_valid β ρ w v E (outcomeCode (n:=n)) (he h hh) (hv h hh)
    refine ae_of_all _ fun t => ?_
    rw [map_sum,Real.norm_eq_abs]
    have hp (i) := H.nonneg t i
    have ht := H.total t
    simp only [trial,result,read_history] at hp ht
    rw [abs_of_nonneg (Finset.sum_nonneg (fun i _ => hp i))]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hp i)).trans_eq ht
  filter_upwards [ae_restrict_of_ae hm] with t ht
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hk ε hε] with h hh
  rw [Real.dist_eq]
  exact hh ⟨t,ht⟩

#print axioms selected_error
#print axioms true_flag_limit

end ADM.Quantum.Osgood.Quadratic.Canonical.Quotient
