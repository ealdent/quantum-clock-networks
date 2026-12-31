import TorusCanonicalQuotientBase

/-! # From one-copy calibration to a joint distribution of scale and display -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Quotient
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ENNReal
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

/-- The convergence argument allows every scale prior supported on the window. -/
theorem concentrates (he : ∀ h > 0, IsPOVM (E h)) (hv : ∀ h > 0, ‖v h‖ = 1)
    (hc : Calibrated β ρ w v E d) (hm : ∀ᵐ t ∂μ, |t| ≤ a) :
    Concentrates μ (trial β ρ w v E d) where
  valid h hh := trial_valid β ρ w v E d (he h hh) (hv h hh)
  accurate := by
    filter_upwards [hm] with t ht ε hε
    refine Metric.tendsto_nhds.mpr fun q hq => ?_
    filter_upwards [self_mem_nhdsWithin,hc ε hε q hq] with h hh hh'
    have hp : 0 ≤ (trial β ρ w v E d h).tail ε t := by
      have valid := trial_valid β ρ w v E d (he h hh) (hv h hh)
      exact Finset.sum_nonneg (fun i _ => valid.nonneg t i)
    rw [Real.dist_eq,sub_zero,abs_of_nonneg hp,trial_tail]
    exact hh' ⟨t,ht⟩

theorem likelihood_miss (q : Experiment) (ε t : ℝ) :
    q.likelihood (miss ε) t = q.tail ε t := by
  rw [Experiment.likelihood,Experiment.tail,Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : ε ≤ |q.out i - t| <;> simp [Experiment.sectionAt,miss,hi]

/-- Any finite-parameter bound on the error event in every fibre remains
valid on the history for every probability sampling law in the same window. -/
theorem miss_le [IsProbabilityMeasure μ] (he : IsPOVM (E h)) (hv : ‖v h‖ = 1)
    (hm : ∀ᵐ t ∂μ, |t| ≤ a) {q : ℝ}
    (hq : ∀ t : Reading a, ev (clockU (atPlanck β h) ρ w t.val (v h))
          (∑ i ∈ Finset.univ.filter (fun i => ε ≤ |t.val - d h i|), E h i) ≤ q) :
    ((trial β ρ w v E d h).joint μ).real (miss ε) ≤ q := by
  have valid := trial_valid β ρ w v E d he hv
  have hb : MeasurableSet (miss ε) :=
    (isClosed_le continuous_const (continuous_snd.sub continuous_fst).abs).measurableSet
  rw [valid.joint_real hb]
  refine (integral_mono_of_nonneg (ae_of_all μ (fun t => (valid.likelihood_range _ t).1))
    (integrable_const q) ?_).trans_eq ?_
  · filter_upwards [hm] with t ht
    change (trial β ρ w v E d h).likelihood (miss ε) t ≤ q
    rw [likelihood_miss,trial_tail]
    exact hq ⟨t,ht⟩
  simp

/-- One small-h threshold works for all supported sampling laws, even if the
law changes with h. -/
theorem uniform_miss (he : ∀ h > 0, IsPOVM (E h)) (hv : ∀ h > 0, ‖v h‖ = 1)
    (hc : Calibrated β ρ w v E d) (hε : 0 < ε) {q : ℝ} (hq : 0 < q) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ μ : Measure ℝ, IsProbabilityMeasure μ → (∀ᵐ t ∂μ, |t| ≤ a) →
      ((trial β ρ w v E d h).joint μ).real (miss ε) < q := by
  filter_upwards [self_mem_nhdsWithin,hc ε hε _ (half_pos hq)] with h hh hf μ hμ hm
  exact (miss_le β ρ w (he h hh) (hv h hh) hm (fun t => (hf t).le)).trans_lt (half_lt_self hq)

theorem law_miss (he : ∀ h > 0, IsPOVM (E h)) (hv : ∀ h > 0, ‖v h‖ = 1)
    (hc : Calibrated β ρ w v E d) (hε : 0 < ε) :
    Tendsto (fun h => (law β ρ w v E d h).real (miss ε)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun q hq => ?_
  filter_upwards [uniform_miss β ρ w he hv hc hε hq] with h hh
  rw [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg]
  exact hh _ (uniform_prob w.pos) (uniform_window a)

theorem law_bin (he : ∀ h > 0, IsPOVM (E h)) (hv : ∀ h > 0, ‖v h‖ = 1)
    (hc : Calibrated β ρ w v E d) {l r : ℝ} (hl : -a ≤ l) (hr : r ≤ a) (hlr : l < r) :
    BinLaw a l r (law β ρ w v E d) := by
  letI := uniform_prob w.pos
  have f := concentrates β ρ w he hv hc (uniform_window a)
  have eq := Pair.History.uniform_real w.pos hl hr hlr.le
  have hf := Pair.History.bin_frontier a hlr.le
  have hp : 0 < (Pair.History.uniform a).real (Icc l r) := by
    rw [eq]
    exact div_pos (sub_pos.mpr hlr) (mul_pos zero_lt_two w.pos)
  refine ⟨?_,?_,?_,f.recovery measurableSet_Icc hf hp⟩
  · rw [← eq]
    exact f.mass measurableSet_Icc hf
  · rw [← eq]
    exact f.nonrare measurableSet_Icc hf hp
  intro δ hδ
  filter_upwards [f.conditional measurableSet_Icc hf hp hδ] with h hh V hV
  rw [← Pair.History.bin_uniform w.pos hl hr hlr hV]
  exact hh V hV

#print axioms concentrates
#print axioms miss_le
#print axioms uniform_miss
#print axioms law_bin

end ADM.Quantum.Osgood.Quadratic.Canonical.Quotient
