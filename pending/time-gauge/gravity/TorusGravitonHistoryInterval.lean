import TorusGravitonHistoryClock

/-! # Readout bins of the physical graviton clock -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.History
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate ENNReal
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1300000

open ADM.Gowdy.History (Dynamics Kin tests)
open AntiWick.Infinite (End vacuum)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window continuum rate)
open Sample (Hilbert)
variable {s c a r t h ε δ : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width}

variable {A : ℝ → End} {l : ℝ}

theorem bin_frontier (a : ℝ) (hlr : l ≤ r) :
    uniform a (frontier (Icc l r)) = 0 := by
  rw [frontier_Icc hlr]
  exact measure_union_null (measure_singleton l) (measure_singleton r)

theorem bin_uniform (ha : 0 < a) (hl : -a ≤ l) (hr : r ≤ a) (hlr : l < r)
    {V : Set ℝ} (hv : MeasurableSet V) :
    (priorOn (uniform a) (Icc l r)).real V =
      volume.real (V ∩ Icc l r)/(r-l) := by
  have hsub : V ∩ Icc l r ⊆ Icc (-a) a :=
    inter_subset_right.trans (Icc_subset_Icc hl hr)
  rw [priorOn_real _ _ hv,uniform_real ha hl hr hlr.le,Measure.real_def,
    uniform_apply a (hv.inter measurableSet_Icc),inter_eq_self_of_subset_left hsub,
    ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_ofReal (by positivity),Measure.real_def]
  have hd := sub_pos.mpr hlr
  field_simp

/-- Conditional on an observed bin, the actual scale becomes uniform
in that same bin. Uniformity over all Borel scale events is explicit. -/
structure BinLaw (a l r : ℝ) (ν : ℝ → Measure (ℝ × ℝ)) : Prop where
  mass : Tendsto (fun h => (ν h).real (univ ×ˢ Icc l r))
    (𝓝[>] (0:ℝ)) (𝓝 ((r-l)/(2*a)))
  nonrare : ∀ᶠ h in 𝓝[>] (0:ℝ), (r-l)/(2*a)/2 < (ν h).real (univ ×ˢ Icc l r) ∧
    IsProbabilityMeasure (posterior (ν h) (Icc l r))
  conditional : ∀ δ > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ V : Set ℝ, MeasurableSet V →
    |(posterior (ν h) (Icc l r)).real V - volume.real (V ∩ Icc l r)/(r-l)| < δ
  recovered : Tendsto (fun h => (posterior (ν h) (Icc l r)).real (Icc l r))
    (𝓝[>] (0:ℝ)) (𝓝 1)

theorem law_bin (p : Sample.Reads a A (state β ρ w)) (hl : -a ≤ l)
    (hr : r ≤ a) (hlr : l < r) : BinLaw a l r (law β ρ w A) := by
  letI := uniform_prob w.pos
  have v := trial_concentrates p (uniform_window a)
  have he := uniform_real w.pos hl hr hlr.le
  have hf := bin_frontier a hlr.le
  have hp : 0 < (uniform a).real (Icc l r) := by
    rw [he]
    exact div_pos (sub_pos.mpr hlr) (mul_pos zero_lt_two w.pos)
  refine ⟨?_,?_,?_,v.recovery measurableSet_Icc hf hp⟩
  · rw [← he]
    exact v.mass measurableSet_Icc hf
  · rw [← he]
    exact v.nonrare measurableSet_Icc hf hp
  intro δ hδ
  filter_upwards [v.conditional measurableSet_Icc hf hp hδ] with h hh V hv
  rw [← bin_uniform w.pos hl hr hlr hv]
  exact hh V hv

/-- Joint probability of missing a specified positive tolerance. -/
def miss (ε : ℝ) := {z : ℝ × ℝ | ε ≤ |z.2-z.1|}

theorem law_miss (p : Sample.Reads a A (state β ρ w)) (he : 0 < ε) :
    Tendsto (fun h => (law β ρ w A h).real (miss ε)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  letI := uniform_prob w.pos
  have hm : MeasurableSet (miss ε) :=
    (isClosed_le continuous_const (continuous_snd.sub continuous_fst).abs).measurableSet
  let g := (miss ε).indicator (fun _ => (1:ℝ))
  have hb (z) : |g z| ≤ 1 := by
    unfold g
    by_cases hz : z ∈ miss ε <;> simp [hz]
  have hc (t : ℝ) : ContinuousAt (fun y => g (t,y)) t := by
    apply (continuousAt_const (y:=(0:ℝ))).congr
    filter_upwards [Metric.ball_mem_nhds t he] with y hy
    have hy' : |y-t| < ε := by simpa only [Metric.mem_ball,Real.dist_eq] using hy
    exact (Set.indicator_of_notMem (show (t,y) ∉ miss ε from not_le.mpr hy') _).symm
  have hd := (trial_concentrates p (uniform_window a)).diagonal
    (measurable_const.indicator hm) hb (ae_of_all _ hc)
  have h0 (t) : g (t,t) = 0 := by simp [g,miss,not_le.mpr he]
  change Tendsto (fun h => ∫ x, g x ∂law β ρ w A h) _ (𝓝 (∫ t, g (t,t) ∂uniform a)) at hd
  simp only [h0,integral_zero] at hd
  refine hd.congr' ?_
  filter_upwards with h
  unfold g
  rw [integral_indicator hm,setIntegral_const,smul_eq_mul,mul_one]

#print axioms bin_uniform
#print axioms law_bin
#print axioms law_miss

end ADM.Quantum.Osgood.Pair.History
