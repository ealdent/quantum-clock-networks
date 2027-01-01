import TorusGravitonHistoryBins

/-! # Conditioning on a nonvanishing detector bin -/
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

variable {q : ℝ → Experiment} {μ : Measure ℝ} {B V : Set ℝ}


/-- The restricted prior and the conditional scale law are used only with
strictly positive denominators. -/
def priorOn (μ : Measure ℝ) (B : Set ℝ) := (μ B)⁻¹ • μ.restrict B

def posterior (ν : Measure (ℝ × ℝ)) (B : Set ℝ) : Measure ℝ :=
  (ν (univ ×ˢ B))⁻¹ • (ν.restrict (univ ×ˢ B)).map Prod.fst

theorem priorOn_real (μ : Measure ℝ) (B : Set ℝ) (hv : MeasurableSet V) :
    (priorOn μ B).real V = μ.real (V ∩ B)/μ.real B := by
  rw [priorOn,Measure.real_def,Measure.smul_apply,Measure.restrict_apply hv,smul_eq_mul,
    ENNReal.toReal_mul,ENNReal.toReal_inv,div_eq_inv_mul]
  rfl

theorem posterior_real (ν : Measure (ℝ × ℝ)) (B : Set ℝ) (hv : MeasurableSet V) :
    (posterior ν B).real V = ν.real (V ×ˢ B)/ν.real (univ ×ˢ B) := by
  have h : (Prod.fst ⁻¹' V) ∩ (univ ×ˢ B) = V ×ˢ B := by rw [univ_prod,Set.prod_eq]
  rw [posterior,Measure.real_def,Measure.smul_apply,Measure.map_apply measurable_fst hv,
    Measure.restrict_apply (measurable_fst hv),h,smul_eq_mul,ENNReal.toReal_mul,
    ENNReal.toReal_inv,div_eq_inv_mul]
  rfl

theorem priorOn_prob [IsProbabilityMeasure μ] (hp : 0 < μ.real B) :
    IsProbabilityMeasure (priorOn μ B) where
  measure_univ := by
    have hne : μ B ≠ 0 := fun h => hp.ne' ((measureReal_eq_zero_iff).mpr h)
    rw [priorOn,Measure.smul_apply,Measure.restrict_apply MeasurableSet.univ,
      univ_inter,smul_eq_mul,ENNReal.inv_mul_cancel hne (measure_ne_top _ _)]

theorem posterior_prob {ν : Measure (ℝ × ℝ)} [IsProbabilityMeasure ν]
    (hp : 0 < ν.real (univ ×ˢ B)) : IsProbabilityMeasure (posterior ν B) where
  measure_univ := by
    have hne : ν (univ ×ˢ B) ≠ 0 := fun h => hp.ne' ((measureReal_eq_zero_iff).mpr h)
    rw [posterior,Measure.smul_apply,Measure.map_apply measurable_fst MeasurableSet.univ,
      preimage_univ,Measure.restrict_apply MeasurableSet.univ,univ_inter,smul_eq_mul,
      ENNReal.inv_mul_cancel hne (measure_ne_top _ _)]

private theorem ratio_error {P m y z e : ℝ} (hp : 0 < P) (h0 : 0 ≤ z) (hz : z ≤ P)
    (hm : |m-P| ≤ e) (hy : |y-z| ≤ e) (he : e < P/2) :
    |y/m - z/P| ≤ 4*e/P := by
  have hm' : P/2 ≤ m := by linarith [(abs_le.mp hm).1]
  have hmt : 0 < m := by linarith
  have hh : |z/P| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg h0 hp.le),div_le_iff₀ hp,one_mul]
    exact hz
  have ht : |(z/P)*(P-m)| ≤ e := by
    rw [abs_mul,abs_sub_comm P]
    exact (mul_le_of_le_one_left (abs_nonneg _) hh).trans hm
  have hu : |y-z/P*m| ≤ 2*e := by
    have heq : y-z/P*m = (y-z) + z/P*(P-m) := by field_simp; ring
    rw [heq]
    exact (abs_add_le _ _).trans (by linarith)
  rw [show y/m-z/P = (y-z/P*m)/m by field_simp,
    abs_div,abs_of_pos hmt,div_le_div_iff₀ hmt hp]
  have hn : 0 ≤ e := (abs_nonneg _).trans hm
  nlinarith [mul_le_mul_of_nonneg_right hu hp.le, mul_le_mul_of_nonneg_left hm' hn]

theorem Concentrates.mass [IsProbabilityMeasure μ] (p : Concentrates μ q)
    (hb : MeasurableSet B) (hf : μ (frontier B) = 0) :
    Tendsto (fun h => ((q h).joint μ).real (univ ×ˢ B)) (𝓝[>] (0:ℝ)) (𝓝 (μ.real B)) := by
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  filter_upwards [self_mem_nhdsWithin,(p.mismatch_zero hb hf).eventually (gt_mem_nhds hδ)]
    with h hh he
  rw [Real.dist_eq]
  have hm := (p.valid h hh).bin_error (μ:=μ) hb MeasurableSet.univ
  rw [univ_inter] at hm
  exact hm.trans_lt he

theorem Concentrates.nonrare [IsProbabilityMeasure μ] (p : Concentrates μ q)
    (hb : MeasurableSet B) (hf : μ (frontier B) = 0) (hp : 0 < μ.real B) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), μ.real B / 2 < ((q h).joint μ).real (univ ×ˢ B) ∧
      IsProbabilityMeasure (posterior ((q h).joint μ) B) := by
  filter_upwards [self_mem_nhdsWithin,(p.mass hb hf).eventually (lt_mem_nhds (half_lt_self hp))]
    with h hh he
  letI : IsProbabilityMeasure ((q h).joint μ) := (p.valid h hh).joint_probability
  exact ⟨he,posterior_prob ((half_pos hp).trans he)⟩

/-- Total variation convergence in event form. The scale event V may vary with h. -/
theorem Concentrates.conditional [IsProbabilityMeasure μ] (p : Concentrates μ q)
    (hb : MeasurableSet B) (hf : μ (frontier B) = 0) (hp : 0 < μ.real B)
    (hδ : 0 < δ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ V : Set ℝ, MeasurableSet V →
      |(posterior ((q h).joint μ) B).real V - (priorOn μ B).real V| < δ := by
  have ht := ((p.mismatch_zero hb hf).const_mul 4).div_const (μ.real B)
  rw [mul_zero,zero_div] at ht
  filter_upwards [self_mem_nhdsWithin,ht.eventually (gt_mem_nhds hδ),
    (p.mismatch_zero hb hf).eventually (gt_mem_nhds (half_pos hp))]
    with h hh he hsmall V hv
  rw [posterior_real _ _ hv,priorOn_real _ _ hv]
  have hm := (p.valid h hh).bin_error (μ:=μ) hb MeasurableSet.univ
  rw [univ_inter] at hm
  exact (ratio_error hp measureReal_nonneg (measureReal_mono inter_subset_right) hm
    ((p.valid h hh).bin_error hb hv) hsmall).trans_lt he

theorem Concentrates.recovery [IsProbabilityMeasure μ] (p : Concentrates μ q)
    (hb : MeasurableSet B) (hf : μ (frontier B) = 0) (hp : 0 < μ.real B) :
    Tendsto (fun h => (posterior ((q h).joint μ) B).real B) (𝓝[>] (0:ℝ)) (𝓝 1) := by
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  filter_upwards [p.conditional hb hf hp hδ] with h hh
  have he := hh B hb
  rwa [priorOn_real _ _ hb,inter_self,div_self hp.ne',← Real.dist_eq] at he

#print axioms priorOn_prob
#print axioms Concentrates.mass
#print axioms Concentrates.nonrare
#print axioms Concentrates.conditional
#print axioms Concentrates.recovery

end ADM.Quantum.Osgood.Pair.History
