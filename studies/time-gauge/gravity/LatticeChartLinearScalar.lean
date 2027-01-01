import LatticeChartExpansion

/-! # Identifying Taylor limits with the second Fréchet differential -/
noncomputable section
namespace ADM.Quantum.LatticeChart
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 680000
open LatticeLift LatticeReduced
open LatticeCharge (Site Data charge synth idx)
open scoped ContDiff
open Contact
open ShapeTime (joint)
open EinsteinKinetic (MatJet)
variable {S : Finset Site} {s c r : ℝ} (u : Chart S s c)


/-- A local Cauchy mean-value argument. Only existence of F'' at zero is needed. -/
theorem second_limit {F D : ℝ → ℝ} {a : ℝ} (h₀ : F 0 = 0) (h₁ : D 0 = 0)
    (hd : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt F (D t) t) (h₂ : HasDerivAt D a 0) :
    Tendsto (fun t => F t/t^2) (𝓝[≠] 0) (𝓝 (a/2)) := by
  have hv : Tendsto (fun t => D t/(2*t)) (𝓝[≠] 0) (𝓝 (a/2)) := by
    refine ((hasDerivAt_iff_tendsto_slope.mp h₂).div_const 2).congr' ?_
    apply Eventually.of_forall
    intro t
    dsimp only
    rw [slope_def_field,h₁,sub_zero,sub_zero,div_div,mul_comm]
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  have he : ∀ᶠ x in 𝓝 (0:ℝ), x ≠ 0 → dist (D x/(2*x)) (a/2) < ε :=
    eventually_nhdsWithin_iff.mp ((Metric.tendsto_nhds.mp hv) ε hε)
  obtain ⟨δ,hδ,hl⟩ := Metric.eventually_nhds_iff.mp (hd.and he)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 hδ)]
    with t ht hb
  change t ≠ 0 at ht
  rw [Metric.mem_ball,Real.dist_eq,sub_zero] at hb
  have hi {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) : dist (s*t) 0 < δ := by
    rw [Real.dist_eq,sub_zero,abs_mul,abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (abs_nonneg t) hs.2).trans_lt hb
  have hF (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
      HasDerivAt (fun r => F (r*t)) (D (s*t)*t) s := by
    simpa only [Function.comp_def,one_mul] using
      ((hl (hi hs)).1.comp s ((hasDerivAt_id' s).mul_const t))
  have hB (s : ℝ) : HasDerivAt (fun r : ℝ => r^2) (2*s) s := by
    simpa using (hasDerivAt_id' s).pow 2
  obtain ⟨s,hs,eq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope (fun r => F (r*t))
    (fun r => D (r*t)*t) zero_lt_one
    (fun s h => (hF s h).continuousAt.continuousWithinAt) (fun s h => hF s (Set.Ioo_subset_Icc_self h))
    (fun s => s^2) (fun s => 2*s)
    (fun s _ => (hB s).continuousAt.continuousWithinAt) (fun s _ => hB s)
  have hn := hs.1.ne'
  have hu := (hl (hi (Set.Ioo_subset_Icc_self hs))).2 (mul_ne_zero hn ht)
  simp only [one_pow,zero_pow (by norm_num : 2 ≠ 0),sub_zero,one_mul,zero_mul,h₀] at eq
  convert hu using 2
  field_simp
  rw [mul_comm t s]
  linarith only [eq]

#print axioms second_limit
end ADM.Quantum.LatticeChart
