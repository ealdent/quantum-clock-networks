import TorusCanonicalConditionalPrior

/-! # Resolving the signal at an interior display by shrinking positive-mass bins -/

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

/-- Uniform flag tracking already implies continuity on the calibrated window. -/
theorem flag_continuous (hk : TracksFlag β ρ w v E keep g) :
    ContinuousOn g (Icc (-a) a) := by
  let K (h : ℝ) := ∑ i ∈ Finset.univ.filter (keep h), E h i
  let F (h t : ℝ) := ev (clockU (atPlanck β h) ρ w t (v h)) (K h)
  have hu : TendstoUniformlyOn F g (𝓝[>] (0:ℝ)) (Icc (-a) a) := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [hk ε hε] with h hh t ht
    rw [dist_comm,Real.dist_eq]
    exact hh ⟨t,abs_le.mpr ht⟩
  refine hu.continuousOn (Eventually.of_forall fun h => Continuous.continuousOn ?_)
  have ht : Continuous (fun t => (Pair.History.flow β ρ w h).read t (history β ρ w v h)) :=
    (Pair.History.flow β ρ w h).read_joint.comp (continuous_id.prodMk continuous_const)
  simp_rw [read_history] at ht
  exact Complex.continuous_re.comp (ht.inner ((K h).continuous.comp ht))

/-- First take the small quantum-parameter limit in each fixed bin, then narrow
the bin. The order is material since no uniform relative accuracy was assumed on
events of arbitrarily small prior mass. -/
theorem flag_shrinking (he : ∀ h > 0, IsPOVM (E h)) (hv : ∀ h > 0, ‖v h‖ = 1)
    (hc : Calibrated β ρ w v E d) (hk : TracksFlag β ρ w v E keep g)
    {x : ℝ} (hx : |x| < a) :
    Tendsto (fun r : ℝ => limUnder (𝓝[>] (0:ℝ))
      (flag_given β ρ w v E d keep (Pair.History.uniform a) (Icc (x-r) (x+r))))
      (𝓝[>] (0:ℝ)) (𝓝 (g x)) := by
  have hg := flag_continuous β ρ w hk
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousOn_iff.mp hg x (abs_le.mp hx.le) _ (half_pos hε)
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (sub_pos.mpr hx),
    Ioo_mem_nhdsGT hδ] with r hzero hrad hsmall
  have hr : 0 < r := hzero
  have hl : -a ≤ x-r := by linarith [hrad.2,neg_le_abs x]
  have hu : x+r ≤ a := by linarith [hrad.2,le_abs_self x]
  have hlt : x-r < x+r := by linarith
  have hsub := Icc_subset_Icc hl hu
  have hq := (flag_interval β ρ w he hv hc hk hl hu hlt).limUnder_eq
  rw [hq,Real.dist_eq]
  have hb : ‖∫ t in Icc (x-r) (x+r), g t - g x‖ ≤
      ε/2 * volume.real (Icc (x-r) (x+r)) := by
    refine norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top ?_
    intro t ht
    rw [← dist_eq_norm]
    apply (hd t (hsub ht) ?_).le
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith [ht.1,ht.2,hsmall.2]
  rw [integral_sub (hg.mono hsub).integrableOn_Icc (integrable_const _),
    setIntegral_const,smul_eq_mul,Real.volume_real_Icc_of_le hlt.le,Real.norm_eq_abs] at hb
  rw [div_sub' (sub_pos.mpr hlt).ne',abs_div,abs_of_pos (sub_pos.mpr hlt),
    div_lt_iff₀ (sub_pos.mpr hlt)]
  exact hb.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hε) (sub_pos.mpr hlt))

#print axioms flag_continuous
#print axioms flag_shrinking

end ADM.Quantum.Osgood.Quadratic.Canonical.Quotient
