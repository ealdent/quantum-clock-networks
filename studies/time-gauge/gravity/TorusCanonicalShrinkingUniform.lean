import TorusCanonicalShrinkingResolution

/-! # Simultaneous convergence for all bins of a shrinking width -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Quotient
open Filter Set MeasureTheory
open scoped Classical Topology InnerProductSpace ENNReal Real
open ADM.Gowdy.History (Dynamics Kin tests)
open AntiWick.Infinite (End neutral)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window continuum)
open Pair.Sample (IsPOVM ev)
open Pair.History (Experiment result valid_result record regular_flow uniform_prob
  uniform_window Concentrates BinLaw miss averaged observable_inner mismatch mismatch_meas uniform)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1400000

variable {s c a h ε C D N r l x : ℝ} {u : Atlas s c} (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
  (w : Window u a) {n : ℝ → ℕ}

variable {v : ℝ → ↥neutral} {E : (h : ℝ) → Fin (n h) → End}
  {d : (h : ℝ) → Fin (n h) → ℝ} {μ : Measure ℝ}
  {keep : (h : ℝ) → Fin (n h) → Prop} {g : ℝ → ℝ} {B : Set ℝ}


variable {N width : ℝ → ℝ}

/-- Uniform over all bins of the specified width and every point of each bin.
Both end bins are included. No regularity of the rate in h is required. -/
theorem flag_resolution (he : ∀ h > 0, IsPOVM (E h)) (hv : ∀ h > 0, ‖v h‖ = 1)
    (hk : TracksFlag β ρ w v E keep g) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (ht : ∀ᶠ h : ℝ in 𝓝[>] 0, TailAt β ρ w v E d h (N h) C D)
    (hN : Tendsto N (𝓝[>] (0:ℝ)) atTop)
    (hw : Tendsto width (𝓝[>] (0:ℝ)) (𝓝 0))
    (hn : Tendsto (fun h => Real.sqrt (N h) * width h) (𝓝[>] (0:ℝ)) atTop) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ l r x : ℝ,
      -a ≤ l → r ≤ a → r-l = width h → x ∈ Icc l r →
      0 < selected β ρ w v E (Pair.History.uniform a) h (outputs d (Icc l r) h) ∧
      |flag_given β ρ w v E d keep (Pair.History.uniform a) (Icc l r) h - g x| < ε := by
  have hg := isCompact_Icc.uniformContinuousOn_of_continuous (flag_continuous β ρ w hk)
  have cost := relative_cost a C D hN hn
  intro ε hε
  obtain ⟨δ,hδ,hmod⟩ := Metric.uniformContinuousOn_iff.mp hg (ε/8) (by positivity)
  filter_upwards [self_mem_nhdsWithin,ht,hN.eventually (eventually_gt_atTop 0),
    hn.eventually (eventually_gt_atTop 0),hw.eventually_lt_const hδ,
    cost.eventually_lt_const (by norm_num : (0:ℝ)<1/4),
    cost.eventually_lt_const (by positivity : 0<ε/16),hk (ε/8) (by positivity)]
    with h hh htail hpos hwpos hsmall hcost hcost' htrack l r x hl hr hwidth hx
  have hwp : 0 < width h := pos_of_mul_pos_right hwpos (Real.sqrt_nonneg _)
  have hlr : l < r := sub_pos.mp (hwidth.symm ▸ hwp)
  have hbudget : boundaryCost a (N h) C D ≤ (r-l)/4 := by
    rw [hwidth]
    linarith [(div_lt_iff₀ hwp).mp hcost]
  have hsub := Icc_subset_Icc hl hr
  have hy := flag_range β ρ w he hv hk (abs_le.mpr (hsub hx))
  have hf (t : Reading a) (ht' : t.val ∈ Icc l r) :
      |ev (clockU (atPlanck β h) ρ w t.val (v h))
        (∑ i ∈ Finset.univ.filter (keep h), E h i) - g x| ≤ ε/4 := by
    have hdist : dist t.val x < δ := by
      rw [Real.dist_eq,abs_lt]
      constructor <;> linarith [ht'.1,ht'.2,hx.1,hx.2]
    have hnear := hmod _ (hsub ht') _ (hsub hx) hdist
    rw [Real.dist_eq] at hnear
    exact (abs_sub_le _ (g t.val) _).trans (by linarith [htrack t])
  have H := flag_bound β ρ w (he h hh) (hv h hh) hC hD hpos htail hl hr hlr hbudget
    (by positivity : 0 ≤ ε/4) (by rw [abs_of_nonneg hy.1]; exact hy.2) hf
  refine ⟨H.1,H.2.trans_lt ?_⟩
  rw [hwidth,mul_div_assoc]
  linarith

#print axioms flag_resolution

end ADM.Quantum.Osgood.Quadratic.Canonical.Quotient
