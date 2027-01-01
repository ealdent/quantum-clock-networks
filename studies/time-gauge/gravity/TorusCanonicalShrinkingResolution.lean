import TorusCanonicalShrinkingEstimate

/-! # Statistical resolution, independent of the implementation schedule -/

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


/-- The flag limit is a probability on the whole calibrated chart. -/
theorem flag_range (he : ∀ h > 0, IsPOVM (E h)) (hv : ∀ h > 0, ‖v h‖ = 1)
    (hk : TracksFlag β ρ w v E keep g) (hx : |x| ≤ a) : g x ∈ Icc (0:ℝ) 1 := by
  let F (h : ℝ) := ev (clockU (atPlanck β h) ρ w x (v h))
    (∑ i ∈ Finset.univ.filter (keep h), E h i)
  have ht : Tendsto F (𝓝[>] (0:ℝ)) (𝓝 (g x)) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [hk ε hε] with h hh
    rw [Real.dist_eq]
    exact hh ⟨x,hx⟩
  refine isClosed_Icc.mem_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have H := trial_valid β ρ w v E (outcomeCode (n:=n)) (he h hh) (hv h hh)
  have hp (i) := H.nonneg x i
  have ht' := H.total x
  simp only [trial,result,read_history] at hp ht'
  simp only [F,map_sum]
  exact ⟨Finset.sum_nonneg (fun i _ => hp i),
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hp i)).trans_eq ht'⟩

variable {N width : ℝ → ℝ}

/-- The two endpoint errors are small relative to the bin, even if its
probability tends to zero. -/
theorem relative_cost (a C D : ℝ)
    (hN : Tendsto N (𝓝[>] (0:ℝ)) atTop)
    (hn : Tendsto (fun h => Real.sqrt (N h) * width h) (𝓝[>] (0:ℝ)) atTop) :
    Tendsto (fun h => boundaryCost a (N h) C D / width h) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hn' : Tendsto (fun h => N h * width h) (𝓝[>] (0:ℝ)) atTop := by
    refine tendsto_atTop_mono' _ ?_ hn
    filter_upwards [hN.eventually (eventually_ge_atTop 1),
      hn.eventually (eventually_gt_atTop 0)] with h hh hp
    have hw : 0 < width h := pos_of_mul_pos_right hp (Real.sqrt_nonneg _)
    have hl : Real.sqrt (N h) ≤ N h := by
      nlinarith [Real.sq_sqrt (show 0 ≤ N h by linarith)]
    exact mul_le_mul_of_nonneg_right hl hw.le
  have h₁ := (tendsto_const_nhds (x:=(C+1)*π)).div_atTop hn
  have h₂ := (tendsto_const_nhds (x:=a*D)).div_atTop hn'
  have H := h₁.add h₂
  rw [add_zero] at H
  refine H.congr' (Eventually.of_forall fun h => ?_)
  unfold boundaryCost
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

#print axioms flag_range
#print axioms relative_cost

end ADM.Quantum.Osgood.Quadratic.Canonical.Quotient
