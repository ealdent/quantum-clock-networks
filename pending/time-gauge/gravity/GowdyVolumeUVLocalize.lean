import GowdyVolumeUVLawStrong
import Mathlib.Analysis.Calculus.DSlope

/-! # Momentum localization by bounds on time secants

The allowed momentum sets are measurable by testing the secant bound
on a countable dense subset of a compact time interval. At every
differentiability point the filled-in slope is continuous there, hence
bounded. Restriction to these sets approximates each scalar packet. -/
noncomputable section
namespace ADM.Gowdy.VolumeUVLocalize
open MeasureTheory Filter Set TopologicalSpace
open ArealWindow (event event_ae event_le)
open scoped Topology
set_option maxHeartbeats 690000
set_option synthInstance.maxSize 3100
set_option synthInstance.maxHeartbeats 250000

variable {E : Type} [NormedAddCommGroup E]
variable {F : ℝ → ℝ → E} {a : ℝ}

def window (F : ℝ → ℝ → E) (a : ℝ) (N : ℕ) : Set ℝ :=
  {k | ∀ b : ℝ, |b-a| ≤ 1 → ‖F b k - F a k‖ ≤ (N:ℝ) * |b-a|}

theorem window_measurable (hm : ∀ b, StronglyMeasurable (F b))
    (hc : ∀ k, Continuous (fun b => F b k)) (a : ℝ) (N : ℕ) :
    MeasurableSet (window F a N) := by
  let B := Metric.closedBall a 1
  letI : Nonempty B := ⟨⟨a, Metric.mem_closedBall_self zero_le_one⟩⟩
  let t (n : ℕ) : ℝ := (denseSeq B n).val
  have hwin : window F a N =
      ⋂ n : ℕ, {k | ‖F (t n) k - F a k‖ ≤ (N:ℝ) * |t n-a|} := by
    ext k
    constructor
    · intro hk
      refine mem_iInter.mpr fun n => hk _ ?_
      rw [← Real.dist_eq]
      exact Metric.mem_closedBall.mp (denseSeq B n).property
    · intro hk b hb
      have hb' : b ∈ B := Metric.mem_closedBall.mpr (by rwa [Real.dist_eq])
      refine (denseRange_denseSeq B).induction_on
        (p := fun u : B => ‖F u.val k - F a k‖ ≤ (N:ℝ) * |u.val-a|) ⟨b,hb'⟩ ?_
        (mem_iInter.mp hk)
      exact isClosed_le (((hc k).comp continuous_subtype_val).sub continuous_const).norm
        (continuous_const.mul (continuous_subtype_val.sub continuous_const).abs)
  rw [hwin]
  exact MeasurableSet.iInter fun n =>
    measurableSet_le ((hm (t n)).sub (hm a)).norm.measurable measurable_const

variable [NormedSpace ℝ E]

theorem window_eventually (hc : ∀ k, Continuous (fun b => F b k))
    (hd : ∀ᵐ k : ℝ, DifferentiableAt ℝ (fun b => F b k) a) :
    ∀ᵐ k : ℝ, ∀ᶠ N : ℕ in atTop, k ∈ window F a N := by
  filter_upwards [hd] with k hk
  have hs : ContinuousOn (dslope (fun b => F b k) a) (Metric.closedBall a 1) :=
    (continuousOn_dslope (Metric.closedBall_mem_nhds _ zero_lt_one)).mpr
      ⟨(hc k).continuousOn, hk⟩
  obtain ⟨C, hC⟩ := (isCompact_closedBall a 1).exists_bound_of_continuousOn hs
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop C)] with N hN
  intro b hb
  have hb' : b ∈ Metric.closedBall a 1 := Metric.mem_closedBall.mpr (by rwa [Real.dist_eq])
  rw [← sub_smul_dslope (fun t => F t k) a b, norm_smul, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right ((hC b hb').trans hN) (abs_nonneg _)

theorem packets_support (hm : ∀ b, StronglyMeasurable (F b))
    (hc : ∀ k, Continuous (fun b => F b k))
    (hd : ∀ᵐ k : ℝ, DifferentiableAt ℝ (fun b => F b k) a) (f : Weyl.H) :
    ∃ g : ℕ → Weyl.H, Tendsto g atTop (𝓝 f) ∧
      (∀ N : ℕ, ∀ b : ℝ, |b-a| ≤ 1 → ∀ᵐ k : ℝ, g N k ≠ 0 →
        ‖F b k - F a k‖ ≤ (N:ℝ) * |b-a|) ∧
      (∀ N : ℕ, ∀ᵐ k : ℝ, f k = 0 → g N k = 0) := by
  let hS := window_measurable hm hc a
  let g (N : ℕ) : Weyl.H := event (hS N) f
  have he (N : ℕ) : ⇑(g N) =ᵐ[volume] (window F a N).indicator ⇑f :=
    event_ae (hS N) f
  refine ⟨g, ?_, ?_, ?_⟩
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine VolumeUVLaw.strong_of_fibre (Y := g) (Z := fun _ => f) (f := f)
      (fun _ => ae_of_all _ fun _ => rfl)
      (fun N => pow_le_pow_left₀ (norm_nonneg _) (event_le (hS N) f) 2) ?_
    filter_upwards [window_eventually hc hd, ae_all_iff.mpr he] with k hk hke
    apply tendsto_const_nhds.congr'
    filter_upwards [hk] with N hN
    simp only [hke N, indicator_of_mem hN, sub_self, norm_zero]
  · intro N b hb
    filter_upwards [he N] with k hk hne
    by_cases h : k ∈ window F a N
    · exact h b hb
    exact (hne (hk.trans (indicator_of_notMem h _))).elim
  · intro N
    filter_upwards [he N] with k hk hz
    rw [hk]
    by_cases h : k ∈ window F a N <;> simp [h,hz]

theorem packets (hm : ∀ b, StronglyMeasurable (F b))
    (hc : ∀ k, Continuous (fun b => F b k))
    (hd : ∀ᵐ k : ℝ, DifferentiableAt ℝ (fun b => F b k) a) (f : Weyl.H) :
    ∃ g : ℕ → Weyl.H, Tendsto g atTop (𝓝 f) ∧
      ∀ N : ℕ, ∀ b : ℝ, |b-a| ≤ 1 → ∀ᵐ k : ℝ, g N k ≠ 0 →
        ‖F b k - F a k‖ ≤ (N:ℝ) * |b-a| := by
  obtain ⟨g, hg, hbound, _⟩ := packets_support hm hc hd f
  exact ⟨g, hg, hbound⟩

#print axioms window
#print axioms window_measurable
#print axioms window_eventually
#print axioms packets_support
#print axioms packets

end ADM.Gowdy.VolumeUVLocalize
