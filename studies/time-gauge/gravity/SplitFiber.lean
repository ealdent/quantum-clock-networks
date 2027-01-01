import SplitFiberLaws
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Strong continuity of the direct integral in an external parameter -/
noncomputable section
namespace ADM.Split.Finite.GNS.Fiber
open MeasureTheory Filter
open scoped Topology ENNReal InnerProductSpace
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 4200
set_option maxHeartbeats 1050000
set_option maxRecDepth 3000

variable {U V : Family}

theorem norm_sq_integral (z : H) :
    ‖z‖ ^ 2 = ∫ t : ℝ, ‖z t‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner z z)]
  simp only [inner_self_eq_norm_sq]

theorem act_norm_sub_sq (hU : Strong U) (hV : Strong V) (z : H) :
    ‖act U hU z - act V hV z‖^2 = ∫ t : ℝ, ‖U t (z t) - V t (z t)‖^2 := by
  rw [norm_sq_integral]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (act U hU z) (act V hV z), act_ae U hU z, act_ae V hV z]
    with t hs hu hv
  rw [hs, Pi.sub_apply, hu, hv]

/-- Use the actual measurable integrands for dominated convergence. The
representatives chosen by L² may differ on a null set depending on the parameter. -/
theorem act_tendsto_of_ae {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {W : ι → Family} (hW : ∀ i, Strong (W i)) (hV : Strong V)
    (hc : ∀ᵐ t ∂(volume : Measure ℝ), ∀ x : K,
      Tendsto (fun i => W i t x) l (𝓝 (V t x))) (z : H) :
    Tendsto (fun i => act (W i) (hW i) z) l (𝓝 (act V hV z)) := by
  let F := fun i t => ‖W i t (z t) - V t (z t)‖ ^ 2
  have hm (i : ι) : AEStronglyMeasurable (F i) (volume : Measure ℝ) :=
    (((((hW i).memLp z).1.sub (hV.memLp z).1).norm.aemeasurable).pow_const 2).aestronglyMeasurable
  have hb (i : ι) (t : ℝ) : ‖F i t‖ ≤ 4 * ‖z t‖^2 := by
    rw [show F i t = ‖W i t (z t) - V t (z t)‖ ^ 2 from rfl,
      Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have k := norm_sub_le (W i t (z t)) (V t (z t))
    rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map] at k
    exact (pow_le_pow_left₀ (norm_nonneg _) k 2).trans_eq (by ring)
  have hi : Integrable (fun t => ‖z t‖^2) (volume : Measure ℝ) :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp z).1).mp (Lp.memLp z)
  have ht : Tendsto (fun i => ∫ t : ℝ, F i t) l (𝓝 (∫ _ : ℝ, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => 4 * ‖z t‖^2)
      (Eventually.of_forall hm)
      (Eventually.of_forall fun i => Eventually.of_forall (hb i)) (hi.const_mul 4) ?_
    filter_upwards [hc] with t h
    simpa only [F, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)]
      using ((h (z t)).sub_const (V t (z t))).norm.pow 2
  rw [integral_zero] at ht
  have hs : Tendsto (fun i => ‖act (W i) (hW i) z - act V hV z‖ ^ 2) l (𝓝 0) :=
    ht.congr fun i => (act_norm_sub_sq (hW i) hV z).symm
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hs.sqrt

theorem act_continuous (U : ℝ → Family) (hU : ∀ s, Strong (U s))
    (hc : ∀ t x, Continuous (fun s => U s t x)) (z : H) :
    Continuous (fun s => act (U s) (hU s) z) := by
  rw [continuous_iff_continuousAt]
  exact fun s => act_tendsto_of_ae hU (hU s)
    (Eventually.of_forall fun t x => (hc t x).tendsto s) z

theorem act_joint (U : ℝ → Family) (hU : ∀ s, Strong (U s))
    (hc : ∀ t x, Continuous (fun s => U s t x)) :
    Continuous (fun p : ℝ × H => act (U p.1) (hU p.1) p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨s, z⟩
  have a : Tendsto (fun p : ℝ × H => p.2) (𝓝 (s, z)) (𝓝 z) := continuous_snd.tendsto _
  have b : Tendsto (fun p : ℝ × H => act (U p.1) (hU p.1) z) (𝓝 (s, z))
      (𝓝 (act (U s) (hU s) z)) :=
    ((act_continuous U hU hc z).comp continuous_fst).tendsto _
  have h := (tendsto_iff_dist_tendsto_zero.mp a).add (tendsto_iff_dist_tendsto_zero.mp b)
  rw [add_zero] at h
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) h
  exact (dist_triangle _ (act (U p.1) (hU p.1) z) _).trans_eq
    (congrArg (· + dist (act (U p.1) (hU p.1) z) (act (U s) (hU s) z))
      ((act (U p.1) (hU p.1)).isometry.dist_eq p.2 z))

#print axioms norm_sq_integral
#print axioms act_norm_sub_sq
#print axioms act_tendsto_of_ae
#print axioms act_continuous
#print axioms act_joint

end ADM.Split.Finite.GNS.Fiber
