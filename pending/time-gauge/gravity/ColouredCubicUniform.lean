import ColouredCubicFock

/-! # Uniform synthesis under an integrable three-particle envelope -/
noncomputable section
namespace ADM.Quantum.HalfFock.ColouredCubic
open DensityCov.Momentum (Label cosine sine)
open TorusSpace Filter Axis WhiteCubic
open scoped Topology InnerProductSpace ComplexConjugate
open Classical
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 1200000


theorem uniform_wave_limit {A : ℝ → Pair → ℂ} (ha : ∀ t, Bose (A t))
    (hc : ∀ p, Continuous (fun t => A t p)) {w : Pair → ℝ} (hw : Summable w)
    (hb : ∀ t p, ‖A t p‖^2 ≤ w p) :
    ∃ ψ : ℝ → Space, Continuous ψ ∧ (∀ t, Represents (A t) (ψ t)) ∧
      TendstoUniformly (fun n t => partialWave (A t) n) ψ atTop ∧
      ∀ t, ‖ψ t‖^2 = 6 * ∑' p, ‖A t p‖^2 := by
  have hs (t : ℝ) : Summable (fun p => ‖A t p‖^2) :=
    hw.of_nonneg_of_le (fun _ => sq_nonneg _) (hb t)
  choose ψ hψ hr he using fun t => wave_limit (ha t) (hs t)
  have u (t : ℝ) (n : ℕ) : dist (ψ t) (partialWave (A t) n)^2 =
      6 * ((∑' p, ‖A t p‖^2) - ∑ p ∈ band n, ‖A t p‖^2) := by
    have h : Tendsto (fun m => dist (partialWave (A t) m) (partialWave (A t) n)^2)
        atTop (𝓝 (‖ψ t‖^2 - ‖partialWave (A t) n‖^2)) := by
      apply (((hψ t).norm.pow 2).sub tendsto_const_nhds).congr'
      filter_upwards [eventually_ge_atTop n] with m hm
      exact (partial_dist (ha t) hm).symm
    rw [mul_sub,←he t,←partial_norm (ha t)]
    exact tendsto_nhds_unique (((hψ t).dist tendsto_const_nhds).pow 2) h
  have hl : Tendsto (fun n => 6 * ((∑' p, w p) - ∑ p ∈ band n, w p)) atTop (𝓝 0) := by
    have h : Tendsto (fun n => ∑ p ∈ band n, w p) atTop (𝓝 (∑' p, w p)) :=
      hw.hasSum.comp band_tendsto
    simpa only [sub_self,mul_zero] using
      ((tendsto_const_nhds (x:=∑' p, w p)).sub h).const_mul 6
  have e : TendstoUniformly (fun n t => partialWave (A t) n) ψ atTop := by
    refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
    filter_upwards [hl.eventually (gt_mem_nhds (show 0 < ε^2 by positivity))] with n hn t
    have v := (hw.sub (hs t)).sum_le_tsum (band n) (fun p _ => sub_nonneg.mpr (hb t p))
    rw [Finset.sum_sub_distrib,hw.tsum_sub (hs t)] at v
    have b : dist (ψ t) (partialWave (A t) n)^2 < ε^2 := by
      rw [u]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith only [v]) (by norm_num)) hn
    nlinarith only [b,hε,dist_nonneg (x:=ψ t) (y:=partialWave (A t) n)]
  refine ⟨ψ,e.continuous ?_,hr,e,he⟩
  exact Eventually.of_forall (fun n => continuous_finset_sum (band n)
    (fun p _ => (hc p).smul continuous_const))

#print axioms uniform_wave_limit
end ADM.Quantum.HalfFock.ColouredCubic
