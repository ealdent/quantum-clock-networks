import GowdyVolumeUVLaw

/-! # Passing the short-time loss to the whole momentum distribution

A finite bound along any sequence approaching zero bounds the integral
of the pointwise rate by Fatou's lemma. This already forces divergence
when the rate has infinite integral. For integrable rates an eventual
majorant gives the exact limit by dominated convergence. -/
noncomputable section
namespace ADM.Gowdy.VolumeUVFullLaw
open MeasureTheory Filter Set
open scoped Topology ENNReal
set_option maxHeartbeats 590000

variable {y : ℝ → ℝ → ℝ} {w : ℝ → ℝ}

/-- A recurrent upper bound on the integrated loss bounds the mass of
the pointwise rate, without a uniform majorant. -/
theorem bound (hy : ∀ h, Integrable (y h) volume)
    (hn : ∀ h, ∀ᵐ k : ℝ, 0 ≤ y h k)
    (hlim : ∀ᵐ k : ℝ, Tendsto (fun h => y h k / |h|) (𝓝[≠] 0) (𝓝 (w k)))
    {M : ℝ} (hM : ∃ᶠ h : ℝ in 𝓝[≠] 0, (∫ k : ℝ, y h k) / |h| ≤ M) :
    (∫⁻ k : ℝ, ENNReal.ofReal (w k)) ≤ ENNReal.ofReal M := by
  obtain ⟨s, hs, hB⟩ := exists_seq_forall_of_frequently hM
  let F (n : ℕ) (k : ℝ) := y (s n) k / |s n|
  have hi (n : ℕ) : Integrable (F n) volume := (hy (s n)).div_const _
  have hf (n : ℕ) : 0 ≤ᵐ[volume] F n :=
    (hn (s n)).mono fun _ h => div_nonneg h (abs_nonneg _)
  have he : (fun k => ENNReal.ofReal (w k)) =ᵐ[volume]
      fun k => liminf (fun n => ENNReal.ofReal (F n k)) atTop := by
    filter_upwards [hlim] with k hk
    exact (ENNReal.tendsto_ofReal (hk.comp hs)).liminf_eq.symm
  rw [lintegral_congr_ae he]
  refine (lintegral_liminf_le' (fun n => (hi n).aemeasurable.ennreal_ofReal)).trans ?_
  refine liminf_le_of_frequently_le' (Frequently.of_forall fun n => ?_)
  rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (hf n)]
  apply ENNReal.ofReal_le_ofReal
  unfold F
  rw [integral_div]
  exact hB n

theorem infinite (hy : ∀ h, Integrable (y h) volume)
    (hn : ∀ h, ∀ᵐ k : ℝ, 0 ≤ y h k)
    (hw : ∀ᵐ k : ℝ, 0 ≤ w k) (hm : AEStronglyMeasurable w volume)
    (hlim : ∀ᵐ k : ℝ, Tendsto (fun h => y h k / |h|) (𝓝[≠] 0) (𝓝 (w k)))
    (hi : ¬Integrable w volume) :
    Tendsto (fun h => (∫ k : ℝ, y h k) / |h|) (𝓝[≠] 0) atTop := by
  refine tendsto_atTop.mpr fun M => ?_
  by_contra h
  have hB := bound hy hn hlim ((not_eventually.mp h).mono fun _ hm' => (lt_of_not_ge hm').le)
  exact hi ((lintegral_ofReal_ne_top_iff_integrable hm hw).mp
    (hB.trans_lt ENNReal.ofReal_lt_top).ne)

theorem finite (hy : ∀ h, Integrable (y h) volume)
    (hn : ∀ h, ∀ᵐ k : ℝ, 0 ≤ y h k)
    (hw : ∀ᵐ k : ℝ, 0 ≤ w k) (hm : AEStronglyMeasurable w volume)
    (hlim : ∀ᵐ k : ℝ, Tendsto (fun h => y h k / |h|) (𝓝[≠] 0) (𝓝 (w k)))
    (hi : Integrable w volume)
    (hbound : ∃ C : ℝ, ∀ᶠ h : ℝ in 𝓝[≠] 0, ∀ᵐ k : ℝ, y h k ≤ C * (w k * |h|)) :
    Tendsto (fun h => (∫ k : ℝ, y h k) / |h|) (𝓝[≠] 0) (𝓝 (∫ k : ℝ, w k)) := by
  obtain ⟨C, hC⟩ := hbound
  have hg : Integrable (fun k => |C| * w k) volume :=
    ⟨hm.const_mul _, (hi.const_mul _).2⟩
  simp_rw [← integral_div]
  refine tendsto_integral_filter_of_dominated_convergence (fun k => |C| * w k)
    (Eventually.of_forall fun h => ((hy h).div_const |h|).1) ?_ hg hlim
  filter_upwards [hC, eventually_mem_nhdsWithin] with h he hne
  have hp : 0 < |h| := abs_pos.mpr (mem_compl_singleton_iff.mp hne)
  filter_upwards [hn h, he, hw] with k hk hb hwk
  rw [Real.norm_of_nonneg (div_nonneg hk hp.le)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_abs_self C) hwk)
  rwa [div_le_iff₀ hp, mul_assoc]

#print axioms bound
#print axioms infinite
#print axioms finite

end ADM.Gowdy.VolumeUVFullLaw
