import GowdyVolumeUVRiemannTail

/-! # Continuum limit of perturbed frequency sums

The truncation error after normalization is at most `C/L`, uniformly in
the mesh. This yields a common limit of the partial integrals and the full
normalized sums even for signed samples. The limit is positive if the
continuous profile is nonnegative on the half-line and positive at zero. -/
noncomputable section
namespace ADM.Gowdy.VolumeUVRiemann
open Filter Finset Set
open scoped Topology
set_option maxHeartbeats 600000

private theorem glue {I U : ℕ → ℝ} {S : ℕ → ℕ → ℝ} {C : ℝ}
    (hb : ∀ L, Tendsto (S L) atTop (𝓝 (I L)))
    (he : ∀ L : ℕ, 0 < L → ∀ m : ℕ, 0 < m → |U m - S L m| ≤ C / L) :
    ∃ J : ℝ, Tendsto I atTop (𝓝 J) ∧ Tendsto U atTop (𝓝 J) ∧
      ∀ L : ℕ, 0 < L → |J - I L| ≤ C / L := by
  have hc : CauchySeq U := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    have hε' : 0 < ε/4 := by positivity
    obtain ⟨L, hL, hsmall⟩ := ((eventually_gt_atTop (0:ℕ)).and
      ((tendsto_const_div_atTop_nhds_zero_nat C).eventually_lt_const hε')).exists
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hb L) _ hε'
    have close (m : ℕ) (hm : max N 1 ≤ m) : dist (U m) (I L) < ε/2 := by
      have hp : 0 < m := le_trans (le_max_right _ _) hm
      refine (dist_triangle _ (S L m) _).trans_lt ?_
      have ht : dist (U m) (S L m) < ε/4 := by
        rw [Real.dist_eq]
        exact (he L hL m hp).trans_lt hsmall
      linarith only [ht, hN m (le_trans (le_max_left _ _) hm)]
    refine ⟨max N 1, fun m hm n hn => (dist_triangle_right _ _ (I L)).trans_lt ?_⟩
    linarith only [close m hm, close n hn]
  obtain ⟨J, hJ⟩ := cauchySeq_tendsto_of_complete hc
  have bound (L : ℕ) (hL : 0 < L) : |J - I L| ≤ C / L := by
    refine le_of_tendsto (hJ.sub (hb L)).abs ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm using he L hL m hm
  refine ⟨J, Metric.tendsto_nhds.mpr fun ε hε => ?_, hJ, bound⟩
  filter_upwards [eventually_gt_atTop (0:ℕ),
    (tendsto_const_div_atTop_nhds_zero_nat C).eventually_lt_const hε] with L hL hsmall
  rw [dist_comm, Real.dist_eq]
  exact (bound L hL).trans_lt hsmall

variable {f : ℝ → ℝ} {V : ℕ → ℕ → ℝ}

theorem limit_with_error (hf : Continuous f)
    (hlocal : ∀ L : ℕ, ∃ C : ℝ, ∀ m : ℕ, 0 < m → ∀ n : ℕ, n < L*m →
      |V m n - f (((n:ℝ)+1)/m)| ≤ C / m)
    {C : ℝ} (htail : ∀ m : ℕ, 0 < m → ∀ n : ℕ,
      |V m n| ≤ C * (m:ℝ)^2 / ((n:ℝ)+1)^2) :
    ∃ J : ℝ, Tendsto (fun L : ℕ => ∫ s in (0:ℝ)..(L:ℝ), f s) atTop (𝓝 J) ∧
      Tendsto (fun m : ℕ => (∑' n, V m n) / m) atTop (𝓝 J) ∧
      ∀ L : ℕ, 0 < L → |J - ∫ s in (0:ℝ)..(L:ℝ), f s| ≤ C / L :=
  glue (S := fun L m => (∑ n ∈ Finset.range (L*m), V m n) / m)
    (fun L => perturbed_block hf L (hlocal L))
    (fun _ hL m hm => tail (htail m hm) hL hm)

theorem limit (hf : Continuous f) (hpos : 0 < f 0)
    (hnonneg : ∀ s : ℝ, 0 ≤ s → 0 ≤ f s)
    (hlocal : ∀ L : ℕ, ∃ C : ℝ, ∀ m : ℕ, 0 < m → ∀ n : ℕ, n < L*m →
      |V m n - f (((n:ℝ)+1)/m)| ≤ C / m)
    (htail : ∃ C : ℝ, ∀ m : ℕ, 0 < m → ∀ n : ℕ,
      |V m n| ≤ C * (m:ℝ)^2 / ((n:ℝ)+1)^2) :
    ∃ J : ℝ, 0 < J ∧ Tendsto (fun L : ℕ => ∫ s in (0:ℝ)..(L:ℝ), f s) atTop (𝓝 J) ∧
      Tendsto (fun m : ℕ => (∑' n, V m n) / m) atTop (𝓝 J) := by
  obtain ⟨_, hC⟩ := htail
  obtain ⟨J, hI, hsum, _⟩ := limit_with_error hf hlocal hC
  have hp : 0 < ∫ s in (0:ℝ)..1, f s :=
    intervalIntegral.integral_pos zero_lt_one hf.continuousOn
      (fun x hx => hnonneg x hx.1.le) ⟨0, ⟨le_rfl, zero_le_one⟩, hpos⟩
  refine ⟨J, hp.trans_le (ge_of_tendsto hI ?_), hI, hsum⟩
  filter_upwards [eventually_ge_atTop (1:ℕ)] with L hL
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable 0 1) (hf.intervalIntegrable 1 (L:ℝ))]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg
    (by exact_mod_cast hL) (fun x hx => hnonneg x (zero_le_one.trans hx.1)))

#print axioms limit_with_error
#print axioms limit

end ADM.Gowdy.VolumeUVRiemann
