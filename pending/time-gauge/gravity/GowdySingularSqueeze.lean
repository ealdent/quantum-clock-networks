import GowdySingularMode

/-! # The shrinking position row forces unbounded squeezing

The scaled transfer preserves oriented area. Its conjugate row and
both Bogoliubov coefficients must diverge at each fixed frequency. -/
noncomputable section
namespace ADM.Gowdy.Singular
open UV Filter Set
open scoped Topology
set_option maxHeartbeats 780000

theorem area_lower (M : Step) (hd : M.det = 1) : 1 ≤ M.position * M.velocity := by
  have he : M.position * M.velocity = M.det^2 + (M.a*M.c+M.b*M.d)^2 := by
    unfold Step.position Step.velocity Step.det
    ring
  rw [he,hd,one_pow]
  exact le_add_of_nonneg_right (sq_nonneg _)

variable {k s : ℝ} (hk : 0 < k) (hs : 0 < s)
include hk hs

theorem scaled_velocity :
    Tendsto (fun t => (scaled k s t).velocity) (𝓝[>] 0) atTop := by
  have hp : Tendsto (fun t => (scaled k s t).position) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨scaled_position k s,
      eventually_mem_nhdsWithin.mono fun _ ht => position_pos hk hs ht⟩
  refine tendsto_atTop_mono' _ ?_ hp.inv_tendsto_nhdsGT_zero
  filter_upwards [self_mem_nhdsWithin] with t ht
  change (scaled k s t).position⁻¹ ≤ _
  rw [← one_div,div_le_iff₀ (position_pos hk hs ht),mul_comm]
  exact area_lower _ (scaled_det hk hs ht)

theorem beta_diverges :
    Tendsto (fun t => ‖(scaled k s t).beta‖) (𝓝[>] 0) atTop := by
  refine tendsto_atTop.2 fun B => ?_
  filter_upwards [(scaled_velocity hk hs).eventually (eventually_ge_atTop (4*B^2+2)),
    self_mem_nhdsWithin] with t hv ht
  have he := (scaled k s t).beta_energy
  rw [scaled_det hk hs ht] at he
  change 4 * B ^ 2 + 2 ≤ (scaled k s t).velocity at hv
  unfold Step.velocity at hv
  apply le_of_sq_le_sq _ (norm_nonneg _)
  linarith only [he,hv,sq_nonneg (scaled k s t).a,sq_nonneg (scaled k s t).b]

theorem alpha_diverges :
    Tendsto (fun t => ‖(scaled k s t).alpha‖) (𝓝[>] 0) atTop := by
  refine tendsto_atTop_mono' _ ?_ (beta_diverges hk hs)
  filter_upwards [self_mem_nhdsWithin] with t ht
  have he := (scaled k s t).canonical_relation
  rw [scaled_det hk hs ht] at he
  exact le_of_sq_le_sq (by linarith only [he]) (norm_nonneg _)

theorem paired_overlap_zero :
    Tendsto (fun t => 1 / ‖(scaled k s t).alpha‖) (𝓝[>] 0) (𝓝 0) := by
  simpa only [one_div] using (alpha_diverges hk hs).inv_tendsto_atTop

#print axioms scaled_velocity
#print axioms beta_diverges
#print axioms alpha_diverges
#print axioms paired_overlap_zero
end ADM.Gowdy.Singular
