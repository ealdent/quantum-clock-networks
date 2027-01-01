import SliceLocalFormSpikes

/-! # Removing all uniformity in the resolution threshold -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace LocalForm
open TopologicalSpace

/-- Resolution d can be arbitrarily small at each fixed time before the
bound begins to hold. A pair costs strictly more than two such bounds. -/
theorem scarce {u : ℝ → ℝ → ℝ} {K : ℝ} {S : Set ℝ}
    (nonneg : ∀ t d, 0 ≤ u t d)
    (cost : ∀ r ∈ S, ∀ᶠ t : ℝ in 𝓝[≠] r, t ∈ S →
      K^2 < u r |t-r| * u t |t-r|)
    (small : ∀ r ∈ S, ∀ᶠ d : ℝ in 𝓝[>] 0, u r d ≤ K) :
    S.Countable := by
  have ex (r : ℝ) : ∃ b : ℝ, 0 < b ∧ (r ∈ S → ∀ d : ℝ, 0 < d → d < b → u r d ≤ K) := by
    by_cases hr : r ∈ S
    · obtain ⟨b,hb,hb'⟩ := Metric.mem_nhdsWithin_iff.mp (small r hr)
      refine ⟨b,hb,fun _ d hd hd' => hb' ⟨?_,hd⟩⟩
      rwa [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hd]
    exact ⟨1,one_pos,fun h => (hr h).elim⟩
  choose b hb he using ex
  refine (spikes_countable (fun r => (b r)⁻¹) S).mono ?_
  intro r hr
  refine ⟨hr,fun M => ?_⟩
  let N := max M 1
  have hN : 0 < N := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hl : ∀ᶠ t : ℝ in 𝓝[≠] r, |t-r| < min (b r) N⁻¹ := by
    have hlim : ContinuousAt (fun t : ℝ => |t-r|) r := by fun_prop
    exact (hlim.eventually (gt_mem_nhds
      (by simpa using lt_min (hb r) (inv_pos.mpr hN) : |r-r| < min (b r) N⁻¹))).filter_mono
      nhdsWithin_le_nhds
  filter_upwards [cost r hr,hl,self_mem_nhdsWithin] with t ht hd hne ht'
  have hp := abs_pos.mpr (sub_ne_zero.mpr (show t ≠ r from hne))
  obtain ⟨hrd,hnd⟩ := lt_min_iff.mp hd
  have h1 := he r hr _ hp hrd
  have h2 : b t ≤ |t-r| := by
    by_contra! hf
    apply (ht ht').not_ge
    rw [sq]
    exact mul_le_mul h1 (he t ht' _ hp hf) (nonneg _ _) ((nonneg _ _).trans h1)
  exact (le_max_left _ _).trans_lt ((lt_inv_comm₀ hN (hb t)).mpr (h2.trans_lt hnd))
#print axioms scarce

end LocalForm

end ADM.Slice
