import Charts

/- A small slide of space changes a function that varies by an exact amount. -/
namespace Slides
open Set Filter Charts
open scoped Topology ContDiff NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {X : Type*} [TopologicalSpace X] [T2Space X] {n : WithTop ℕ∞} {A : Set (OpenPartialHomeomorph X E)} {c : OpenPartialHomeomorph X E} {K : Set E}

/-- One small slide in the direction `v`, by the amount `u`. -/
theorem slide (one : 1 ≤ n) (a : Atlas A n) (hc : Fits A n c) {u : E → ℝ} (hu : ContDiff ℝ n u) (hK : IsCompact K) (KT : K ⊆ c.target) (h : ∀ y ∉ K, u y = 0) {L : ℝ≥0} (hL : LipschitzWith L u) {v : E} (small : L * ‖v‖ < 1) :
    ∃ φ : X ≃ₜ X, Move A n φ ∧ (∀ p ∈ c.source, φ p ∈ c.source ∧ c (φ p) = c p + u (c p) • v) ∧ ∀ p ∉ c.source, φ p = p := by
  obtain ⟨ψ, hψ⟩ := push hL small
  have i : Inside K ψ := fun y hy => by rw [hψ, h y hy, zero_smul, add_zero]
  refine ⟨carry c ψ i hK KT, carry_move a hc i hK KT (push_smooth one hu hL small hψ), fun p hp => ?_, fun p hp => if_neg hp⟩
  have t := i.into KT (c.map_source hp)
  have e : carry c ψ i hK KT p = c.symm (ψ (c p)) := lay_on ψ hp
  rw [e, c.right_inv t]
  exact ⟨c.map_target t, hψ _⟩

/-- **The path of slides.** Let `N` be a straight function `ℓ` in the chart, and let the slides go along a direction in which it grows at the rate one. Then the slide by the amount `r` changes `N` by exactly `r` times the chosen amount. -/
theorem slides (one : 1 ≤ n) (a : Atlas A n) (hc : Fits A n c) {u : E → ℝ} (hu : ContDiff ℝ n u) (hK : IsCompact K) (KT : K ⊆ c.target) (h : ∀ y ∉ K, u y = 0) {L : ℝ≥0} (hL : LipschitzWith L u)
    {N : X → ℝ} {ℓ : E →L[ℝ] ℝ} {v : E} (hv : ℓ v = 1) (hN : ∀ p ∈ c.source, ℓ (c p) = N p) :
    ∃ φ : ℝ → X ≃ₜ X, Path A n φ ∧ ∀ᶠ r in 𝓝 (0 : ℝ), ∀ p, N (φ r p) = N p + r * lift c u p := by
  have dec : ∀ r : ℝ, ∃ ψ : E ≃ₜ E, (|r| * (L * ‖v‖) < 1 → ∀ y, ψ y = y + (r * u y) • v) ∧ (¬ |r| * (L * ‖v‖) < 1 → ψ = Homeomorph.refl E) := fun r => by
    by_cases s : |r| * (L * ‖v‖) < 1
    · obtain ⟨ψ, hψ⟩ := push hL (v := r • v) (by rw [norm_smul, Real.norm_eq_abs]; linarith [mul_left_comm (L : ℝ) |r| ‖v‖])
      exact ⟨ψ, fun _ y => by rw [hψ, smul_smul, mul_comm], fun q => absurd s q⟩
    · exact ⟨_, fun q => absurd q s, fun _ => rfl⟩
  choose ψ hψ hψ' using dec
  have i : ∀ r, Inside K (ψ r) := fun r y hy => by
    by_cases s : |r| * (L * ‖v‖) < 1
    · rw [hψ r s, h y hy, mul_zero, zero_smul, add_zero]
    · rw [hψ' r s]; rfl
  have sm : ∀ r, ContDiff ℝ n (ψ r) ∧ ContDiff ℝ n (ψ r).symm := fun r => by
    by_cases s : |r| * (L * ‖v‖) < 1
    · exact push_smooth one hu hL (v := r • v) (by rw [norm_smul, Real.norm_eq_abs]; linarith [mul_left_comm (L : ℝ) |r| ‖v‖]) fun y => by rw [hψ r s, smul_smul, mul_comm]
    · rw [hψ' r s]; exact ⟨contDiff_id, contDiff_id⟩
  have ev : ∀ᶠ r in 𝓝 (0 : ℝ), |r| * (L * ‖v‖) < 1 := by
    have : Tendsto (fun r : ℝ => |r| * (L * ‖v‖)) (𝓝 0) (𝓝 0) := by simpa using (continuous_abs.tendsto (0 : ℝ)).mul_const (L * ‖v‖)
    exact this.eventually_lt_const one_pos
  obtain ⟨δ, δ0, hδ⟩ := Metric.eventually_nhds_iff.mp ev
  have near : ∀ r, |r| < δ → |r| * (L * ‖v‖) < 1 := fun r hr => hδ (by rwa [Real.dist_eq, sub_zero])
  refine ⟨fun r => carry c (ψ r) (i r) hK KT, ⟨fun p => ?_, fun r => carry_move a hc (i r) hK KT (sm r), ⟨_, hK.image_of_continuousOn (c.continuousOn_symm.mono KT), fun r p hp => lay_off (i r) hp⟩, δ, δ0, fun d hd d' hd' r hr y hy hp => ?_⟩, ?_⟩
  · show lay c (ψ 0) p = p
    by_cases s : p ∈ c.source
    · rw [lay_on _ s, hψ 0 (by rw [abs_zero, zero_mul]; exact one_pos), zero_mul, zero_smul, add_zero, c.left_inv s]
    · exact if_neg s
  · refine lay_smooth a hc i hK KT (fun z => ?_) hd hd' hy hp
    have e : (fun q : ℝ × E => ψ q.1 q.2) =ᶠ[𝓝 (r, z)] fun q => q.2 + (q.1 * u q.2) • v := by
      filter_upwards [(continuous_abs.comp continuous_fst).continuousAt.preimage_mem_nhds (Iio_mem_nhds hr)] with q hq using hψ q.1 (near _ hq) _
    exact ((contDiff_snd.add ((contDiff_fst.mul (hu.comp contDiff_snd)).smul contDiff_const)).contDiffAt).congr_of_eventuallyEq e
  · filter_upwards [ev] with r s p
    show N (lay c (ψ r) p) = _
    by_cases hp : p ∈ c.source
    · have t := (i r).into KT (c.map_source hp)
      rw [lay_on _ hp, ← hN _ (c.map_target t), c.right_inv t, hψ r s, map_add, map_smul, hv, hN p hp, smul_eq_mul, mul_one, show lift c u p = u (c p) from if_pos hp]
    · rw [show lay c (ψ r) p = p from if_neg hp, show lift c u p = 0 from if_neg hp, mul_zero, add_zero]

#print axioms slide
#print axioms slides
end Slides
