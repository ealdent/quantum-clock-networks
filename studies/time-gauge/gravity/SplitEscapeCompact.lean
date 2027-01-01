import SplitEscapeTests

/-! # Compactness of tested amplitudes without a bound on the spectral parameter -/
noncomputable section
namespace ADM.Split.Escape
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

theorem compact (c z : ℕ → ℂ)
    (hc : ∃ C : ℝ, ∀ᶠ j in atTop, ‖c j‖ ≤ C)
    (hd : ∃ D : ℝ, ∀ᶠ j in atTop, ‖z j * c j‖ ≤ D)
    (h : ∀ (p : ℕ → ℕ), Tendsto p atTop atTop → ∀ a b : ℂ,
      Tendsto (c ∘ p) atTop (𝓝 a) → Tendsto (z ∘ p) atTop (𝓝 b) → a = 0) :
    Tendsto c atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := hc
  obtain ⟨D,hD⟩ := hd
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  simp only [dist_zero_right]
  by_contra hf
  have hu : ∃ᶠ j in atTop, ε ≤ ‖c j‖ := by
    intro hl
    exact hf (hl.mono fun _ h => lt_of_not_ge h)
  let S := Metric.closedBall (0:ℂ) C ∩ {w : ℂ | ε ≤ ‖w‖}
  have hS : IsCompact S := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_norm)
  let w (j : ℕ) := (c j,z j * c j)
  have hw : ∃ᶠ j in atTop, w j ∈ S ×ˢ Metric.closedBall (0:ℂ) D := by
    refine (hu.and_eventually (hC.and hD)).mono ?_
    rintro j ⟨hj,h₁,h₂⟩
    exact ⟨⟨by simpa [Metric.mem_closedBall,w] using h₁,hj⟩,
      by simpa [Metric.mem_closedBall,w] using h₂⟩
  obtain ⟨⟨a,b⟩,ha,p,hp,ht⟩ := (hS.prod (isCompact_closedBall _ _)).tendsto_subseq' hw
  have hn : a ≠ 0 := norm_pos_iff.mp (hε.trans_le ha.1.2)
  have he : Tendsto (c ∘ p) atTop (𝓝 a) := (continuous_fst.tendsto _).comp ht
  have hd' : Tendsto (fun i => z (p i) * c (p i)) atTop (𝓝 b) := (continuous_snd.tendsto _).comp ht
  have hz : Tendsto (z ∘ p) atTop (𝓝 (b/a)) := by
    refine (hd'.div he hn).congr' ?_
    filter_upwards [he.eventually_ne hn] with i hi
    exact mul_div_cancel_right₀ _ hi
  exact hn (h p hp.tendsto_atTop a (b/a) he hz)

#print axioms compact

end ADM.Split.Escape
