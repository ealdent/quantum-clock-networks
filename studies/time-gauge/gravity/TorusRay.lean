import TorusRayConcentration

/-! # A single neutral approximate eigenstate sequence for a whole class of symbols -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Ray
open Filter MeasureTheory Set
open scoped Topology Real ContDiff BigOperators ComplexConjugate InnerProductSpace ENNReal
set_option synthInstance.maxHeartbeats 245000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000
open LatticeCharge (Site)
open TorusQuantum (Mode Occ)
open TorusSpace
variable {S : Finset Site}
variable (z : Mode S → ℂ) (hz : ∀ i, ‖z i‖ = 1)
include hz

/-- Here sqrt n is the coherent radius of each retained mode. Projection
    permits simultaneous concentration of invariant symbols at a full orbit,
    without requiring any one non-invariant coordinate to concentrate. -/
theorem packet_limit (f : (Mode S → ℂ) → ℝ) (hf : Measurable f) {C : ℝ}
    (hb : ∀ y, |f y| ≤ C) (hi : ∀ j : I, Invariant (component j) (cylinder f)) (L : ℝ)
    (hl : Tendsto (fun w : ℝ × (Mode S → ℂ) => f (w.1 • w.2)) (atTop ×ˢ 𝓝 z) (𝓝 L)) :
    Tendsto (fun n => ‖physical (cylinder f) (cylinder_measurable hf) (cylinder_bound hb) hi
      (packet z n) - (L : ℂ) • packet z n‖) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h := (missProb_limit z hz f hf hi L hl (half_pos hε)).const_mul ((C+|L|)^2)
  rw [mul_zero] at h
  have hp : 0 < ε^2 - (ε/2)^2 := by nlinarith [sq_pos_of_pos hε]
  filter_upwards [h.eventually (gt_mem_nhds hp)] with n hn
  have hs := deviation (cylinder f) (cylinder_measurable hf) (cylinder_bound hb) hi L (ε/2)
    (packet z n) (packet_unit z hz n)
  rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  have hlt : (ε/2)^2 + (C + |L|)^2 * missProb f hf L (ε/2) (packet z n) < ε^2 := by
    exact add_lt_of_lt_sub_left hn
  exact lt_of_pow_lt_pow_left₀ 2 hε.le (lt_of_le_of_lt hs hlt)

/-- The vectors depend only on S and z. The bound, limit and observable
    can all be chosen after the state sequence. -/
theorem concentration :
    ∃ ψ : ℕ → ↥neutral, (∀ n, ‖ψ n‖ = 1) ∧
    ∀ (f : (Mode S → ℂ) → ℝ) (hf : Measurable f) {C : ℝ} (hb : ∀ y, |f y| ≤ C)
      (hi : ∀ j : I, Invariant (component j) (fun y : AllMode → ℂ => f (y ∘ embed S)))
      (L : ℝ), Tendsto (fun w : ℝ × (Mode S → ℂ) => f (w.1 • w.2))
        (atTop ×ˢ 𝓝 z) (𝓝 L) →
      Tendsto (fun n => ‖physical (fun y => f (y ∘ embed S))
        (hf.comp (marginal (embed S)).measurable) (fun y => hb (y ∘ embed S)) hi (ψ n) -
          (L : ℂ) • ψ n‖) atTop (𝓝 0) := by
  refine ⟨packet z,packet_unit z hz,?_⟩
  intro f hf C hb hi L hl
  exact packet_limit z hz f hf hb hi L hl

#print axioms packet_limit
#print axioms concentration
end ADM.Quantum.AntiWick.Infinite.Ray
