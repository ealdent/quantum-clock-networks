import OscillatorApproxWeak

/-! # Uniform accuracy of the conditional probabilities -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator.Approx
open TorusSpace Filter Axis Profile
open scoped InnerProductSpace ComplexConjugate Topology ContDiff
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2200

open Readout

private theorem projector_contract {v : Space} (hv : v ≠ 0) (ψ : Space) :
    ‖projector v ψ‖ ≤ ‖ψ‖ := by
  by_cases h : ψ = 0
  · simp [h]
  have a := (probability_range hv h).2
  rw [probability,div_le_one (by positivity)] at a
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp a

/-- A uniform bound for all rank-one outcomes, with no factor depending
on the measurement vector or the norm of the finite approximation. -/
theorem born_bound {v : Space} (hv : v ≠ 0) (F T : Space) (hT : 1 ≤ ‖T‖) :
    |probability v F - probability v T| ≤ 4 * ‖F - T‖ := by
  let a (ψ : Space) := ‖projector v ψ‖ / ‖ψ‖
  have apos (ψ : Space) : 0 ≤ a ψ := by unfold a; positivity
  have unit (ψ : Space) : a ψ ≤ 1 := by
    by_cases h : ψ = 0
    · simp [a,h]
    exact (div_le_one (norm_pos_iff.mpr h)).mpr (projector_contract hv ψ)
  have rep (ψ : Space) : a ψ * ‖ψ‖ = ‖projector v ψ‖ := by
    by_cases h : ψ = 0
    · simp [h]
    exact div_mul_cancel₀ _ (norm_ne_zero_iff.mpr h)
  have e : (a F - a T) * ‖T‖ =
      a F * (‖T‖ - ‖F‖) + (‖projector v F‖ - ‖projector v T‖) := by
    rw [mul_sub,rep,←rep T]
    ring
  have g : |‖T‖ - ‖F‖| ≤ ‖F-T‖ := by rw [abs_sub_comm]; exact abs_norm_sub_norm_le _ _
  have d : |a F - a T| ≤ 2*‖F-T‖ := by
    apply (le_mul_of_one_le_right (abs_nonneg _) hT).trans
    rw [show |a F - a T| * ‖T‖ = |(a F - a T) * ‖T‖| by
      rw [abs_mul,abs_of_nonneg (norm_nonneg _)],e]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg (apos F),two_mul]
    refine add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (unit _)).trans g) ?_
    apply (abs_norm_sub_norm_le _ _).trans
    rw [←map_sub]
    exact projector_contract hv _
  rw [probability,probability,←div_pow,←div_pow]
  change |(a F)^2-(a T)^2| ≤ _
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (apos F) (apos T))]
  have b : a F + a T ≤ 2 := by linarith [unit F,unit T]
  apply (mul_le_mul b d (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)).trans
  linarith

theorem packet_lower (m c : ℝ) (σ₀ σ : R) : 1 ≤ ‖packet m c σ₀ σ‖ := by
  have b := norm_inner_le_norm (𝕜 := ℂ) (embed 1) (packet m c σ₀ σ)
  rwa [packet_overlap,norm_one,embed_one,one_mul] at b

theorem packet_bound (m c : ℝ) (σ₀ σ : R) (F : Space) (f : R) (z : ℂ) :
    |probability (probe z f) F - readings m c σ₀ σ f z| ≤
      4 * ‖F - state m c σ₀ σ (embed (1 + field σ₀))‖ := by
  rw [←packet_state]
  exact born_bound (probe_ne _ _) _ _ (packet_lower m c σ₀ σ)

#print axioms born_bound
#print axioms packet_lower
#print axioms packet_bound
end ADM.Quantum.HalfFock.Oscillator.Approx
