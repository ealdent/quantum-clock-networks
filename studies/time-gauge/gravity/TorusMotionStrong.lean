import TorusMotionStrongPoint
import TorusMotionJoint

/-! # Strong momentum estimates near the homogeneous centre

The bounds hold on neighborhoods of a point and a pair, respectively.
The difference is measured by the free waves at the second endpoint. -/
noncomputable section
namespace ADM.Quantum.Motion
open Filter TorusSpace
open scoped Topology ContDiff
open TorusAtlas (Atlas)
open Real (exp sqrt)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c K : ℝ} {u : Atlas s c}

/-- A single constant bounds the scale, its reciprocal, and the local
Lipschitz constant of the coefficient of the free momentum. -/
private theorem scale_bounds (s K : ℝ) :
    ∃ A : ℝ, K ≤ A ∧
      (∀ᶠ d in 𝓝 (center s), exp (-(2*d.1)) ≤ A ∧ exp (2*d.1) ≤ A) ∧
      (∀ᶠ p in 𝓝 (center s, center s),
        |exp (-(2*p.1.1)) - exp (-(2*p.2.1))| ≤ A * ‖p.1 - p.2‖) := by
  let σ (d : Input) := exp (-(2*d.1))
  let τ (d : Input) := exp (2*d.1)
  have hσ : ContDiffAt ℝ 1 σ (center s) := by unfold σ; fun_prop
  have hτ : ContinuousAt τ (center s) := by unfold τ; fun_prop
  obtain ⟨D, U, hU, hL⟩ := hσ.exists_lipschitzOnWith
  let r := max (σ (center s)) (τ (center s))
  let A := max (max K (D : ℝ)) (r + 1)
  have hk : K ≤ A := (le_max_left _ _).trans (le_max_left _ _)
  have hd : (D : ℝ) ≤ A := (le_max_right _ _).trans (le_max_left _ _)
  have ha : r < A := (lt_add_one r).trans_le (le_max_right _ _)
  refine ⟨A, hk, ?_, ?_⟩
  · have hs : σ (center s) < A := (le_max_left _ _).trans_lt ha
    have ht : τ (center s) < A := (le_max_right _ _).trans_lt ha
    filter_upwards [hσ.continuousAt.eventually (gt_mem_nhds hs),
      hτ.eventually (gt_mem_nhds ht)] with d h₁ h₂
    exact ⟨le_of_lt h₁, le_of_lt h₂⟩
  · rw [nhds_prod_eq]
    filter_upwards [prod_mem_prod hU hU] with p hp
    have h := hL.dist_le_mul _ hp.1 _ hp.2
    rw [Real.dist_eq, dist_eq_norm] at h
    exact h.trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _))

/-- The full momentum wave is controlled by the free waves. Recovering
free momentum from the excess costs the H² norm of position. On each
fixed-wave fibre the full momentum wave varies Lipschitz continuously
with a constant proportional to the wave size. -/
theorem strong (h : StrongData u K) (hk : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧
      (∀ᶠ d in 𝓝 (center s), M (waveP u d) ≤ C * waveSize d ∧
        M (freeP d) ≤ C * (sqrt (excess u d) + H2 (waveQ d))) ∧
      (∀ᶠ p in 𝓝 (center s, center s), waveQ p.1 = waveQ p.2 → freeP p.1 = freeP p.2 →
        M (waveP u p.1 - waveP u p.2) ≤ C * ‖p.1 - p.2‖ * waveSize p.2) := by
  obtain ⟨A, hka, hr, hdr⟩ := scale_bounds s K
  have hk₀ := zero_lt_one.trans_le hk
  have ha := hk₀.trans_le hka
  have ht := h.coeff (1/72) (by norm_num)
  have hq := (low_tendsto s).eventually (q_small u (by norm_num : (0 : ℝ) < 1/256000))
  have hb : ∀ᶠ d in 𝓝 (center s), M (waveP u d) ≤ 8 * A * waveSize d := by
    filter_upwards [u.near, hr, ht, h.source, h.div] with d hd hrd htd hs hw
    exact Strong.point hd hka hrd.1 htd hs hw
  have hp : 8 * A ≤ 8*A + 288*A^2 := le_add_of_nonneg_right (by positivity)
  have hf : 74 * A * K ≤ 8*A + 288*A^2 := by
    linarith only [mul_le_mul_of_nonneg_left hka ha.le, ha, sq_nonneg A]
  refine ⟨8*A + 288*A^2, by positivity, ?_, ?_⟩
  · filter_upwards [u.near, hr, ht, hq, h.absorbed, h.source, hb] with d hd hrd htd hqd had hs hbd
    have hn : 0 ≤ H2 (waveQ d) :=
      add_nonneg (add_nonneg (M_nonneg _) (G_nonneg _)) (J_nonneg _)
    have he := Strong.recover hk₀ hd had hqd htd hs
    refine ⟨hbd.trans (mul_le_mul_of_nonneg_right hp (add_nonneg hn (M_nonneg _))), ?_⟩
    exact (Strong.free hd hrd.2 he).trans
      (mul_le_mul_of_nonneg_right hf (add_nonneg (Real.sqrt_nonneg _) hn))
  · filter_upwards [continuousAt_fst.eventually u.near, continuousAt_snd.eventually u.near,
      continuousAt_fst.eventually ht, continuousAt_snd.eventually hb, hdr, h.coeff_diff,
      h.source_diff, h.div_diff] with p hd' hd htd hbd hrd hc hs hw hX hV
    exact Strong.difference hd' hd hV hka hrd htd hc (hs hX) (hw hX) hbd

#print axioms strong
end ADM.Quantum.Motion
