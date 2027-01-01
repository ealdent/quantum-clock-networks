import TorusMotionGaugeTest
import TorusMotionIdentityVector
import TorusMotionLocal

/-! # Divergence estimates for the shifted momentum wave

In the exact centred flux equation the momentum and the inverse metric
are coefficients. On a fibre of `waveQ` only those two coefficients move. -/
noncomputable section
namespace ADM.Quantum.Motion
open Filter TorusSpace
open scoped Topology
open TorusAtlas (Atlas)
open TorusLapse (Cap)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c m n : ℝ} {A P : Tensor R}

private theorem center_contract (f : R) : L (LatticeExact.center f) ≤ L f := by
  apply le_of_sq_le_sq _ (L_nonneg _)
  rw [L_sq, L_sq, ← sq, ← sq]
  have h := TorusStaticKin.residual_identity (0 : R) f
  have sn (x : R) : (-x)^2 = x^2 := by ring
  rw [zero_sub, zero_sub, sn, sn, map_zero, map_neg] at h
  linarith only [h, sq_nonneg (avg f)]

private theorem source_entry (hp : ∀ x, Cap x P n) (X : Tensor R) (a : I) :
    L (vectorSource P X a) ≤ 27 * n * G X := by
  have hn := (abs_nonneg _).trans (hp 0 0 0)
  have h₁ := (center_contract _).trans ((gauge_pair_cap hp (dT chart a X)).trans
    (mul_le_mul_of_nonneg_left (M_d X a) (by positivity)))
  have h₂ : L (crossGrad P X a) ≤ 3 * (3 * (n * G X)) := by
    refine gauge_L_sum fun i => gauge_L_sum fun j => ?_
    exact (L_mul (f := P i j) (fun x => hp x i j) _).trans
      (mul_le_mul_of_nonneg_left ((L_tensor (dT chart i X) a j).trans (M_d X i)) hn)
  unfold vectorSource
  refine (gauge_L_sub _ _).trans ?_
  rw [L_smul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith only [h₁, h₂]

private theorem source_bound (ha : ∀ x, Cap x A m) (hp : ∀ x, Cap x P n) (X : Tensor R) :
    W (applyVec A (vectorSource P X)) ≤ 243 * m * n * G X := by
  have hm := (abs_nonneg _).trans (ha 0 0 0)
  rw [show 243 * m * n * G X = 3 * (3 * (m * (27 * n * G X))) by ring]
  refine gauge_W_entries fun i => gauge_L_sum fun j => ?_
  exact (L_mul (f := A i j) (fun x => ha x i j) _).trans
    (mul_le_mul_of_nonneg_left (source_entry hp X j) hm)

private theorem inverse_cap (u : Atlas s c) :
    ∀ᶠ d in 𝓝 (center s), ∀ x, Cap x (g (u.core d)).b 2 := by
  filter_upwards [q_small u (by norm_num : (0 : ℝ) < 1 / 256000)] with d hd
  exact gauge_entry (m := 1 / 64000) (by norm_num) (gauge_inverse hd)

/-- Smallness is relative to the first spatial derivatives of the position wave. -/
theorem divergence_small (u : Atlas s c) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ d in 𝓝 (center s), W (divT chart (waveP u d)) ≤ ε * G (waveQ d) := by
  filter_upwards [u.near, inverse_cap u, P_small u (show 0 < ε / 243 by positivity)]
    with d hd hb hp
  rw [divergence_wave hd, W_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1/2)]
  exact (mul_le_mul_of_nonneg_left (source_bound hb hp (waveQ d))
    (by norm_num : (0 : ℝ) ≤ 1/2)).trans_eq (by ring)

private theorem source_sub (P Q X : Tensor R) :
    vectorSource (P - Q) X = vectorSource P X - vectorSource Q X := by
  funext i
  simp only [vectorSource, sub_pair, LatticeExact.center, map_sub, sub_smul, crossGrad,
    Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, smul_sub]
  abel

private theorem source_split (A B P Q X : Tensor R) :
    applyVec A (vectorSource P X) - applyVec B (vectorSource Q X) =
      applyVec (A - B) (vectorSource P X) + applyVec B (vectorSource (P - Q) X) := by
  rw [source_sub]
  funext i
  simp only [applyVec, Pi.sub_apply, Pi.add_apply, sub_mul, mul_sub, Finset.sum_sub_distrib]
  abel

/-- Both momenta may vary freely. Only the position wave is held fixed. -/
theorem divergence_diff (u : Atlas s c) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ p in 𝓝 (center s, center s), waveQ p.1 = waveQ p.2 →
      W (divT chart (waveP u p.1 - waveP u p.2)) ≤ K * ‖p.1 - p.2‖ * G (waveQ p.2) := by
  obtain ⟨B, hB, hb⟩ := b_lip u
  obtain ⟨D, hD, hp⟩ := P_lip u
  have h₁ := (continuous_fst.tendsto (center s, center s)).eventually
    (u.near.and (P_small u one_pos))
  have h₂ := (continuous_snd.tendsto (center s, center s)).eventually
    (u.near.and (inverse_cap u))
  refine ⟨243 / 2 * (B + 2 * D), by positivity, ?_⟩
  filter_upwards [h₁, h₂, hb, hp] with p h₁ h₂ hb hp hw
  have hdiv (S T : Tensor R) : divT chart (S - T) = divT chart S - divT chart T := by
    funext i
    simp only [divT, Pi.sub_apply, map_sub, Finset.sum_sub_distrib]
  have half_sub (v w : Vec R) : (1/2 : ℝ) • v - (1/2 : ℝ) • w = (1/2 : ℝ) • (v - w) :=
    (smul_sub _ v w).symm
  rw [hdiv, divergence_wave h₁.1, divergence_wave h₂.1, hw, half_sub, source_split,
    W_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1/2)]
  have h := (W_add _ _).trans (add_le_add (source_bound hb h₁.2 (waveQ p.2))
    (source_bound h₂.2 hp (waveQ p.2)))
  exact (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 1/2)).trans_eq (by ring)

#print axioms divergence_small
#print axioms divergence_diff
end ADM.Quantum.Motion
