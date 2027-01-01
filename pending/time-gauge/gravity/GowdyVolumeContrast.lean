import GowdyVolumeContrastUniform
import GowdyVolumeContrastError
import GowdyVolumeContrastBounds

/-! # A two-preparation contrast at fixed field mesh

The same time window works for all nonempty spatial lattices. Both
preparations use the same physical operators and the same spectral
parameter equal to the number of sites.
-/

noncomputable section
namespace ADM.Gowdy.VolumeContrast
open Filter Set VolumeGraph VolumeRotor VolumeTrial VolumeAccel
open VolumePhase (μ action)
open VolumeProp (Model U)
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1500000
set_option maxRecDepth 3400
set_option synthInstance.maxHeartbeats 380000
set_option synthInstance.maxSize 3600

private theorem scalar_contrast {p u dp du D t η hbar : ℝ}
    (hp : |p - dp / 2 * t^2| ≤ D * |t| * t^2)
    (hu : |u - du / 2 * t^2| ≤ D * |t| * t^2)
    (h₁ : dp = hbar^2 / η^2) (h₂ : du ≤ 0)
    (hs : 2 * D * |t| ≤ hbar^2 / (4*η^2)) :
    u + hbar^2 / (4*η^2) * t^2 ≤ p := by
  have he : dp = 4 * (hbar^2 / (4*η^2)) := by rw [h₁]; ring
  rw [he] at hp
  linarith only [(abs_le.mp hp).1, (abs_le.mp hu).2,
    mul_le_mul_of_nonneg_right hs (sq_nonneg t),
    mul_nonpos_of_nonpos_of_nonneg h₂ (sq_nonneg t)]

variable {m : ℕ} [NeZero m] {η hbar : ℝ}

/-- The original-minus-moving action difference for the pinned state
exceeds the uniform one by a positive quadratic amount off zero. -/
theorem contrast (hm : 3 ≤ m) (hη : 0 < η) (hℏ : 0 < hbar) (δ : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ (N : ℕ) [NeZero N] (t : ℝ), |t| ≤ r →
      gap N m δ η hbar (state N m 0 0 hbar) t + hbar^2 / (4*η^2) * t^2 ≤
      gap N m δ η hbar (state N m 2 2 hbar) t := by
  let D := remainder m δ η hbar
  have hD : 0 < D := remainder_pos _ _ _ _
  refine ⟨min 1 (hbar^2 / (4*η^2) / (2*D)), by positivity, ?_⟩
  intro N _ t ht
  have ht1 := (le_abs_self t).trans (ht.trans (min_le_left _ _))
  have hs : 2 * D * |t| ≤ hbar^2 / (4*η^2) :=
    (le_div_iff₀' (by positivity : 0 < 2*D)).mp (ht.trans (min_le_right _ _))
  exact scalar_contrast
    (gap_remainder (δ := δ) (η := η) (hbar := hbar)
      (state N m 2 2 hbar) (state_norm N m 2 2 hbar) ht1)
    (gap_remainder (δ := δ) (η := η) (hbar := hbar)
      (state N m 0 0 hbar) (state_norm N m 0 0 hbar) ht1)
    (pinned_kick hm hη δ hbar) uniform_kick hs

#print axioms contrast

end ADM.Gowdy.VolumeContrast
