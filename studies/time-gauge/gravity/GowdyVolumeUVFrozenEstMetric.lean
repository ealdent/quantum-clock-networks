import GowdyVolumeUVFrozenEst
import GowdyVolumeUVSpinMetric

/-! # Quadratic real deficits for frozen oscillator rays

Both phases are retained. The motion of a vacuum spinor therefore has
a summable envelope for its complex overlap and its real deficit.
-/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Frozen
open Weyl (phase phase_norm)
open VolumePhase (phase_lipschitz)
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 650000
open Filter
open scoped Topology

theorem vacuum_metric (g t u : ℝ) (hg : |g| ≤ 1) {x y : Labels}
    (hx : x.val = spinor g t vacLabel.val) (hy : y.val = spinor g u vacLabel.val) :
    let z := ⟪ray x,ray y⟫_ℂ
    ‖z - 1‖ ≤ 128 * |g|^2 * |t-u| ∧ 1 - z.re ≤ 128 * |g|^2 * |t-u|^2 := by
  by_cases h : g = 0
  · subst g
    have he : x = y := by
      apply Subtype.ext
      rw [hx,hy]
      simp [spinor,slow,gap]
    subst y
    simp [inner_self_eq_norm_sq_to_K,ray_norm]
  have hN : 1 ≤ |g|⁻¹ := one_le_inv₀ (abs_pos.mpr h) |>.mpr hg
  have h₀ : ‖(conj x.val.1 * y.val.1 - conj x.val.2 * y.val.2)⁻¹‖ ≤ 1 := by
    rw [← ray_inner]
    exact (norm_inner_le_norm _ _).trans_eq (by rw [ray_norm,ray_norm,one_mul])
  obtain ⟨h₁,h₂⟩ := vacuum_norm g t hg
  obtain ⟨h₃,h₄⟩ := vacuum_velocity g t u hg
  rw [← hx] at h₁ h₂ h₃ h₄
  rw [← hy] at h₃ h₄
  have hD : (2:ℝ)/(|g|⁻¹)^2 = 2 * |g|^2 := by rw [inv_pow,div_inv_eq_mul]
  have hE : (2:ℝ)/|g|⁻¹ = 2 * |g| := div_inv_eq_mul _ _
  rw [← hD] at h₂ h₃
  rw [← hE] at h₄
  have hm := spin_metric x.property y.property h₀ (by norm_num : (1:ℝ) ≤ 2)
    hN h₁ h₂ h₃ h₄
  dsimp only
  rw [ray_inner]
  simpa only [show (8:ℝ)*2^4 / (|g|⁻¹)^2 = 128 * |g|^2 by
    rw [inv_pow,div_inv_eq_mul]; ring] using hm

theorem vacuum_rate_summable (k b : ℝ) :
    Summable (fun n : ℕ => |shearRate (omega k n) b|^2) := by
  refine (summable_sq.mul_left ((k * Real.exp (-b) / (8*Real.pi))^2)).congr ?_
  intro n
  rw [sq_abs,shearRate_omega]
  field_simp

/-- The weight and high-mode cutoff are independent of both times. -/
theorem vacuum_metric_modes (k b : ℝ) :
    ∃ w : ℕ → ℝ, Summable w ∧ (∀ n, 0 ≤ w n) ∧
    ∀ᶠ n : ℕ in atTop, ∀ (t u : ℝ) (x y : Labels),
      x.val = spinor (shearRate (omega k n) b) t vacLabel.val →
      y.val = spinor (shearRate (omega k n) b) u vacLabel.val →
      let z := ⟪ray x,ray y⟫_ℂ
      ‖z - 1‖ ≤ w n * |t-u| ∧ 1 - z.re ≤ w n * |t-u|^2 := by
  have hs := vacuum_rate_summable k b
  refine ⟨_,hs.mul_left 128,fun n => by positivity,?_⟩
  filter_upwards [hs.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one)] with n hn
  intro t u x y hx hy
  exact vacuum_metric _ t u ((sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
    (by rw [one_pow]; exact hn.le)) hx hy

#print axioms vacuum_metric
#print axioms vacuum_rate_summable
#print axioms vacuum_metric_modes

end ADM.Gowdy.VolumeUV.Frozen
