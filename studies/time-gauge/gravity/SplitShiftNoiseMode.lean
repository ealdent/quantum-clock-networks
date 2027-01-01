import SplitShiftNoiseSpatial
import SplitLongPhase
import SplitDispWaveOrthogonal
import SplitNyquistBase

/-! # Longitudinal cosine residual, uniform in the blend, phase, and momentum -/
noncomputable section
namespace ADM.Split.ShiftNoise
open SplitLimit SplitWick TorusSpace Finset SplitADM Repeat
open scoped BigOperators Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000

open Semi (displaced)
variable {n : ℕ}

open AxialLie (long symbol first_cos)
open Dispersion (cosProfile cosMode sinMode Nonalias)
open EvenNode (DB)
open ShiftFlow (strain)
open Filter

theorem mode {z : Raw n} (hz : AxialData.Flat z) (d r : ℝ) (k : ℤ) (δ : ℝ) (c : ℂ) :
    |d| * |symbol n k| ≤
      ‖Finite.embed (Semi.raw [DB r (long (cosProfile k δ))] d z 1 - c • (1 : Repeat.State))‖ := by
  by_cases hk : Nonalias n k
  · have h := component hz d r (long (cosProfile k δ)) c 0 0
    have hs : (strain n (long (cosProfile k δ)) 0 0)^2 =
        (4 * (symbol n k)^2) • (sinMode n k δ ^ 2) := by
      change (gridDiff n 0 r1 (cosMode n k δ) + gridDiff n 0 r1 (cosMode n k δ))^2 = _
      rw [first_cos]
      funext x
      simp only [Pi.pow_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hs, map_smul, smul_eq_mul, Dispersion.mean_sin_sq hk] at h
    apply (sq_le_sq₀ (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (norm_nonneg _)).mp
    rw [mul_pow, sq_abs, sq_abs]
    convert h using 1
    ring
  · have h := not_ne_iff.mp (mt (Dispersion.nonalias_iff n k).mpr hk)
    simp [AxialLie.symbol, h]

theorem mode_eventually (k : ℤ) {b : ℝ} (hb : b < |(k : ℝ)|) :
    ∀ᶠ n : ℕ in atTop, ∀ {z : Raw n}, AxialData.Flat z → ∀ (d r δ : ℝ) (c : ℂ),
      |d| * b ≤
        ‖Finite.embed (Semi.raw [DB r (long (cosProfile k δ))] d z 1 - c • (1 : Repeat.State))‖ := by
  have h : Tendsto (fun n => symbol n k) atTop (𝓝 (k : ℝ)) :=
    (Dispersion.centered_limit k).comp Dispersion.mesh_punctured
  filter_upwards [h.abs.eventually (lt_mem_nhds hb)] with n hn
  intro z hz d r δ c
  exact le_trans (mul_le_mul_of_nonneg_left (le_of_lt hn) (abs_nonneg d)) (mode hz d r k δ c)

#print axioms mode
#print axioms mode_eventually

end ADM.Split.ShiftNoise
