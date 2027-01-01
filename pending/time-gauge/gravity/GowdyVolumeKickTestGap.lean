import GowdyVolumeKickTestBase

/-! # The original clock advances farther on both sides of launch

The two velocities agree at launch, with derivative difference ℏ²/η².
The common drift adds the same linear term to each displacement.
-/

noncomputable section
namespace ADM.Gowdy.VolumeKickTest
open Filter Set MeasureTheory
open VolumeAdditive (action limit)
open VolumeSize (original shifted)
open VolumeRotor (lattice regulator)
open VolumeTrial (state state_norm)
open scoped Topology InnerProductSpace ENNReal
set_option maxHeartbeats 1100000
set_option maxRecDepth 3300
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 3400

variable {m : ℕ} [NeZero m] {δ η hbar : ℝ}
  (hm : 3 ≤ m) (hδ : 2 ≤ δ) (hη : 2 ≤ η)
local notation "O" => original m δ η hbar
local notation "M" => shifted m δ η hbar

include hm hδ hη

theorem gap_limit (hbar : ℝ) :
    Tendsto (fun t => (action (original m δ η hbar) t - action (shifted m δ η hbar) t) / t^2)
      (𝓝[≠] 0) (𝓝 (hbar^2 / (2 * η^2))) := by
  have hd (t : ℝ) := ((VolumeSize.near m δ η hbar).action_deriv t).sub
    ((VolumeSize.movingNear m δ η hbar).action_deriv t)
  have hg := (VolumeKickLimit.original_rate hbar hm hδ hη).sub
    (VolumeKickLimit.moving_rate (m := m) hbar hδ hη)
  rw [sub_zero] at hg
  have hz := VolumeKickLimit.initial_eq m δ η hbar
  rw [show hbar^2 / (2 * η^2) = hbar^2 / η^2 / 2 by ring]
  exact quadratic (f := fun t => action (original m δ η hbar) t - action (shifted m δ η hbar) t)
    (g := fun t => limit (original m δ η hbar) t - limit (shifted m δ η hbar) t)
    hd (by simp only [VolumeAdditive.action_zero, sub_self]) (sub_eq_zero.mpr hz) hg

variable (hℏ : 0 < hbar)
include hℏ

theorem gap_lower :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), hbar^2 / (4 * η^2) * t^2 < action O t - action M t := by
  have hp : 0 < η := by linarith
  have hk : hbar^2 / (4 * η^2) < hbar^2 / (2 * η^2) := by
    rw [show hbar^2 / (4 * η^2) = hbar^2 / (2 * η^2) / 2 by ring]
    exact half_lt_self (by positivity)
  filter_upwards [(gap_limit hm hδ hη hbar).eventually_const_lt hk,
    self_mem_nhdsWithin] with t ht hn
  exact (lt_div_iff₀ (sq_pos_of_ne_zero (show t ≠ 0 from hn))).mp ht

theorem strict : ∀ᶠ t in 𝓝[≠] (0:ℝ), action M t < action O t := by
  filter_upwards [gap_lower hm hδ hη hℏ] with t ht
  exact sub_pos.mp (lt_of_le_of_lt (by positivity) ht)

theorem radius :
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, t ≠ 0 → |t| < r → action M t < action O t := by
  obtain ⟨r, hr, ht⟩ := Metric.mem_nhdsWithin_iff.mp (strict hm hδ hη hℏ)
  refine ⟨r, hr, fun t hn htr => ht ⟨?_, hn⟩⟩
  simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using htr

#print axioms gap_limit
#print axioms gap_lower
#print axioms strict
#print axioms radius

end ADM.Gowdy.VolumeKickTest
