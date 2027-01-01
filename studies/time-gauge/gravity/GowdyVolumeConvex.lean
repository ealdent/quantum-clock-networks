import GowdyVolumeConvexRotor
import GowdyVolumeConvexBounds
import GowdyVolumeMovingMesh

/-! # Strict convexity and a quantitative displacement bound

For the moving-coordinate rotor on the physical cyclic subspace,
the mesh estimate bounds the initial slope of every secant interval.
Strict convexity upgrades this to a strict bound on the displacement.
The position-space first moment refers to the full signed-scale state.
-/
noncomputable section
namespace ADM.Gowdy.VolumeConvex
open VolumeRotor VolumeMoving
open VolumeGraph (square spacing spacing_pos square_inner fixed diff)
open scoped InnerProductSpace
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 3400
set_option maxRecDepth 3400

variable {N m : ℕ} [NeZero N] [NeZero m]

open History VolumeProp VolumeFlow VolumeTrace VolumeAccel Set
open VolumePhase (μ action)
open ArealFourier (fourier)
open VolumeGraph (meshGap meshGap_pos)
variable {δ η hbar w u : ℝ}
local notation "L" => lattice N m δ η hbar
local notation "B" => physical L

omit [NeZero m] in
private theorem labels (hd : 0 < δ) (hsmall : δ ≤ w)
    (hspan : 8*w ≤ (m:ℝ)*δ) : 3 ≤ m := by
  have hh : (3:ℝ) ≤ (m:ℝ) := (mul_le_mul_iff_left₀ hd).mp (by linarith)
  exact_mod_cast hh

variable (hw : 0 < w) (hu : 0 < u) (hh : u ≤ |hbar|) (hd : 0 < δ)
  (hsmall : δ ≤ w) (hspan : 8*w ≤ (m:ℝ)*δ)
include hw hu hh hd hsmall hspan

theorem physical_μ_lower (hN : 2 ≤ N) (v : fixed L) (k b : ℝ) :
    (N:ℝ)^2 * meshGap w u b * ‖v‖^2 / k^2 ≤ μ B v k b :=
  μ_lower (A := B) (b := b)
    (VolumeMoving.physical_mesh_lower δ η hbar b hw hu hh le_rfl hN hd hsmall hspan) v k

theorem physical_action_gap (hN : 3 ≤ N) {v : fixed L} {k b c : ℝ} (hk : k ≠ 0)
    (hv : v ≠ 0) (hbc : b < c) :
    (N:ℝ)^2 * meshGap w u b * ‖v‖^2 / k^2 * (c-b) < action B v k c - action B v k b :=
  strict_action_displacement hbc
    (physical_action_strict hN (labels hd hsmall hspan) hd.ne' (abs_pos.mp (hu.trans_le hh)) hk hv)
    (VolumeMoving.physical_mesh_lower δ η hbar b hw hu hh le_rfl (by omega) hd hsmall hspan)

variable {R : ℝ}

theorem physical_velocity_lower {X Z : Kin (fixed L)} (hN : 2 ≤ N) (a b : ℝ) (hR : 0 < R)
    (hz : TimesK Z X) (hx : Band R X) (hb : Band R Z) (hf : First (fourier X)) :
    (3/4 + (N:ℝ)^2 * meshGap w u b / R^2) * ‖X‖^2 ≤ deriv (clock B a X) b :=
  (physicalSplit L).clock_lower_band a b hR hz hx hb hf
    (mul_nonneg (sq_nonneg _) (meshGap_pos hw hu b).le)
    (VolumeMoving.physical_mesh_lower δ η hbar b hw hu hh le_rfl hN hd hsmall hspan)

theorem physical_clock_gap {X Z : Kin (fixed L)} (hN : 3 ≤ N) (a : ℝ) {b c : ℝ} (hbc : b < c) (hR : 0 < R)
    (hz : TimesK Z X) (hx : Band R X) (hb : Band R Z) (hf : First (fourier X)) (hne : X ≠ 0) :
    (3/4 + (N:ℝ)^2 * meshGap w u b / R^2) * ‖X‖^2 * (c-b) <
      clock B a X c - clock B a X b :=
  (physicalSplit L).strict_clock_displacement a hbc hR hz hx hb hf
    (physical_clock_strict hN (labels hd hsmall hspan) hd.ne' (abs_pos.mp (hu.trans_le hh))
      a hR.le hz hx hb hf hne)
    (mul_nonneg (sq_nonneg _) (meshGap_pos hw hu b).le)
    (VolumeMoving.physical_mesh_lower δ η hbar b hw hu hh le_rfl (by omega) hd hsmall hspan)

#print axioms physical_μ_lower
#print axioms physical_action_gap
#print axioms physical_velocity_lower
#print axioms physical_clock_gap

end ADM.Gowdy.VolumeConvex
