import GowdyVolumeKickLimit

/-! # Raw action differences on a common physical grid

The two representations use the same cyclic Hilbert space. Preparation
widths affect the state alone and may differ from the physical mesh.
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

def gap (N m : ℕ) [NeZero N] [NeZero m] (δ η hbar : ℝ)
    (x : fixed (lattice N m δ η hbar)) (t : ℝ) :=
  action (regulator N m δ η hbar) x N t -
    action (VolumeMoving.physical (lattice N m δ η hbar)) x N t

def kickGap (N m : ℕ) [NeZero N] [NeZero m] (δ η hbar : ℝ)
    (x : fixed (lattice N m δ η hbar)) :=
  deriv (μ (regulator N m δ η hbar) x N) 0 -
    deriv (μ (VolumeMoving.physical (lattice N m δ η hbar)) x N) 0

variable {N m : ℕ} [NeZero N] [NeZero m] {δ η hbar : ℝ}
local notation "L" => lattice N m δ η hbar
local notation "A" => regulator N m δ η hbar
local notation "B" => VolumeMoving.physical L
local notation "v" => state N m 2 2 hbar
local notation "w" => state N m 0 0 hbar

theorem gap_zero (x : fixed L) : gap N m δ η hbar x 0 = 0 := by
  rw [gap, VolumePhase.action_zero, VolumePhase.action_zero, sub_self]

theorem gap_derivative (x : fixed L) (t : ℝ) :
    HasDerivAt (gap N m δ η hbar x) (μ A x N t - μ B x N t) t :=
  (VolumePhase.action_deriv A x N t).sub (VolumePhase.action_deriv B x N t)

private theorem model_formula {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (D : VolumeGraph.Lattice N E) (x : fixed D)
    (hd : ⟪x.val, P D (C D 0 x.val) - C D 0 (P D x.val)⟫_ℂ = 0) :
    deriv (μ (physical D) x N) 0 - deriv (μ (VolumeMoving.physical D) x N) 0 =
      2 * (mean (growing D) x.val - mean (VolumeMoving.V D) x.val) / (N:ℝ)^2 := by
  have he : mean (numerator (physical D) 0) x = 2 * mean (growing D) x.val := by
    change (⟪x.val, (numerator (physical D) 0 x : E)⟫_ℂ).re = _
    rw [physical_acceleration, Real.exp_zero, one_pow, mul_one, inner_add_right,
      inner_smul_right, hd, mul_zero, add_zero, ← Complex.coe_smul, inner_smul_right,
      Complex.re_ofReal_mul, mean]
  have hv := (fibre_rate (physical D) N 0 0 x
    ((physicalExpansion D).derivative 0).differentiableAt).div_const ((N:ℝ)^2)
  rw [VolumeProp.self, he] at hv
  have hh : mean (VolumeMoving.physicalV D) x = mean (VolumeMoving.V D) x.val := by
    change (⟪x.val,(VolumeMoving.physicalV D x : E)⟫_ℂ).re = _
    rw [VolumeMoving.physicalV_apply]
    rfl
  have hm := (VolumeMoving.physicalSplit D).μ_derivative x N 0
  rw [VolumeProp.self, mul_zero, Real.exp_zero, mul_one, hh] at hm
  have hu : HasDerivAt (μ (physical D) x N) (2 * mean (growing D) x.val / (N:ℝ)^2) 0 := hv
  rw [hu.deriv, hm.deriv, ← sub_div, mul_sub]

theorem kick_formula (x : fixed L)
    (hd : ⟪x.val, P L (C L 0 x.val) - C L 0 (P L x.val)⟫_ℂ = 0) :
    kickGap N m δ η hbar x =
      2 * (mean (growing L) x.val - mean (VolumeMoving.V L) x.val) / (N:ℝ)^2 :=
  model_formula L x hd

theorem pinned_kick (hm : 3 ≤ m) (hη : 0 < η) (δ hbar : ℝ) :
    kickGap N m δ η hbar (state N m 2 2 hbar) = hbar^2 / η^2 := by
  have hp := VolumeKick.state_pinned (N := N) (m := m) hbar le_rfl le_rfl
  let D := lattice N m δ η hbar
  let x := (state N m 2 2 hbar).val
  have he : mean (growing D) x = mean (VolumeKick.bare D) x := by
    unfold D x
    rw [mean, hp.growing hbar, mean]
  have hu : mean (VolumeMoving.V D) x = 0 := by
    unfold D x
    rw [mean, hp.moving hbar, inner_zero_right, Complex.zero_re]
  rw [kick_formula (δ := δ) (η := η) (hbar := hbar)
    (state N m 2 2 hbar) (hp.drift (δ := δ) (η := η) hbar)]
  change 2 * (mean (growing D) x - mean (VolumeMoving.V D) x) / (N:ℝ)^2 = _
  rw [he, hu, sub_zero]
  unfold D x
  rw [hp.bare_mean hbar hm (state_norm N m 2 2 hbar), factor, spacing]
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hπ := Real.pi_pos
  field_simp

#print axioms gap
#print axioms kickGap
#print axioms gap_zero
#print axioms gap_derivative
#print axioms kick_formula
#print axioms pinned_kick

end ADM.Gowdy.VolumeContrast
