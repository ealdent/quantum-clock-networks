import GowdyVolumeContrastBase

/-! # Uniform cubic remainder of the uncut action contrast -/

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
open VolumeKickLimit (Second originalBound movingBound original_second moving_second)

def remainder (m : ℕ) (δ η hbar : ℝ) :=
  |originalBound m δ η hbar| + |movingBound m δ η hbar| + 1

theorem remainder_pos (m : ℕ) (δ η hbar : ℝ) : 0 < remainder m δ η hbar := by
  unfold remainder
  positivity

private theorem difference_bound {f g : ℝ → ℝ} {P Q t : ℝ}
    (hf : Second f P) (hg : Second g Q) (hz : f 0 = g 0) (ht : t ≤ 1) :
    |(f t - g t) - t * (deriv f 0 - deriv g 0)| ≤ (|P| + |Q| + 1) * t^2 := by
  have ha := hf.remainder (hf 0 zero_le_one).1.hasDerivAt ht
  have hb := hg.remainder (hg 0 zero_le_one).1.hasDerivAt ht
  have he : (f t - g t) - t * (deriv f 0 - deriv g 0) =
      (f t - f 0 - t * deriv f 0) - (g t - g 0 - t * deriv g 0) := by rw [hz]; ring
  rw [he]
  refine (abs_sub _ _).trans ((add_le_add ha hb).trans ?_)
  rw [mul_assoc, mul_assoc Q, ← sq, sq_abs, ← add_mul]
  exact mul_le_mul_of_nonneg_right
    ((add_le_add (le_abs_self P) (le_abs_self Q)).trans (le_add_of_nonneg_right zero_le_one))
    (sq_nonneg _)

variable {N m : ℕ} [NeZero N] [NeZero m] {δ η hbar : ℝ}
local notation "L" => lattice N m δ η hbar
local notation "A" => regulator N m δ η hbar
local notation "B" => VolumeMoving.physical L
local notation "v" => state N m 2 2 hbar
local notation "w" => state N m 0 0 hbar

theorem gap_remainder (x : fixed L) (hx : ‖x‖ = 1) {t : ℝ} (ht : t ≤ 1) :
    |gap N m δ η hbar x t - kickGap N m δ η hbar x / 2 * t^2| ≤
      remainder m δ η hbar * |t| * t^2 := by
  let D := remainder m δ η hbar
  let b := kickGap N m δ η hbar x
  let F (u : ℝ) := gap N m δ η hbar x u - b / 2 * u^2
  have hd (u : ℝ) : HasDerivAt F ((μ A x N u - μ B x N u) - u*b) u := by
    have hp : HasDerivAt (fun q : ℝ => b/2 * q^2) (u*b) u := by
      have hu : HasDerivAt (fun q : ℝ => q^2) (2*u) u := by
        simpa only [sq, one_mul, mul_one, ← two_mul] using (hasDerivAt_id' u).mul (hasDerivAt_id' u)
      exact (hu.const_mul (b/2)).congr_deriv (by ring)
    exact (gap_derivative x u).sub hp
  have hb (u : ℝ) (hu : u ∈ uIcc 0 t) : ‖deriv F u‖ ≤ D * t^2 := by
    rw [(hd u).deriv, Real.norm_eq_abs]
    have hut : |u| ≤ |t| := by
      simpa only [zero_sub, sub_zero, abs_neg] using abs_sub_left_of_mem_uIcc hu
    refine (difference_bound (original_second δ η hbar x hx) (moving_second δ η hbar x hx)
      (VolumeKick.initial_eq L x N) (hu.2.trans (max_le zero_le_one ht))).trans ?_
    have hs : u^2 ≤ t^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg u) hut 2
    exact mul_le_mul_of_nonneg_left hs (remainder_pos _ _ _ _).le
  have he := (convex_uIcc (0:ℝ) t).norm_image_sub_le_of_norm_deriv_le
    (f := F) (C := D * t^2) (fun u _ => (hd u).differentiableAt)
    hb left_mem_uIcc right_mem_uIcc
  have h₀ : F 0 = 0 := by simp only [F, gap_zero, zero_pow (by decide : (2:ℕ) ≠ 0),
    mul_zero, sub_zero]
  rw [h₀, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, mul_right_comm D] at he
  exact he

#print axioms remainder
#print axioms remainder_pos
#print axioms gap_remainder

end ADM.Gowdy.VolumeContrast
