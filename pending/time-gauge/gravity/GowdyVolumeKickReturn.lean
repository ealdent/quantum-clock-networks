import GowdyVolumeKickDrift

/-! # Return coefficient of two centred momentum differences

For three or more residues the displacements of length two cannot
return to the origin. The two returning paths give equal contributions. -/
noncomputable section
namespace ADM.Gowdy.VolumeKick
open VolumeRotor VolumeGraph VolumeAccel VolumeTrial
open VolumeProp (U)
open VolumePhase (μ)
open scoped InnerProductSpace
set_option maxHeartbeats 450000
set_option maxRecDepth 3250
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 3400

variable {N m : ℕ} [NeZero N] [NeZero m] {δ η : ℝ} (hbar : ℝ)
local notation "A" => lattice N m δ η hbar
local notation "v₀" => state N m δ η hbar

variable {x : Space N m}

private theorem return_coefficient (z w : ℂ) :
    -Complex.I*z * (-Complex.I*z * (0-w) - -Complex.I*z * (w-0)) = 2*z^2*w := by
  linear_combination -2*z^2*w * Complex.I_sq

theorem Pinned.return_value (h : Pinned x) (hm : 3 ≤ m) (i : ZMod N) :
    square ((A).M i) x 0 = ((2 * factor N η hbar ^ 2 : ℝ) : ℂ) * x 0 := by
  let u : Config N m := kick i (0,1)
  have hn : ((2 : ℕ) : ZMod m) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) hm
  have hu : u+u ≠ 0 := by
    intro he
    apply hn
    simpa [u,kick_apply,one_add_one_eq_two] using
      congrArg (fun c : Config N m => (c i).2) he
  have hp : x (u+u) = 0 := Classical.byContradiction fun hx => hu (h _ hx)
  have hh : x (-u-u) = 0 := by
    rw [show -u-u = -(u+u) by abel]
    exact Classical.byContradiction fun hx => hu (neg_eq_zero.mp (h _ hx))
  rw [square,(M_sa δ η hbar i).star_eq,ContinuousLinearMap.mul_apply]
  simp only [M_apply,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_pow]
  rw [zero_add u,zero_sub u,sub_self u,neg_add_cancel u,hp,hh]
  exact return_coefficient _ _

private theorem inner_at_zero (h : Pinned x) {y : Space N m} {c : ℝ}
    (he : y 0 = (c:ℂ) * x 0) :
    (⟪x,y⟫_ℂ).re = c * ‖x‖^2 := by
  have hh : ⟪x,y⟫_ℂ = ⟪x,(c:ℂ) • x⟫_ℂ := by
    rw [PiLp.inner_apply,PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hz : x j = 0
    · rw [hz,inner_zero_left,inner_zero_left]
    rw [h j hz,PiLp.smul_apply,smul_eq_mul,he]
  rw [hh,inner_smul_right,Complex.re_ofReal_mul]
  exact congrArg (c * ·) (inner_self_eq_norm_sq (𝕜 := ℂ) x)

theorem Pinned.bare_mean (h : Pinned x) (hm : 3 ≤ m) (hx : ‖x‖ = 1) :
    mean (bare A) x = (2 * Real.pi * spacing N) * ((N:ℝ) * (2 * factor N η hbar ^ 2)) := by
  have he (i : ZMod N) :
      (⟪x,square ((A).M i) x⟫_ℂ).re = 2 * factor N η hbar ^ 2 := by
    rw [inner_at_zero h (h.return_value (δ := δ) (η := η) hbar hm i),hx,one_pow,mul_one]
  rw [mean,bare,ContinuousLinearMap.smul_apply,← Complex.coe_smul,inner_smul_right,
    Complex.re_ofReal_mul,ContinuousLinearMap.sum_apply,inner_sum,Complex.re_sum]
  simp only [he,Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul]

#print axioms Pinned.return_value
#print axioms Pinned.bare_mean

end ADM.Gowdy.VolumeKick
