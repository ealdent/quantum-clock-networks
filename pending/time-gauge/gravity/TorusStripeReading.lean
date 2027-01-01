import TorusStripeGauge

/-! # The shift and homogeneous shear are forced at the initial instant -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Stripe
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1300000
variable {s H p : ℝ} {u : Atlas s (-4*H)} {d : State} {z : Q}

open Helix (constField eval_constField anisotropy)

theorem rate_axis (p : ℝ) :
    frame (rate p) 0 0 = constField (2 * factor p * mass p / 3) := by
  rw [rate,map_add,map_smul,map_smul,frame_axis,frame_mode]
  apply eval_ext; intro x
  simp [block,map_smul,map_ofNat]
  ring

theorem rate_wave (p : ℝ) :
    frame (rate p) 1 1 - frame (rate p) 2 2 = (4 * factor p) • wave p := by
  rw [rate,map_add,map_smul,map_smul,frame_axis,frame_mode]
  apply eval_ext; intro x
  simp [block,map_smul]
  ring

variable (hd : Ball s u.t (data s H p)) (hp : SmallWave p) (b : Gauge u)
include hd hp

theorem lapse_eq (x : Point) :
    H * eval x (b.N (data s H p)) = factor p := by
  rw [(gauge hd hp b).1,lapse,eval_constField]
  exact mul_div_cancel₀ _ (branch u)

theorem shift_nonzero (hne : p ≠ 0) : b.shift (data s H p) ≠ 0 := by
  rw [(gauge hd hp b).2]
  exact shift_ne hne

theorem mean_motion :
    avg (b.speed (data s H p) 0 0) = 2 * factor p * mass p / 3 := by
  rw [speed hd hp b,rate_axis,Helix.mean_const]

theorem motion_pos (hne : p ≠ 0) (x : Point) : 0 < eval x (b.speed (data s H p) 0 0) := by
  rw [speed hd hp b,rate_axis,eval_constField]
  exact div_pos (mul_pos (mul_pos zero_lt_two (factor_pos p)) (mass_pos hne)) (by norm_num)

theorem homogeneous (hne : p ≠ 0) :
    0 < avg (b.metric (data s H p) 0 0 - (2:ℝ) • u.q (data s H p) 0 0) := by
  rw [b.advance,Pi.add_apply,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,
    Pi.smul_apply,add_sub_cancel_left,map_smul,smul_eq_mul,mean_motion hd hp b]
  exact mul_pos (Real.exp_pos _) (div_pos
    (mul_pos (mul_pos zero_lt_two (factor_pos p)) (mass_pos hne)) (by norm_num))

#print axioms shift_nonzero
#print axioms homogeneous

end ADM.Quantum.TorusAtlas.Stripe
