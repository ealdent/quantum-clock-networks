import GowdyChargeBase

/-! # Binomial weights and the tridiagonal differential identity -/

noncomputable section
namespace ADM.Gowdy.VolumeUV.Charged
open Weyl (phase)
open Complex (I)
open scoped Topology
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 3000

private theorem root_mul (j k : ℕ) :
    Mode.root j * Mode.root k = Mode.root (j*k) := by
  simp only [Mode.root,Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg j),Complex.ofReal_mul]

private theorem coeff_step (d j : ℕ) :
    Mode.root (j+1+d) * coeff d j = Mode.root (j+1) * coeff d (j+1) := by
  have hb := Nat.choose_mul_succ_eq (j+d) d
  rw [show j+d+1-d = j+1 by omega,show j+d+1 = j+1+d by omega,
    Nat.mul_comm _ (j+1+d),Nat.mul_comm _ (j+1)] at hb
  rw [coeff,coeff,root_mul,root_mul,hb]

theorem link_coeff_lower (d j : ℕ) :
    link d j * coeff d (j-1) = (j:ℂ) * coeff d j := by
  cases j with
  | zero => simp [link,Mode.root_zero]
  | succ j =>
    rw [Nat.succ_sub_one,link,mul_assoc,coeff_step,← mul_assoc,Mode.root_sq]

theorem link_coeff_upper (d j : ℕ) :
    link d (j+1) * coeff d (j+1) = ((j:ℂ)+1+d) * coeff d j := by
  rw [link,mul_comm (Mode.root (j+1)),mul_assoc,← coeff_step,← mul_assoc,Mode.root_sq]
  push_cast
  rfl

/-- A geometric series with the charge-dependent weights obeys the row
equation, including the boundary at zero occupation and zero ratio. -/
theorem weighted_deriv (d j : ℕ) {A R : ℝ → ℂ} {b : ℝ} {L U D V : ℂ}
    (hA : HasDerivAt A ((D + ((d:ℂ)+1)*U*R b) * A b) b)
    (hR : HasDerivAt R (L + V*R b + U*(R b)^2) b) :
    let y := fun i => coeff d i * A b * R b ^ i
    HasDerivAt (fun t => coeff d j * A t * R t ^ j)
      (L * (link d j * y (j-1)) + U * (link d (j+1) * y (j+1)) +
        (D+(j:ℂ)*V) * y j) b := by
  dsimp only
  refine ((hA.const_mul (coeff d j)).fun_mul (hR.fun_pow j)).congr_deriv ?_
  rw [← mul_assoc (link d j),← mul_assoc (link d j),link_coeff_lower,
    ← mul_assoc (link d (j+1)),← mul_assoc (link d (j+1)),link_coeff_upper]
  cases j with
  | zero => simp; ring
  | succ j =>
    simp only [Nat.cast_succ,Nat.add_sub_cancel,pow_succ]
    ring

#print axioms link_coeff_lower
#print axioms link_coeff_upper
#print axioms weighted_deriv

end ADM.Gowdy.VolumeUV.Charged
