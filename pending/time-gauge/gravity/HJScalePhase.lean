import HJHomogeneous
import HJLinearResponse

/-! # Exact covariance of every phase coefficient

Under a spatial metric rescaling the phase obeys the same recursion
at a different value of c and a compensating power of the expansion
parameter. The two factors track the volume and curvature weights.
-/
noncomputable section
namespace ADM.Quantum.HJ
open TorusSpace Wheeler Gradient Finset
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 850000

theorem correction_branch (c t : ℝ) (n : ℕ) :
    correction (c * Real.exp t) n =
      Real.exp (-((2:ℝ)*n+1)*t) • correction c n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      rw [first_correction, first_correction, smul_smul]
      simp only [Nat.cast_zero, mul_zero, zero_add, neg_mul, one_mul, Real.exp_neg,
        div_eq_mul_inv, mul_inv_rev]
      ring_nf
    | succ n =>
      rw [correction_succ, correction_succ, smul_smul, Finset.smul_sum, Finset.smul_sum]
      refine sum_congr rfl fun i hi => ?_
      have e := mem_antidiagonal.mp hi
      rw [ih i.1 (by omega), ih i.2 (by omega), map_smul, map_smul,
        LinearMap.smul_apply, smul_smul, smul_smul]
      congr 1
      have h := congrArg (Nat.cast : ℕ → ℝ) e
      rw [Nat.cast_add] at h
      simp only [div_eq_mul_inv, mul_inv_rev, ← Real.exp_neg, Nat.cast_succ]
      have hexp : Real.exp (-t) * (Real.exp (-(2*(i.1:ℝ)+1)*t) *
          Real.exp (-(2*(i.2:ℝ)+1)*t)) =
          Real.exp (-(2*((n:ℝ)+1)+1)*t) := by
        rw [← Real.exp_add, ← Real.exp_add, ← h]
        ring_nf
      rw [← hexp]
      ring

def moveBranch (c s : ℝ) := c * Real.exp (3/2*s)

theorem correction_scaled (c s : ℝ) (z : Q) (n : ℕ) :
    (correction c n).val (rescale s z) =
    (Real.exp (2*s))^(n+1) * (correction (moveBranch c s) n).val z := by
  rw [finite_weight s z (a := correction c n) (system.phase_weight c n), moveBranch, correction_branch,
    Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, ← Real.exp_nat_mul,
    ← mul_assoc, ← Real.exp_add, Nat.cast_succ]
  unfold wt
  ring_nf

theorem volume_weight : scaleAt volume = (3/2:ℝ) • volume := by
  apply Subtype.ext
  funext z
  rw [volume, scaleAt_label]
  exact dilation_volume z

theorem scaled_critical (s c : ℝ) (n : ℕ) :
    momentumAt (rescale s background) (correction c n) = 0 :=
  zero_stays s background (system.phase_weight c n) (stationary c n)

#print axioms correction_branch
#print axioms correction_scaled
#print axioms volume_weight
#print axioms scaled_critical
end ADM.Quantum.HJ
