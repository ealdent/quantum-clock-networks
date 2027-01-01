import HJScalePhase
import HJObstruction

/-! # Exact dilation of the entire coefficient function

The identity holds on all smooth configurations, before
linearization or restriction to tensor modes.
-/
noncomputable section
namespace ADM.Quantum.HJ
open TorusSpace Wheeler Gradient Finset
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 1100000

private def evalWave (z : Q) : Wave →ₗ[ℂ] ℂ where
  toFun p := p.val z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem amplitude_rec (c : ℝ) (z : Q) (n : ℕ) :
    ((n:ℂ)+1) * (amplitude c (n+1)).val z = Complex.I *
      ∑ i ∈ antidiagonal n, ((i.1:ℂ)+1) *
        (((correction c i.1).val z:ℂ) * (amplitude c i.2).val z) := by
  have e := congrArg (evalWave z) (HJExp.wave_step M seed (correction c) n)
  simp only [map_smul, map_sum, smul_eq_mul] at e
  simp only [show ∀ p : Wave, evalWave z p = p.val z from fun _ => rfl, M_apply] at e
  exact e

theorem amplitude_scaled (c s : ℝ) (z : Q) (n : ℕ) :
    (amplitude c n).val (rescale s z) =
      (Real.exp (2*s):ℂ)^n * (amplitude (moveBranch c s) n).val z := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [amplitude_zero, amplitude_zero, seed_apply, seed_apply, pow_zero, one_mul]
    | succ n =>
      apply mul_left_cancel₀ (HJExp.degree_ne n)
      rw [amplitude_rec, mul_left_comm ((n:ℂ)+1), amplitude_rec,
        mul_left_comm _ Complex.I, Finset.mul_sum _ _ ((Real.exp (2*s):ℂ)^(n+1))]
      congr 1
      refine sum_congr rfl fun i hi => ?_
      have e := mem_antidiagonal.mp hi
      rw [ih i.2 (by omega), correction_scaled, Complex.ofReal_mul, Complex.ofReal_pow,
        show n+1 = i.1+1+i.2 by omega, pow_add _ (i.1+1)]
      ring

theorem factor_scaled (c s : ℝ) (z : Q) :
    factor c (rescale s z) = factor c (rescale s background) * factor (moveBranch c s) z := by
  simp only [factor, moveBranch, finite_weight s _ volume_weight, Complex.ofReal_mul,
    ← Complex.exp_add]
  ring_nf

theorem state_scaled (c s : ℝ) (n : ℕ) (z : Q) :
    state c n (rescale s z) =
      factor c (rescale s background) * ((Real.exp (2*s):ℂ)^n *
        state (moveBranch c s) n z) := by
  rw [state, state, amplitude_scaled, factor_scaled]
  ring

#print axioms amplitude_rec
#print axioms amplitude_scaled
#print axioms factor_scaled
#print axioms state_scaled
end ADM.Quantum.HJ
