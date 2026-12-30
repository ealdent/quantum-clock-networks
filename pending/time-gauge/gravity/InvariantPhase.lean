import InvariantPhaseSpatial
import InvariantPhaseKinetic

/-! # A spatially invariant sequence with exact mixed Hessian

At positive index the kinetic action is the same smeared volume at
every lapse. The waves themselves have a pointwise envelope of order n⁻².
-/
noncomputable section
namespace ADM.Quantum.InvariantPhase
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 170000
set_option maxHeartbeats 850000

theorem W_real (n : ℕ) (z : Q) : (W n).val z = (‖(W n).val z‖ : ℂ) := by
  rw [W_norm,W_apply,Complex.ofReal_add,Complex.ofReal_pow,Complex.ofReal_pow]

theorem difference_bound (m n : ℕ) (z : Q) :
    ‖(W m - W n).val z‖ ≤ (region.calculus.value z (metric.v*f))^2 := by
  rw [Submodule.coe_sub,Pi.sub_apply,W_real m z,W_real n z,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_le]
  constructor
  · linarith only [W_bound n z,norm_nonneg ((W m).val z)]
  · linarith only [W_bound m z,norm_nonneg ((W n).val z)]

theorem trial_bound (n : ℕ) (z : Q) :
    ‖(trial n).val z‖ ≤ (3*(n:ℝ)^2)⁻¹ * (region.calculus.value z (metric.v*f))^2 := by
  rw [trial,Submodule.coe_smul_of_tower,Pi.smul_apply,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (difference_bound (2*n) n z) (by positivity)

theorem trial_properties {n : ℕ} (hn : n ≠ 0) :
    (∀ X, D X (trial n) = 0) ∧ (∀ N M, S N M (trial n) = 0) ∧
    (∀ N, K N (trial n) = HJ.atom (smearedVolume N)) ∧
    ∀ z : Q, ‖(trial n).val z‖ ≤ (3*(n:ℝ)^2)⁻¹ * (region.calculus.value z (metric.v*f))^2 :=
  ⟨fun X => D_trial X n,fun N M => S_trial N M n,fun N => K_trial N hn,trial_bound n⟩

#print axioms W_real
#print axioms difference_bound
#print axioms trial_bound
#print axioms trial_properties
end ADM.Quantum.InvariantPhase
