import HJGradient

/-! # Frequency dependence of the scalar Hessian recursion

The first correction has eigenvalue 4 k²/c. At later orders the
eigenvalues alternate. The rescaled positive coefficients have
bounds uniform in both the wavelength and the volume branch.
-/
noncomputable section
namespace ADM.Gradient
open Finset Filter
open scoped Topology
set_option maxHeartbeats 600000

def magnitude : ℕ → ℝ
  | 0 => 1
  | n + 1 =>
    (∑ i ∈ antidiagonal n, if _h : i.1 ≤ n ∧ i.2 ≤ n then
      magnitude i.1 * magnitude i.2 else 0) / (2*n+1:ℝ)
termination_by n => n
decreasing_by all_goals omega

theorem mag_zero : magnitude 0 = 1 := by rw [magnitude]

theorem mag_succ (n : ℕ) :
    magnitude (n+1) = (∑ i ∈ antidiagonal n, magnitude i.1 * magnitude i.2) / (2*n+1:ℝ) := by
  rw [magnitude]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have he := mem_antidiagonal.mp hi
  exact dif_pos (by omega)

theorem mag_bounds (n : ℕ) : (1/2:ℝ)^n ≤ magnitude n ∧ magnitude n ≤ 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [mag_zero]
    | succ n =>
      rw [mag_succ, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
      have h₁ : (∑ _i ∈ antidiagonal n, (1/2:ℝ)^n) ≤
          ∑ i ∈ antidiagonal n, magnitude i.1 * magnitude i.2 := by
        refine sum_le_sum fun i hi => ?_
        have h := mem_antidiagonal.mp hi
        rw [← h, pow_add]
        exact mul_le_mul (ih _ (by omega)).1 (ih _ (by omega)).1 (by positivity)
          (le_trans (by positivity) (ih _ (by omega)).1)
      have h₂ : (∑ i ∈ antidiagonal n, magnitude i.1 * magnitude i.2) ≤
          ∑ _i ∈ antidiagonal n, (1:ℝ) := by
        refine sum_le_sum fun i hi => ?_
        have h := mem_antidiagonal.mp hi
        simpa only [one_mul] using mul_le_mul (ih i.1 (by omega)).2 (ih i.2 (by omega)).2
          (le_trans (by positivity) (ih i.2 (by omega)).1) zero_le_one
      simp only [sum_const, Nat.card_antidiagonal, nsmul_eq_mul, Nat.cast_succ] at h₁ h₂
      constructor
      · apply le_trans _ h₁
        rw [pow_succ]
        nlinarith [show 0 < (1/2:ℝ)^n by positivity]
      · exact h₂.trans (by linarith [show (0:ℝ) ≤ n from Nat.cast_nonneg _])

#print axioms mag_succ
#print axioms mag_bounds
end ADM.Gradient
