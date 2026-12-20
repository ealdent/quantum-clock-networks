import Formal.ClockWindowCertPowers

/-!
Propagate angular rounding through x^k/k!. On [0,4] both that
term and its derivative are bounded by the same finite table of
factorial inequalities. The case k = 0 has zero angular error.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.WindowCert
open Readout Resonance Register Offset Apparatus Grouped

variable {x y u v t ε δ s : ℝ} {z w a b : ℂ}

theorem powers {k : ℕ} (p : |x| ≤ 4) (q : |y| ≤ 4) :
    |x^(k+1)-y^(k+1)| ≤ (k+1:ℝ)*4^k*|x-y| := by
  induction k with
  | zero => simp
  | succ k ih =>
    have v : x^(k+1+1)-y^(k+1+1) = (x^(k+1)-y^(k+1))*x+y^(k+1)*(x-y) := by ring
    rw [v,Nat.cast_succ]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_pow]
    apply le_trans (add_le_add (mul_le_mul ih p (abs_nonneg _) (by positivity))
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) q _) (abs_nonneg _)))
    exact le_of_eq (by ring)

def coeff (k : ℕ) (x : ℝ) := x^k/k.factorial

theorem coeff_bound (k : ℕ) (h : |x| ≤ 4) (m : (4:ℝ)^k ≤ 81*k.factorial) :
    |coeff k x| ≤ 81 := by
  rw [coeff,abs_div,abs_pow,abs_of_nonneg (by positivity : (0:ℝ) ≤ k.factorial)]
  exact (div_le_iff₀ (by positivity)).mpr ((pow_le_pow_left₀ (abs_nonneg _) h _).trans m)

theorem coeff_error (k : ℕ) (p : |x| ≤ 4) (q : |y| ≤ 4)
    (m : ∀ i ≤ k, (4:ℝ)^i ≤ 81*i.factorial) :
    |coeff k x - coeff k y| ≤ 81*|x-y| := by
  cases k with
  | zero => simp [coeff]
  | succ k =>
    rw [coeff,coeff,← sub_div,abs_div,abs_of_nonneg (by positivity : (0:ℝ) ≤ (k+1).factorial)]
    apply (div_le_iff₀ (by positivity)).mpr
    refine (powers p q).trans ?_
    rw [Nat.factorial_succ]
    push_cast
    have g := mul_le_mul_of_nonneg_right (m k (by omega))
      (by positivity : (0:ℝ) ≤ (k+1:ℝ)*|x-y|)
    linarith

end ClockNetwork.WindowCert
