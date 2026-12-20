import Formal.ClockWindowCertFactorial

/-!
The real coefficients at a shifted cell use the four-cycle of
multiplication by I. Separate the error at the cell origin from
the error in the scaled powers, including their final rounding.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.WindowCert
open Readout Resonance Register Offset Apparatus Grouped

variable {x y u v t ε δ s : ℝ} {z w a b : ℂ}

def signedPart (a : ℂ) (k : ℕ) := (a * Complex.I^k).re

theorem part_bound (a : ℂ) (k : ℕ) : |signedPart a k| ≤ ‖a‖ := by
  refine (Complex.abs_re_le_norm _).trans ?_
  simp

theorem part_error (k : ℕ) (a b : ℂ) :
    |signedPart a k - signedPart b k| ≤ ‖a-b‖ := by
  simpa [signedPart,sub_mul] using part_bound (a-b) k

theorem power_error {k : ℕ} (p : |x| ≤ 4) (q : |y| ≤ 4)
    (m : ∀ i ≤ k, (4:ℝ)^i ≤ 81*i.factorial) (h : |x-y| ≤ 5*ε)
    (r : |coeff k y-v| ≤ ε) :
    |coeff k x-v| ≤ (5*81+1)*ε := by
  linarith [abs_sub_le (coeff k x) (coeff k y) v,coeff_error k p q m]

theorem signed_error {k : ℕ} (p : |x| ≤ 4) (q : |y| ≤ 4)
    (m : ∀ i ≤ k, (4:ℝ)^i ≤ 81*i.factorial) (h : |x-y| ≤ 5*ε)
    (r : |coeff k y-v| ≤ ε) (d : ‖cis t - z‖ ≤ u) (g : u ≤ 1) :
    |signedPart (cis t) k * coeff k x - signedPart z k * v| ≤
      u*81 + 2*((5*81+1)*ε) := by
  have e : ‖z‖ ≤ 2 := by linarith [norm_le_norm_add_norm_sub (cis t) z,unit t]
  have b := power_error p q m h r
  have l := (part_error k (cis t) z).trans d
  have j := coeff_bound k p (m k le_rfl)
  rw [show signedPart (cis t) k * coeff k x - signedPart z k * v =
      (signedPart (cis t) k-signedPart z k)*coeff k x +
      signedPart z k*(coeff k x-v) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul l j (abs_nonneg _) ((abs_nonneg _).trans l))
    (mul_le_mul ((part_bound _ _).trans e) b (abs_nonneg _) (by norm_num))

end ClockNetwork.WindowCert
