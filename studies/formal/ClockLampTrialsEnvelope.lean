import Formal.ClockLampTrialsPairs

/-!
Use a positive and a negative exponential envelope for
the failure of a difference of empirical means. Each
has expectation at most exp(−nδ²).
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampTrials
open Readout Resonance Register Offset Apparatus Grouped

open Real
variable {p q δ : ℝ} {n : ℕ} {u v : ℝ → ℝ}
variable (h : p ∈ Set.Icc (0:ℝ) 1) (k : q ∈ Set.Icc (0:ℝ) 1)

theorem raw (h : p ∈ Set.Icc (0:ℝ) 1) (r : ℝ) : moment p r ≤ exp (p*r+r^2/8) := by
  have u : centered p r * exp (p*r) = moment p r := by
    unfold centered moment
    rw [add_mul,mul_assoc,mul_assoc (1-p),← exp_add,← exp_add,
      show r*(1-p)+p*r = r by ring,show r*(-p)+p*r = 0 by ring,exp_zero]
    ring
  rw [← u,add_comm (p*r),exp_add]
  exact mul_le_mul_of_nonneg_right (hoeffding h r) (exp_pos _).le

include h k

theorem bound (r b : ℝ) (n : ℕ) :
    average p q (fun x => exp (r*x+b)) n 0 ≤ exp (b+n*((p-q)*r+r^2/4)) := by
  have m : moment p r * moment q (-r) ≤ exp ((p-q)*r+r^2/4) := by
    apply (mul_le_mul (raw h r) (raw k (-r)) (pos k _).le (exp_pos _).le).trans_eq
    rw [← exp_add]
    congr 1
    ring
  rw [exponential,mul_zero,zero_add,exp_add b,exp_nat_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_pos (pos h _) (pos k _)).le m n)
    (exp_pos _).le

omit h k in
def envelope (n : ℕ) (p q δ r z : ℝ) :=
  exp (r*z - n*((p-q)*r+2*δ^2))

theorem envelope_bound {r : ℝ} (w : r^2 = 4*δ^2) (n : ℕ) :
    average p q (envelope n p q δ r) n 0 ≤ exp (-(n:ℝ)*δ^2) := by
  apply (bound h k r (-(n*((p-q)*r+2*δ^2))) n).trans_eq
  rw [w]
  congr 1
  ring

end ClockNetwork.LampTrials
