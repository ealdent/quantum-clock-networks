import Formal.ClockChallengeEquality

/-!
Product of nonnegative terms bounded by the power of their
arithmetic mean. The exponent is a natural number.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Challenge
open Readout Resonance Register Offset Apparatus Storage

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z]
variable {H P : Operator X}
variable {n : ℕ}

theorem arithmetic {f : Fin n → ℝ} (u : 0 < n) (a : ∀ j, 0 ≤ f j) :
    ∏ j, f j ≤ ((∑ j, f j) / (n:ℝ)) ^ n := by
  have b := Real.geom_mean_le_arith_mean univ (fun _ => 1) f
    (by intro _ _; norm_num) (by simp [u]) (fun j _ => a j)
  simp only [Real.rpow_one,one_mul,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one] at b
  have d := prod_nonneg (s:=univ) (fun j _ => a j)
  have e := pow_le_pow_left₀ (Real.rpow_nonneg d _) b n
  rwa [Real.rpow_inv_natCast_pow d u.ne'] at e

def charge (L : Fin n → Link H P) := (∏ j, (L j).factor)⁻¹

theorem charge_pos (L : Fin n → Link H P) : 0 < charge L :=
  inv_pos.mpr (prod_pos fun _ _ => factor_pos _)

theorem correction (L : Fin n → Link H P) {d : ℝ} (f : Fin n → ℝ)
    (a : 1 ≤ d * ∏ j, (L j).factor * Real.sqrt (f j)) :
    charge L ≤ d * ∏ j, Real.sqrt (f j) := by
  rw [prod_mul_distrib,mul_comm (∏ j, (L j).factor),← mul_assoc] at a
  rw [charge,inv_le_iff_one_le_mul₀ (prod_pos fun _ _ => factor_pos _)]
  exact a

end ClockNetwork.Challenge
