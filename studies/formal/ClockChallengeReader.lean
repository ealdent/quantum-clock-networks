import Formal.ClockChallengeUniform

/-!
Use one and the same energy distribution on every challenge.
The lower cost depends on the geometric product of the link strengths.
The prior proportional to the factors also gives a valid bound.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Challenge
open Readout Resonance Register Offset Apparatus Storage

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z]
variable {H P : Operator X}
variable {n k : ℕ}

namespace Reader
variable (D : Reader H Y) (L : Fin n → Link H P)
variable (s : SymmetricOp H) (b : Sharp P) (g : Storage.independent L)
include s b g

theorem necessary :
    1 ≤ (Fintype.card Y:ℝ) * ∏ j, (L j).factor * Real.sqrt (D.pair (L j)) := by
  have a := support_product g (fun j => D.movement (Reservoir.energyBasis D.r.herm) s b (L j))
  simpa only [Fintype.card_fin] using a

theorem uniform_price (u : 0 < n) (e : n = 2*k) :
    charge L ≤ (Fintype.card Y:ℝ) * (D.error L)^k :=
  (correction L (fun j => D.pair (L j)) (D.necessary L s b g)).trans
    (mul_le_mul_of_nonneg_left (flat u e _ (fun j => (D.pair_iv (L j) b).1)) (by positivity))

theorem prior_price [NeZero n] (e : n = 2*k) :
    1 ≤ (Fintype.card Y:ℝ) * ((Storage.bill L / n)^n * (D.score L)^k) := by
  let f := fun j => (L j).factor * Real.sqrt (D.pair (L j))
  have a (j : Fin n) : 0 ≤ f j := mul_nonneg (L j).nonneg (Real.sqrt_nonneg _)
  have h := arithmetic (NeZero.pos n) a
  have w := pow_le_pow_left₀ (div_nonneg (sum_nonneg fun j _ => a j)
    (by positivity)) (div_le_div_of_nonneg_right (D.weighted L b) (by positivity : 0 ≤ (n:ℝ))) n
  refine (D.necessary L s b g).trans (mul_le_mul_of_nonneg_left ((h.trans w).trans_eq ?_)
    (by positivity))
  rw [mul_div_right_comm,mul_pow]
  congr 1
  conv_lhs => rhs; rw [e]
  rw [pow_mul,Real.sq_sqrt (D.score_iv L b).1]
end Reader

end ClockNetwork.Challenge
