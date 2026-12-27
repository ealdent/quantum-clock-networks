import Formal.ClockChallengeScore

/-!
In the crossing formula the two square roots can be charged to the
mean error of this pair alone. No untested input occurs in the bound.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Challenge
open Readout Resonance Register Offset Apparatus Storage

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z]
variable {H P : Operator X}

open Witness
namespace Reader
variable [DecidableEq I] (D : Reader H Y) (B : Reservoir.Basis D.r.law I)
variable (b : Sharp P)
include b
theorem cost_at (u v : X → ℂ) (p : 0 < weight v) (A : Set ℝ) (x : ℝ) :
    ‖dot (product u (Storage.slice D.r B A x)) (defect P D.r D.T v)‖ ≤
      Real.sqrt (weight u * weight v) * Real.sqrt (D.loss P v) := by
  have h := Readout.cauchy (product u (Storage.slice D.r B A x)) (defect P D.r D.T v)
  rw [mass_product,Storage.probability] at h
  have m := mul_le_of_le_one_right (weight_nn u) ((Storage.law D.r B).below A x)
  have g := h.trans (mul_le_mul m (D.mistake_bound (P:=P) v) (weight_nn _) (weight_nn _))
  rw [Complex.normSq_eq_norm_sq] at g
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (mul_nonneg (weight_nn _) (weight_nn _)),
    Real.sq_sqrt (D.cost v b).1,loss]
  exact g.trans_eq (by field_simp)

theorem combine (L : Link H P) :
    Real.sqrt (D.loss P L.u) + Real.sqrt (D.loss P L.v) ≤ 2 * Real.sqrt (D.pair L) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (D.pair_iv L b).1,pair]
  nlinarith only [Real.sq_sqrt (D.cost L.u b).1,Real.sq_sqrt (D.cost L.v b).1,
    sq_nonneg (Real.sqrt (D.loss P L.u) - Real.sqrt (D.loss P L.v))]
end Reader

end ClockNetwork.Challenge
