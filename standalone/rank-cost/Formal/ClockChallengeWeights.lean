import Formal.ClockChallengeAverage
import Mathlib.Analysis.MeanInequalities

/-!
Weighted AM–GM turns pointwise products into a constraint on
average resources. Zero-weight entries make a factor of one.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Challenge
open Readout Resonance Register Offset Apparatus Storage

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z]
variable {H P : Operator X}

theorem geometric {w : I → ℝ} (p : ∀ i, 0 ≤ w i) (h : ∑ i, w i = 1)
    {v : Z → I → ℝ} (q : ∀ j i, 0 ≤ v j i) {a : Z → ℝ}
    (b : ∀ j, ∑ i, w i * v j i ≤ a j) {f : I → ℝ}
    (m : ∀ i, 0 ≤ f i) (l : ∀ i, 0 < w i → f i ≤ ∏ j, v j i) :
    ∏ i, (f i) ^ (w i) ≤ ∏ j, a j := by
  calc
    _ ≤ ∏ i, ∏ j, v j i ^ (w i) := by
      refine prod_le_prod (fun i _ => Real.rpow_nonneg (m i) _) fun i _ => ?_
      rw [Real.finset_prod_rpow _ _ (fun j _ => q j i)]
      rcases (p i).eq_or_lt with h|h
      · simp [← h]
      exact Real.rpow_le_rpow (m i) (l i h) h.le
    _ ≤ _ := by
      rw [prod_comm]
      refine prod_le_prod (fun j _ => prod_nonneg fun i _ => Real.rpow_nonneg (q j i) _) ?_
      exact fun j _ => (Real.geom_mean_le_arith_mean_weighted _ w (v j)
        (fun i _ => p i) h (fun i _ => q j i)).trans (b j)

end ClockNetwork.Challenge
