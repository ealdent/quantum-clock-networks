import Formal.ClockToleranceRemote

/-!
Discard the one-error outputs and project the
two-error outputs onto their common direction. This
gives a lower bound on the squared output norm.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Tolerance
open Readout Resonance Register Offset Universal

variable {d : ℕ} [NeZero d]

variable (p : Choice d)
theorem square_remote (v : Choice d → ℝ) :
    (remote p v)^2 ≤ (n d)^2 * remote p (fun q => v q ^ 2) := by
  have a := avg_square (rest p.1 ×ˢ rest p.2) v
  rw [card_product,Nat.cast_mul,size_rest,size_rest,← pow_two,sum_product,sum_product] at a
  exact a

theorem projected (v : Choice d → ℂ) :
    (n d)^2*(v p).re^2 + (remote p (fun q => (v q).re))^2 ≤ (n d)^2*weight v := by
  let w := fun q => (v q).re^2
  have a : (v p).re ^ 2 + remote p w ≤ weight v := by
    have b : ∑ q, w q ≤ weight v := by
      refine sum_le_sum fun q _ => ?_
      rw [Complex.normSq_apply]
      unfold w
      nlinarith only [sq_nonneg (v q).im]
    rw [grid p] at b
    have g := nn_sides p w (fun _ => sq_nonneg _)
    change w p + remote p w ≤ _
    linarith only [g,b]
  have j := square_remote p (fun q => (v q).re)
  exact (add_le_add le_rfl j).trans (by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left a (sq_nonneg _))

end ClockNetwork.Tolerance
