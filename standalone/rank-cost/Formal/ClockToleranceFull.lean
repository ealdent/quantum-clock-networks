import Formal.ClockToleranceStripe

/-!
Sum the grid estimates over all flag sectors, device
coordinates and ancillary labels. This proves the norm
bound for the actual physical commutator on arbitrary inputs.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Tolerance
open Readout Resonance Register Offset Universal

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

variable (L : Model d X Y) (S : Scheme (n d)) (p : Choice d)
variable (u : Space d X × Y → ℂ)

theorem fiber_weight :
    weight u = ∑ m, ∑ y, weight (fiber u m y) := by
  rw [weight,Fintype.sum_prod_type,Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_comm];rfl

theorem fiber_bound (m : Flags × Device d X) (y : Y) :
    weight (fiber (residual L (detector S p X Y) u) m y) ≤ price L S.cost * weight (fiber u m y) := by
  let v := output S p (enabled true m.1) (enabled false m.1) (fiber u m y)
  have w : fiber (residual L (detector S p X Y) u) m y = (gain L:ℂ) • v :=
    funext fun q => output_eq S p L u ((q,m),y)
  have j : weight v ≤ 2*n d*S.cost*weight (fiber u m y) :=
    output_bound _ _ _ _ _ (enabled_small _ _) (enabled_small _ _)
  rw [w]
  simp only [weight,Pi.smul_apply,smul_eq_mul,map_mul,← mul_sum,Complex.normSq_ofReal,← sq]
  unfold price
  exact (mul_le_mul_of_nonneg_left j (sq_nonneg (gain L))).trans_eq
    (by unfold weight;ring)

theorem sufficient :
    Witness.BoundedBy (residual L (detector S p X Y)) (price L S.cost) := by
  intro v
  rw [fiber_weight,fiber_weight v,mul_sum]
  refine sum_le_sum fun m _ => ?_
  rw [mul_sum]
  exact sum_le_sum fun y _ => fiber_bound L S p v m y

end ClockNetwork.Tolerance
