import WeightOrder
import ChernSolution

/-! # The odd-weight and Chern–Simons solutions fail the geometric order -/
noncomputable section
namespace ADM.Quantum.Weight
open TorusSpace Wheeler HJ OrderTest
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 200000

theorem chern_inverse : Chern.Allowed metric.w :=
  Or.inl (Chern.base_low inverse_eigen (by norm_num))

theorem odd_order_zero {ℓ : ↥(domain Odd) →ₗ[ℂ] ℂ}
    (hs : TwoShifts ℓ) (ho : OrderPositive ℓ) : ℓ = 0 :=
  order_zero (volume_label odd_volume) odd_inverse hs ho

theorem chern_order_zero {ℓ : Chern.Test →ₗ[ℂ] ℂ}
    (hs : TwoShifts ℓ) (ho : OrderPositive ℓ) : ℓ = 0 :=
  order_zero (volume_label Chern.volume_allowed) chern_inverse hs ho

theorem odd_gap :
    SquarePositive (evalAt odd_stable.consistent) ∧
    Pointwise (gap (volume_label odd_volume) odd_inverse) ∧
    evalAt odd_stable.consistent (gap (volume_label odd_volume) odd_inverse) = -1 ∧
    ¬OrderPositive (evalAt odd_stable.consistent) :=
  ⟨evalAt_squares _,gap_nonnegative _ _,odd_stable.gap_value odd_volume odd_inverse,
    odd_stable.not_order_positive odd_volume odd_inverse⟩

theorem chern_gap (t : ℝ) :
    SquarePositive (Chern.character t) ∧
    Pointwise (gap (volume_label Chern.volume_allowed) chern_inverse) ∧
    Chern.character t (gap (volume_label Chern.volume_allowed) chern_inverse) = -1 ∧
    ¬OrderPositive (Chern.character t) :=
  ⟨evalAt_squares (Chern.consistent t),gap_nonnegative _ _,
    (Chern.stable t).gap_value Chern.volume_allowed chern_inverse,
    (Chern.stable t).not_order_positive Chern.volume_allowed chern_inverse⟩

theorem odd_not_order_positive : ¬OrderPositive (evalAt odd_stable.consistent) :=
  odd_gap.2.2.2

theorem chern_not_order_positive (t : ℝ) : ¬OrderPositive (Chern.character t) :=
  (chern_gap t).2.2.2

#print axioms chern_inverse
#print axioms odd_order_zero
#print axioms chern_order_zero
#print axioms odd_gap
#print axioms chern_gap
#print axioms odd_not_order_positive
#print axioms chern_not_order_positive
end ADM.Quantum.Weight
