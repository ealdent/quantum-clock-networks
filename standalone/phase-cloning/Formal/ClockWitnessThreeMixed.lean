import Formal.ClockWitnessLimit
import Formal.ClockWitnessCeiling

/-!
Unnormalized eigenvectors carry their own mixing weights.
Degenerate coherences are permitted. The mismatch certificate,
tradeoff and parity ceilings apply to all these mixtures.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Witness
open Readout Resonance Register

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

variable {I : Type} [Fintype I]
variable {F : Operator (X × X)} {H : Operator Y} {A B : Family (ZMod d) X}
variable {E δ : ℝ} (f : Ladder F A B E δ) (s : SymmetricOp F)
variable (k : SymmetricOp H) (p : δ ≠ 0)
variable (u : I → (X × X) × Y → ℂ) (r : I → ℝ)
variable (e : ∀ i, Eigen (joined F H) (r i) (u i)) (n : ∑ i, weight (u i) = 1)
include f s k p e n

theorem mixed_robust (d2 : 2 ≤ d) :
    1 - (d:ℝ)*(1-∑ i, success A B (u i)) ≤
      ∑ i, ∑ y, Complex.normSq (dot (shared A B) (slice (u i) y)) := by
  have h := sum_le_sum (s:=univ) fun i _ => robust F H A B (u i) f s k p (e i) d2
  simpa only [overlap,sum_sub_distrib,← mul_sum,n] using h

variable (Q : Meter d Y)

theorem mixed_three {a : ℝ} (h : 0 ≤ a) :
    ∑ i, three A B Q (u i) ≤ factor d a * (1+a*(1-∑ i, success A B (u i))) := by
  have j := sum_le_sum (s:=univ) fun i _ => three_bound F H A B (u i) f s k p (e i) Q h
  simpa only [sum_add_distrib,sum_sub_distrib,← mul_sum,n] using j

theorem parity_ceiling :
    ∑ i, three A B Q (u i) ≤ 3/4 + if Even d then 0 else 1/(4*(d:ℝ)^2) := by
  have j := mixed_three f s k p u r e n Q (le_refl (0:ℝ))
  by_cases h : Even d
  · simpa only [zero_mul,add_zero,mul_one,even_ticks h,if_pos h] using j
  have o := Nat.not_even_iff_odd.mp h
  simpa only [zero_mul,add_zero,mul_one,odd_ticks o,if_neg h] using j

theorem conditional {v : ℝ} (g : ∑ i, success A B (u i) ≥ v) {a : ℝ} (h : 0 ≤ a) :
    ∑ i, three A B Q (u i) ≤ factor d a * (1+a*(1-v)) :=
  (mixed_three f s k p u r e n Q h).trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub le_rfl g) h)) (factor_pos h).le)

end ClockNetwork.Witness
