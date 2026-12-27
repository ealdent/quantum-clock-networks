import Formal.ClockCloningScores

/-!
For any finite parameter an extremal operation in dimension three
or larger must sometimes fail. For one or two levels the explicit
pair of filters succeeds with certainty.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Cloning
open Readout Resonance Register Witness

open scoped ComplexConjugate
variable {d : ℕ} [NeZero d] {a : ℝ}
variable {J : Type} [Fintype J]

theorem counts (q : ZMod d) :
    2*(Witness.count q:ℝ) ≤ d * copies q := by
  have t := q.val_lt
  rw [copies,Witness.count]
  split <;> norm_cast <;> omega

omit [NeZero d] in
theorem gap_at_one (h : 3 ≤ d) :
    2*(Witness.count (1:ZMod d):ℝ) < d * copies (1:ZMod d) := by
  haveI : Fact (1 < d) := ⟨by omega⟩
  rw [copies,Witness.count,ZMod.val_one,if_neg (by omega)]
  norm_cast
  omega

theorem certain (h : 0 ≤ a) (small : d ≤ 2) : success d a = 1 := by
  rw [success,div_eq_iff (Ensemble.dp d).ne',one_mul,div_eq_iff (peak_pos h).ne',
    volume,peak,mul_sum,mul_sum]
  apply sum_congr rfl
  intro q _
  rw [← mul_assoc,← mul_assoc]
  refine congrArg (· * (perEntry a q)^2) ?_
  have v := q.val_lt
  rw [copies,Witness.count]
  split <;> norm_cast <;> omega

theorem probabilistic (h : 0 ≤ a) (large : 3 ≤ d) : success d a < 1 := by
  rw [success,div_lt_iff₀ (Ensemble.dp d),one_mul,div_lt_iff₀ (peak_pos h),
    volume,peak,mul_sum,mul_sum]
  apply sum_lt_sum
  · intro q _
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (counts q) (sq_nonneg _)
  refine ⟨1,mem_univ _,?_⟩
  rw [← mul_assoc,← mul_assoc]
  exact mul_lt_mul_of_pos_right (gap_at_one large) (pow_pos (entry_pos h _) _)

theorem success_pos (h : 0 ≤ a) : 0 < success d a :=
  div_pos (div_pos (mul_pos (by norm_num) (volume_pos h)) (peak_pos h)) (Ensemble.dp d)

end ClockNetwork.Cloning
