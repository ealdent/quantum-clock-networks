import ClockFlow.BellBlock

/-! Sandwiched Bell tests for different receivers. -/
noncomputable section
namespace ClockFlow.Broadcast
open Finset Module
variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype D] [DecidableEq D]

variable {R U V : Block D E}

theorem elbow (h : Apart R U) (a b : D) :
    bell R U * R.u a b = ∑ x, R.u x b * U.u x a := by
  simp only [bell,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single a]
  · rw [mul_assoc,h,← mul_assoc,R.mul,if_pos rfl]
  · intro j _ p
    rw [mul_assoc,h,← mul_assoc,R.mul,if_neg p,zero_mul]
  simp

theorem sandwich (h : Apart R U) (a b : D) :
    bell R U * R.u a b * bell R U = if a=b then bell R U else 0 := by
  rw [elbow h,bell]
  simp only [sum_mul]
  have q (x y z : D) :
      R.u x b * U.u x a * (R.u y z * U.u y z) =
        if b=y then (if a=y then R.u x z * U.u x z else 0) else 0 := by
    rw [← mul_assoc,mul_assoc (R.u x b),h,← mul_assoc,R.mul,mul_assoc _ (U.u x a),U.mul]
    split_ifs <;> simp
  simp only [mul_sum,q,sum_ite_irrel,sum_const_zero,sum_ite_eq,mem_univ,if_true]

theorem one_copy (u : Apart R U) (v : Apart R V) (z : Apart U V) :
    bell R U * bell R V * bell R U = bell R U := by
  have w (a b : D) := slide (W := V.u a b) (fun i j => v i j a b)
    (fun i j => z i j a b)
  have q (a b : D) : bell R U * (R.u a b * V.u a b) * bell R U =
      if a=b then bell R U * V.u a a else 0 := by
    rw [mul_assoc,mul_assoc (R.u a b),w,← mul_assoc (R.u a b),← mul_assoc,
      ← mul_assoc,sandwich u]
    split <;> simp_all only [zero_mul]
  rw [show bell R V = ∑ a, ∑ b, R.u a b * V.u a b from rfl]
  simp only [mul_sum,sum_mul,q,sum_ite_eq,mem_univ,if_true]
  rw [← mul_sum,V.one,mul_one]

end ClockFlow.Broadcast
