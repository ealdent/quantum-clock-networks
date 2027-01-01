import ClockFlow.OneInterval

/-! No intermediate detector, position space or graph. Only an abstract
cosine family, a ground vector, and two endpoint pieces are given.
The parameter labels spectral filters, and need not be elapsed time. -/
noncomputable section
namespace ClockFlow.Waves
open Real Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Family (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  op : ℝ → End ℝ E
  zero : ∀ v, op 0 v = v
  even : ∀ x v, op (-x) v = op x v
  symm : ∀ x, (op x).IsSymmetric
  add : ∀ x y v, (2:ℝ) • op x (op y v) = op (x+y) v + op (x-y) v

namespace Family
variable (C : Family E)

theorem swap (x y : ℝ) (v : E) : C.op x (C.op y v) = C.op y (C.op x v) := by
  apply smul_right_injective E (show (2:ℝ) ≠ 0 by norm_num)
  dsimp only
  rw [C.add,C.add,add_comm x y,show x-y = -(y-x) by ring,C.even]

def safe (v : E) := ∀ x, ‖C.op 1 (C.op x v)‖^2 ≤ ‖C.op x v‖^2

theorem identity (x y : ℝ) (v : E) :
    ‖C.op x v - C.op (x+y) (C.op y v)‖^2 =
    (‖v‖^2 - ‖C.op (x+y) v‖^2) - (‖C.op y v‖^2 - ‖C.op (x+y) (C.op y v)‖^2) := by
  have diag (r : ℝ) : 2*‖C.op r v‖^2 =
      inner ℝ v (C.op (r+r) v) + ‖v‖^2 := by
    have q := congrArg (fun w => inner ℝ v w) (C.add r r v)
    simpa only [sub_self,C.zero,real_inner_smul_right,inner_add_right,← C.symm r v,
      real_inner_self_eq_norm_sq] using q
  have q : 2 * inner ℝ (C.op x v) (C.op (x+y) (C.op y v)) =
      ‖C.op x v‖^2 + inner ℝ (C.op x v) (C.op (x+y+y) v) := by
    rw [← real_inner_smul_right,C.add,inner_add_right,add_sub_cancel_right,
      real_inner_self_eq_norm_sq,add_comm]
  have e := congrArg (fun w => inner ℝ v w) (C.add x (x+y+y) v)
  simp only [real_inner_smul_right,inner_add_right] at e
  rw [← C.symm,show x+(x+y+y)=(x+y)+(x+y) by ring,show x-(x+y+y)= -(y+y) by ring,C.even] at e
  rw [norm_sub_sq_real]
  linarith [diag (x+y),diag y]

theorem align {v : E} (h : C.safe v) (hit : ‖C.op 1 v‖^2 = ‖v‖^2) (x : ℝ) :
    C.op x v = C.op (1-x) (C.op 1 v) := by
  have q := C.identity x (1-x) v
  rw [show x+(1-x)=(1:ℝ) by ring,hit] at q
  have p : ‖C.op x v - C.op 1 (C.op (1-x) v)‖^2 ≤ 0 := by linarith [h (1-x)]
  rw [C.swap 1] at p
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm p (sq_nonneg _))))

end Family
end ClockFlow.Waves
