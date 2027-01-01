import Mathlib.Analysis.InnerProductSpace.Basic

/-! A reference qudit and commuting copies of the output matrix
algebra. Work over the realification to keep all quadratic forms real. -/
noncomputable section
namespace ClockFlow.Broadcast
open Finset Module
variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype D] [DecidableEq D]

structure Block (D E : Type*) [Fintype D] [DecidableEq D]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  u : D → D → End ℝ E
  mul : ∀ a b c d, u a b * u c d = if b=c then u a d else 0
  one : ∑ a, u a a = 1
  dual : ∀ a b x y, inner ℝ (u a b x) y = inner ℝ x (u b a y)

def Apart (U V : Block D E) :=
  ∀ a b c d, V.u c d * U.u a b = U.u a b * V.u c d

def bell (R U : Block D E) : End ℝ E := ∑ a, ∑ b, R.u a b * U.u a b

variable {R U V : Block D E}

theorem Apart.rev (h : Apart R U) : Apart U R :=
  fun a b c d => (h c d a b).symm

theorem slide {W : End ℝ E} (h : ∀ a b, W * R.u a b = R.u a b * W)
    (k : ∀ a b, W * U.u a b = U.u a b * W) : W * bell R U = bell R U * W := by
  simp only [bell,mul_sum,sum_mul,← mul_assoc,h]
  simp only [mul_assoc,k]

theorem dual (h : Apart R U) (x y : E) :
    inner ℝ (bell R U x) y = inner ℝ x (bell R U y) := by
  unfold bell
  simp only [LinearMap.sum_apply,sum_inner,inner_sum,End.mul_apply,R.dual,U.dual]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
    congrArg (fun W : End ℝ E => inner ℝ x (W y)) (h a b a b)

theorem two (h : Apart R U) (a b c d : D) :
    (R.u a b*U.u a b)*(R.u c d*U.u c d) =
      if b=c then R.u a d*U.u a d else 0 := by
  rw [← mul_assoc,mul_assoc (R.u a b),h,← mul_assoc,R.mul,mul_assoc _ (U.u a b),U.mul]
  split <;> simp

theorem square (h : Apart R U) :
    bell R U * bell R U = (Fintype.card D : ℝ) • bell R U := by
  simp only [bell,sum_mul,mul_sum,two h]
  simp only [sum_ite_eq',mem_univ,if_true,sum_const,card_univ,Nat.cast_smul_eq_nsmul]
  rw [sum_comm]

end ClockFlow.Broadcast
