import ClockFlow.FullTail

/-! The polynomial reflection identity behind recovery of the early
clock from a sparse sequence of later readings. -/
noncomputable section
namespace ClockFlow.Backward
open Module Distance Sustained
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (T : End ℝ Y)

def op : ℕ → End ℝ Y
  | 0 => 1
  | 1 => T
  | n+2 => (2:ℝ) • (T * op (n+1)) - op n

theorem apply_op (n : ℕ) (v : Y) : op T n v = Distance.act T n v := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n a b => rw [op,LinearMap.sub_apply,LinearMap.smul_apply,End.mul_apply,a,b,Distance.act]

theorem commute (n : ℕ) (v : Y) : op T n (T v) = T (op T n v) := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n a b =>
    rw [op]
    simp only [LinearMap.sub_apply,LinearMap.smul_apply,End.mul_apply,a,b,map_sub,map_smul]

theorem symmetric (h : T.IsSymmetric) (n : ℕ) (v w : Y) :
    inner ℝ (op T n v) w = inner ℝ v (op T n w) := by
  induction n using Nat.twoStepInduction generalizing w with
  | zero => rfl
  | one => exact h v w
  | more n a b =>
    rw [op]
    simp only [LinearMap.sub_apply,LinearMap.smul_apply,End.mul_apply,inner_sub_left,
      inner_sub_right,real_inner_smul_left,real_inner_smul_right,h _ w,b,a,commute]

theorem next (n : ℕ) (v : Y) :
    (2:ℝ) • T (op T (n+1) v) = op T n v+op T (n+2) v := by
  rw [op,LinearMap.sub_apply,LinearMap.smul_apply,End.mul_apply]
  abel

theorem pair (i j : ℕ) (v : Y) :
    (2:ℝ) • op T i (op T (j+i) v) = op T j v+op T (j+2*i) v := by
  induction i using Nat.twoStepInduction generalizing j with
  | zero => simp [op,two_smul]
  | one => exact next T j v
  | more n a b =>
    have f := b (j+1)
    have g := a (j+2)
    rw [show j+1+(n+1) = j+(n+2) by omega,show j+1+2*(n+1) = j+2+2*n+1 by omega] at f
    rw [show j+2+n = j+(n+2) by omega] at g
    rw [op,LinearMap.sub_apply,LinearMap.smul_apply,End.mul_apply,
      smul_sub,smul_comm,← map_smul,f,g,map_add,smul_add,next,next,
      show j+2*(n+2) = j+2+2*n+2 by omega]
    abel

theorem eigen {v : Y} {t : ℝ} (h : T v = t • v) (n : ℕ) :
    op T n v = wave n t • v := by
  induction n using Nat.twoStepInduction with
  | zero => rw [op,wave,one_smul,End.one_apply]
  | one => exact h
  | more n a b =>
    rw [op,LinearMap.sub_apply,LinearMap.smul_apply,End.mul_apply,b,a,map_smul,h,wave]
    module

theorem twice {q : ℝ} (h : 0 < q) (n k : ℕ) :
    2*q^(k+n)*wave n (pole q) = q^k+q^(k+2*n) := by
  rw [pole,exterior h,pow_add,pow_add,mul_comm 2 n,pow_mul]
  field_simp
  ring

end ClockFlow.Backward
