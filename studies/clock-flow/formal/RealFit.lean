import ClockFlow.ChartError

/-! Translation by b plus a quadratic drift, measured in a fixed
window. The coordinates outside the test use a constant continuation
for the drift only. -/
noncomputable section
namespace ClockFlow.Calibration
open Golden MeasureTheory
variable {D ε W x y u v a b r : ℝ}

def clamp (x : ℝ) := max (-1) (min 5 x)

theorem clamp_in (x : ℝ) : -1 ≤ clamp x ∧ clamp x ≤ 5 :=
  ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem clamp_abs (x : ℝ) (p : |b| ≤ 3) : |clamp x+b| ≤ 8 := by
  rw [abs_le] at p ⊢
  constructor <;> linarith [clamp_in x]

theorem clamp_eq (k : x ∈ Set.Icc (-1:ℝ) 5) : clamp x = x := by
  rw [clamp,min_eq_right k.2,max_eq_right k.1]

theorem clamp_lip (x y : ℝ) : |clamp x-clamp y| ≤ |x-y| := by
  apply (abs_max_sub_max_le_max _ _ _ _).trans
  apply max_le (by simp)
  apply (abs_min_sub_min_le_max _ _ _ _).trans
  simp

def smooth (A B C b t y : ℝ) := b-t+curve A B C (clamp y+b)

theorem smooth_cont (A B C b t : ℝ) : Continuous (smooth A B C b t) := by
  unfold smooth curve clamp
  fun_prop

structure Bound (A B C D : ℝ) : Prop where
  first : |A| ≤ 2*D
  second : |B| ≤ 2*D
  third : |C| ≤ 2*D

namespace Bound
variable {A B C : ℝ} (p : Bound A B C D)
include p

theorem positive : 0 ≤ D := by linarith [abs_nonneg A,p.first]

theorem short (k : |u| ≤ 8) : |curve A B C u| ≤ 150*D := by
  have l : u^2 ≤ 64 := by linarith [pow_le_pow_left₀ (abs_nonneg _) k 2,sq_abs u]
  have m := abs_le.mpr (show -(65:ℝ) ≤ u^2-1 ∧ u^2-1 ≤ 65 by constructor <;> nlinarith)
  have v : |A*(1+u^2)| ≤ 2*D*65 := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1+u^2)]
    exact mul_le_mul p.first (by linarith) (by positivity) (by linarith [p.positive])
  have b : |B*(u^2-1)| ≤ 2*D*65 := by
    rw [abs_mul]
    exact mul_le_mul p.second m (abs_nonneg _) (by linarith [p.positive])
  have c : |C*u| ≤ 2*D*8 := by
    rw [abs_mul]
    exact mul_le_mul p.third k (abs_nonneg _) (by linarith [p.positive])
  rw [abs_le] at v b c
  rw [curve,abs_le]
  constructor <;> linarith [p.positive]

theorem slope (k : |u| ≤ 8) (d : |v| ≤ 8) :
    |curve A B C u-curve A B C v| ≤ 40*D*|u-v| := by
  have b : |(A+B)*(u+v)| ≤ (4*D)*16 := by
    rw [abs_mul]
    apply mul_le_mul _ _ (abs_nonneg _) (by linarith [p.positive])
    · linarith [abs_add_le A B,p.first,p.second]
    · linarith [abs_add_le u v]
  rw [show curve A B C u-curve A B C v = ((A+B)*(u+v)/2-C)*(u-v) by unfold curve; ring,
    abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have f := abs_le.mp b
  have z := abs_le.mp p.third
  rw [abs_le]
  constructor <;> linarith [p.positive]

end Bound
end ClockFlow.Calibration
