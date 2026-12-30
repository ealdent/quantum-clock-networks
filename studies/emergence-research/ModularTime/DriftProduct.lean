import ModularTime.DriftCopy

noncomputable section
namespace ModularTime.Drift
open ContinuousLinearMap

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

namespace Copy

variable {W : Copy V H}
variable {Q U : H →L[ℝ] H} {P T : V →L[ℝ] V}
variable {a b e f : ℝ}

/-- Two-sided amplitude error and the smaller error of the visible form. -/
structure Fit (W : Copy V H) (U : H →L[ℝ] H) (T : V →L[ℝ] V) (a e : ℝ) : Prop where
  small : ‖T‖ ≤ 1
  large : ‖U‖ ≤ 1
  leave : ‖W.out U T‖ ≤ a
  enter : ‖W.back U T‖ ≤ a
  watch : ‖W.C U-T‖ ≤ e

namespace Fit
variable (A : W.Fit U T a e) (B : W.Fit Q P b f)
include A B

theorem forward : ‖W.out (U*Q) (T*P)‖ ≤ a+b := by
  have x := (opNorm_comp_le (W.out U T) P).trans
    ((mul_le_of_le_one_right (norm_nonneg _) B.small).trans A.leave)
  have y := (opNorm_comp_le U (W.out Q P)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) A.large).trans B.leave)
  have z := norm_add_le_of_le x y
  simpa only [out,mul_def,comp_sub,sub_comp,comp_assoc,sub_add_sub_cancel'] using z

theorem backward : ‖W.back (U*Q) (T*P)‖ ≤ a+b := by
  have x := (opNorm_comp_le (W.back U T) Q).trans
    ((mul_le_of_le_one_right (norm_nonneg _) B.large).trans A.enter)
  have y := (opNorm_comp_le T (W.back Q P)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) A.small).trans B.enter)
  have z := norm_add_le_of_le x y
  simpa only [back,mul_def,comp_sub,sub_comp,comp_assoc,sub_add_sub_cancel] using z

theorem compressed : ‖W.C (U*Q)-T*P‖ ≤ e+f+2*a*b := by
  have x := W.estimate U Q T P
  have y := mul_le_mul A.enter (mul_le_mul_of_nonneg_left B.leave (by norm_num : (0:ℝ) ≤ 2))
    (by positivity) ((norm_nonneg _).trans A.enter)
  have z := (mul_error (W.bound U |>.trans A.large) B.small).trans (add_le_add A.watch B.watch)
  have t := norm_add_le_of_le (x.trans y) z
  rw [sub_add_sub_cancel] at t
  convert t using 1
  ring

theorem product : W.Fit (U*Q) (T*P) (a+b) (e+f+2*a*b) where
  small := (norm_mul_le _ _).trans ((mul_le_of_le_one_right
    (norm_nonneg _) B.small).trans A.small)
  large := (norm_mul_le _ _).trans ((mul_le_of_le_one_right
    (norm_nonneg _) B.large).trans A.large)
  leave := A.forward B
  enter := A.backward B
  watch := A.compressed B

end Fit
end Copy

end ModularTime.Drift
