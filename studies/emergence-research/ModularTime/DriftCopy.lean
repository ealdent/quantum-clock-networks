import ModularTime.DriftAll

noncomputable section
namespace ModularTime.Drift
open ContinuousLinearMap

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

structure Copy (V H : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] where
  put : V →L[ℝ] H
  read : H →L[ℝ] V
  isometry : read.comp put = 1
  left : ‖read‖ ≤ 1
  right : ‖put‖ ≤ 1

namespace Copy
variable (W : Copy V H)
variable {Q U : H →L[ℝ] H} {P T : V →L[ℝ] V}

def C (A : H →L[ℝ] H) := W.read.comp (A.comp W.put)
def out (A : H →L[ℝ] H) (B : V →L[ℝ] V) := A.comp W.put - W.put.comp B
def back (A : H →L[ℝ] H) (B : V →L[ℝ] V) := W.read.comp A - B.comp W.read

theorem bound (Q : H →L[ℝ] H) : ‖W.C Q‖ ≤ ‖Q‖ := by
  unfold C
  refine (opNorm_comp_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) W.left).trans ?_)
  exact (opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) W.right)

theorem outgoing (Q : H →L[ℝ] H) (P : V →L[ℝ] V) :
    W.read.comp (W.out Q P) = W.C Q - P := by
  rw [out,C,comp_sub,← comp_assoc _ W.put,W.isometry,one_def,id_comp]

theorem incoming (Q : H →L[ℝ] H) (P : V →L[ℝ] V) :
    (W.back Q P).comp W.put = W.C Q - P := by
  rw [back,C,sub_comp,comp_assoc,comp_assoc,W.isometry,one_def,comp_id]

theorem coarse (Q : H →L[ℝ] H) (P : V →L[ℝ] V) :
    ‖W.C Q-P‖ ≤ ‖W.out Q P‖ := by
  rw [← W.outgoing]
  exact (opNorm_comp_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) W.left)

theorem residual (Q : H →L[ℝ] H) (P : V →L[ℝ] V) :
    ‖W.out Q (W.C Q)‖ ≤ 2*‖W.out Q P‖ := by
  have k := (opNorm_comp_le W.put (W.C Q-P)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) W.right).trans (W.coarse Q P))
  rw [comp_sub] at k
  rw [two_mul]
  convert norm_sub_le_of_le (le_refl ‖W.out Q P‖) k using 2
  unfold out
  abel

theorem defect (U Q : H →L[ℝ] H) (T : V →L[ℝ] V) :
    W.C (U*Q)-W.C U*W.C Q = (W.back U T).comp (W.out Q (W.C Q)) := by
  rw [back,sub_comp,comp_assoc T,W.outgoing,sub_self,comp_zero,sub_zero]
  simp only [out,C,mul_def,comp_sub,comp_assoc]

theorem estimate (U Q : H →L[ℝ] H) (T P : V →L[ℝ] V) :
    ‖W.C (U*Q)-W.C U*W.C Q‖ ≤ ‖W.back U T‖*(2*‖W.out Q P‖) := by
  rw [W.defect U Q T]
  exact (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
    (W.residual Q P) (norm_nonneg _))

end Copy

end ModularTime.Drift
