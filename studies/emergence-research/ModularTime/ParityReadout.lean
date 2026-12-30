import ModularTime.TestPencil

noncomputable section
namespace ModularTime.Three
open Set Submodule
open scoped InnerProductSpace
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] {J : Type*} [Fintype J]

namespace Lab
open Finset
variable (A : Lab J H)

/-- Expected sign of the product of answers. Each step samples one
setting independently with the same weights. No label or ordering
information appears in the final score. -/
def batch (p : J → ℝ) : ℕ → H → ℝ
  | 0, x => ‖x‖^2
  | n+1, x => ∑ j, p j * (batch p n (A.P j x) - batch p n (x - A.P j x))

def signs (p : J → ℝ) : H →L[ℝ] H :=
  2 • A.test p - (∑ j, p j) • ContinuousLinearMap.id ℝ H

theorem signs_action (p : J → ℝ) (x : H) :
    A.signs p x = (2:ℝ) • ∑ j, p j • A.P j x - ∑ j, p j • x := by
  simp [signs,test,ContinuousLinearMap.sum_apply,Finset.sum_smul,two_smul]

theorem signs_sym (p : J → ℝ) (x y : H) :
    ⟪A.signs p x,y⟫_ℝ = ⟪x,A.signs p y⟫_ℝ := by
  simp only [signs_action,inner_sub_left,inner_sub_right,real_inner_smul_left,
    real_inner_smul_right,inner_sum,sum_inner,A.sym]

theorem one_step (p : J → ℝ) (x : H) (V : H →L[ℝ] H) :
    2 * ∑ j, p j * (⟪A.P j x,V (A.P j x)⟫_ℝ -
                   ⟪x-A.P j x,V (x-A.P j x)⟫_ℝ) =
      ⟪x,A.signs p (V x)⟫_ℝ + ⟪x,V (A.signs p x)⟫_ℝ := by
  rw [← A.signs_sym]
  simp only [signs_action,map_sub,map_smul,map_sum,inner_sub_left,inner_sub_right,
    real_inner_smul_left,real_inner_smul_right,inner_sum,sum_inner,mul_sum,
    ← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem batch_formula (p : J → ℝ) (n : ℕ) (x : H) :
    A.batch p n x = ⟪x,(A.signs p ^ n) x⟫_ℝ := by
  induction n generalizing x with
  | zero => simp [batch,real_inner_self_eq_norm_sq]
  | succ n ih =>
    simp only [batch,ih]
    apply mul_left_cancel₀ (two_ne_zero : (2:ℝ) ≠ 0)
    rw [A.one_step,two_mul]
    congr 1
    · rw [pow_succ']
      rfl

theorem signs_mul (p : J → ℝ) (t : ℝ) : A.signs (t • p) = t • A.signs p := by
  simp [signs,Finset.mul_sum,smul_sub,smul_smul,two_smul,smul_add]

theorem signs_add (p q : J → ℝ) : A.signs (p+q) = A.signs p + A.signs q := by
  simp only [signs,map_add,smul_add,Pi.add_apply,sum_add_distrib,add_smul]
  abel

end Lab

end ModularTime.Three
