import ModularTime.TestPencil

noncomputable section
namespace ModularTime.Three
open Set Submodule
open scoped InnerProductSpace
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] {J : Type*} [Fintype J]

namespace Lab
variable (A : Lab J H)

/-- A pair can be corrected by a zero-on-input pencil element so
its square on the input is a linear combination of two known vectors. -/
def correct (x : J → ℝ) : Prop :=
  ∃ (z : J → ℝ) (a b : ℝ), A.test z A.g = 0 ∧
     A.test (x-z) (A.test (x-z) A.g) = a • A.g + b • A.test (x-z) A.g

theorem squared_residual (x : J → ℝ) (a b : ℝ) :
    ‖A.test x (A.test x A.g) - (a • A.g + b • A.test x A.g)‖^2 =
    A.four x + a^2 * ‖A.g‖^2 + 2*a*b*A.one x + b^2*A.two x -
    2*(a*A.two x + b*A.cube x) := by
  rw [norm_sub_sq_real,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,
      inner_add_right,real_inner_smul_right,real_inner_smul_right,
      A.test_sym x (A.test x A.g) A.g, real_inner_self_eq_norm_sq,
      real_inner_comm (A.test x A.g) (A.test x (A.test x A.g))]
  simp only [four,two,one,cube,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

theorem refocus {x z : J → ℝ} {a b : ℝ} (hz : A.test z A.g = 0)
    (hx : A.test (x-z) (A.test (x-z) A.g) = a • A.g + b • A.test (x-z) A.g) :
    A.test x (A.test x A.g) =
      a • A.g + b • A.test x A.g + A.test z (A.test x A.g) := by
  simp only [map_sub,ContinuousLinearMap.sub_apply,hz,sub_zero] at hx
  exact sub_eq_iff_eq_add.mp hx
end Lab

variable {A : Lab J H} {B : Lab J K}

namespace Moments
variable (m : Moments A B)
include m

theorem vanish {z : J → ℝ} (hz : A.test z A.g = 0) : B.test z B.g = 0 := by
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  change B.two z = 0
  rw [← m.two]
  simp [Lab.two,hz]

theorem transfer {x : J → ℝ} {a b : ℝ}
    (h : A.test x (A.test x A.g) = a • A.g + b • A.test x A.g) :
    B.test x (B.test x B.g) = a • B.g + b • B.test x B.g := by
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [B.squared_residual,← m.four,← m.unit,← m.one,← m.two,← m.cube,
      ← A.squared_residual,h,sub_self,norm_zero]
  norm_num

theorem product (x y : J → ℝ) :
    ⟪A.test y A.g,A.test x A.g⟫_ℝ = ⟪B.test y B.g,B.test x B.g⟫_ℝ := by
  have h := m.two (y+x)
  rw [A.mix_two,B.mix_two,m.two,m.two] at h
  linarith only [h]

theorem insert {z : J → ℝ} (hz : A.test z A.g = 0) (x y : J → ℝ) :
    ⟪A.test y A.g,A.test z (A.test x A.g)⟫_ℝ =
    ⟪B.test y B.g,B.test z (B.test x B.g)⟫_ℝ := by
  apply mul_left_cancel₀ (two_ne_zero : (2:ℝ) ≠ 0)
  rw [← A.xy_cube hz,← B.xy_cube (m.vanish hz)]
  simp only [m.cube]

theorem recover {x : J → ℝ} (c : A.correct x) (y : J → ℝ) :
    ⟪A.test y A.g,A.test x (A.test x A.g)⟫_ℝ =
    ⟪B.test y B.g,B.test x (B.test x B.g)⟫_ℝ := by
  obtain ⟨z,a,b,hz,hx⟩ := c
  rw [A.refocus hz hx,B.refocus (m.vanish hz) (m.transfer hx)]
  simp only [inner_add_right,real_inner_smul_right,m.insert hz,m.product,
    A.test_sym y A.g A.g,B.test_sym y B.g B.g]
  rw [show ⟪A.g,A.test y A.g⟫_ℝ = ⟪B.g,B.test y B.g⟫_ℝ from m.one y]
end Moments

end ModularTime.Three
