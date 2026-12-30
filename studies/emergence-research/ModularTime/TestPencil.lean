import ModularTime.ThreeTomography

noncomputable section
namespace ModularTime.Three
open Set Submodule
open scoped InnerProductSpace
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] {J : Type*} [Fintype J]

/-! A pencil of yes projections. The first four scalar moments
are the only data used from this pencil. -/
namespace Lab
open Finset
variable (A : Lab J H)
def test : (J → ℝ) →ₗ[ℝ] (H →L[ℝ] H) where
  toFun z := ∑ j, z j • A.P j
  map_add' x y := by simp [add_smul,sum_add_distrib]
  map_smul' x y := by simp [Finset.smul_sum,smul_smul]

theorem at_one [DecidableEq J] (i : J) :
    A.test (Pi.single i 1) = A.P i := by
  simp [test,Pi.single_apply,ite_smul]

theorem test_sym (z : J → ℝ) (x y : H) :
    ⟪A.test z x,y⟫_ℝ = ⟪x,A.test z y⟫_ℝ := by
  simp only [test,LinearMap.coe_mk,AddHom.coe_mk,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply,sum_inner,inner_sum,real_inner_smul_left,
    real_inner_smul_right,A.sym]

def one (z : J → ℝ) := ⟪A.g,A.test z A.g⟫_ℝ
def two (z : J → ℝ) := ‖A.test z A.g‖^2
def cube (z : J → ℝ) := ⟪A.test z A.g,A.test z (A.test z A.g)⟫_ℝ
def four (z : J → ℝ) := ‖A.test z (A.test z A.g)‖^2

theorem mix_two (a b : J → ℝ) : A.two (a+b) =
    A.two a + 2 * ⟪A.test a A.g,A.test b A.g⟫_ℝ + A.two b := by
  simp only [two,map_add,ContinuousLinearMap.add_apply,norm_add_sq_real]

theorem insert_cube {z : J → ℝ} (hz : A.test z A.g = 0) (x : J → ℝ) :
    A.cube (x+z) - A.cube x = ⟪A.test x A.g,A.test z (A.test x A.g)⟫_ℝ := by
  simp [cube,hz,inner_add_right]

theorem xy_cube {z : J → ℝ} (hz : A.test z A.g = 0) (x y : J → ℝ) :
    (A.cube (x+y+z)-A.cube (x+y)) - (A.cube (x+z)-A.cube x) -
      (A.cube (y+z)-A.cube y) = 2*⟪A.test y A.g,A.test z (A.test x A.g)⟫_ℝ := by
  rw [A.insert_cube hz,A.insert_cube hz,A.insert_cube hz]
  simp only [map_add,ContinuousLinearMap.add_apply,inner_add_left,inner_add_right]
  rw [← A.test_sym z (A.test x A.g) (A.test y A.g),
      real_inner_comm (A.test z (A.test x A.g)) (A.test y A.g)]
  ring
end Lab

structure Moments (A : Lab J H) (B : Lab J K) : Prop where
  unit : ‖A.g‖ = ‖B.g‖
  one : ∀ x, A.one x = B.one x
  two : ∀ x, A.two x = B.two x
  cube : ∀ x, A.cube x = B.cube x
  four : ∀ x, A.four x = B.four x

end ModularTime.Three
