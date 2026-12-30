import ModularTime.RealGraph

noncomputable section
namespace ModularTime.Three
open Set Submodule
open scoped InnerProductSpace
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] {J : Type*}

structure Lab (J H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  g : H
  P : J → H →L[ℝ] H
  square : ∀ i x, P i (P i x) = P i x
  sym : ∀ i x y, ⟪P i x,y⟫_ℝ = ⟪x,P i y⟫_ℝ

namespace Lab
variable (A : Lab J H)

def ask (i : J) (b : Bool) (x : H) := if b then A.P i x else x-A.P i x
def v (i : J) := A.P i A.g
def row (i j : J) := A.P i (A.v j)
def gram (i j : J) := ⟪A.v i,A.v j⟫_ℝ
def cross (i j k : J) := ⟪A.v j,A.row i k⟫_ℝ
def reverse (i j : J) := ⟪A.row i j,A.row j i⟫_ℝ

theorem idemp (i : J) (x y : H) :
    ⟪A.P i x,A.P i y⟫_ℝ = ⟪x,A.P i y⟫_ℝ := by rw [A.sym,A.square]

theorem cross_comm (i j k : J) : A.cross i j k = A.cross i k j := by
  unfold cross row
  rw [real_inner_comm,A.sym]

theorem polar (j k : J) (x : H) :
    ‖A.P k (A.ask j true x)‖^2 + ‖A.P k x‖^2 - ‖A.P k (A.ask j false x)‖^2 =
    2*⟪A.P j x,A.P k x⟫_ℝ := by
  simp only [ask,if_true,Bool.false_eq_true,if_false,map_sub,norm_sub_sq_real]
  rw [real_inner_comm,A.idemp]
  ring

theorem split (i j k : J) :
    ⟪A.P j A.g,A.P k A.g⟫_ℝ +
      ⟪A.P j (A.ask i true A.g),A.P k (A.ask i true A.g)⟫_ℝ -
      ⟪A.P j (A.ask i false A.g),A.P k (A.ask i false A.g)⟫_ℝ =
    A.cross j i k + A.cross k i j := by
  simp only [ask,if_true,Bool.false_eq_true,if_false,map_sub,inner_sub_left,inner_sub_right]
  unfold cross row v
  rw [A.sym j (A.P i A.g) (A.P k A.g),real_inner_comm (A.P k (A.P i A.g)) (A.P j A.g),
     A.sym k (A.P i A.g) (A.P j A.g)]
  ring

theorem alternating (i j : J) :
    ‖A.P i (A.v j)‖^2 + ‖A.P i (A.P j (A.ask i true A.g))‖^2 -
      ‖A.P i (A.P j (A.ask i false A.g))‖^2 = 2*A.reverse i j := by
  unfold reverse row v
  simp only [ask,if_true,Bool.false_eq_true,if_false,map_sub,norm_sub_sq_real]
  rw [A.idemp,A.sym i (A.P j A.g)]
  ring
end Lab

/-- The label e means skip the test. Keep failures as well as successes. -/
structure Same (A : Lab J H) (B : Lab J K) (e : J) : Prop where
  left : ∀ x, A.P e x = x
  right : ∀ x, B.P e x = x
  data : ∀ i j k b c,
    ‖A.P k (A.ask j c (A.ask i b A.g))‖^2 =
    ‖B.P k (B.ask j c (B.ask i b B.g))‖^2
end ModularTime.Three
