import ModularTime.Refocus

noncomputable section
namespace ModularTime.Three
open Set Submodule
open scoped InnerProductSpace
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] {J : Type*} [Fintype J]

variable [DecidableEq J]

def both (i j : J) : J → ℝ := Pi.single i 1 + Pi.single j 1

namespace Lab
variable (A : Lab J H)
theorem pair_test (i j : J) (x : H) : A.test (both i j) x = A.P i x + A.P j x := by
  simp only [both,map_add,at_one,ContinuousLinearMap.add_apply]

theorem pair_square (i j : J) :
    A.test (both i j) (A.test (both i j) A.g) = A.v i + A.v j + (A.row i j + A.row j i) := by
  simp only [pair_test,map_add,Lab.v,Lab.row,A.square]
  abel

theorem pair_read (i j k : J) :
    ⟪A.v k,A.test (both i j) (A.test (both i j) A.g)⟫_ℝ =
      A.gram k i + A.gram k j + (A.cross i k j + A.cross j k i) := by
  simp only [A.pair_square,inner_add_right,gram,cross]

theorem pair_reverse (i j : J) :
    A.four (both i j) =
      A.gram i i+A.gram j j+2*A.gram i j +
      A.cross i j j+A.cross j i i+2*A.reverse i j +
      2*(A.cross i i j+A.cross j i i+A.cross i j j+A.cross j j i) := by
  have d (r s : J) : ‖A.row r s‖^2 = A.cross r s s := by
    rw [← real_inner_self_eq_norm_sq]
    exact A.idemp r _ _
  have f (r : J) : ‖A.v r‖^2 = A.gram r r := (real_inner_self_eq_norm_sq _).symm
  simp only [four,pair_square,norm_add_sq_real,d,f,inner_add_left,inner_add_right]
  unfold gram cross reverse
  ring
end Lab

variable {A : Lab J H} {B : Lab J K}

structure Resolved (A : Lab J H) (B : Lab J K) : Prop extends Moments A B where
  pairs : ∀ i j, A.correct (both i j)

namespace Resolved
variable (m : Resolved A B)
include m

theorem gram (i j : J) : A.gram i j = B.gram i j := by
  have h := m.toMoments.product (Pi.single j 1) (Pi.single i 1)
  rw [A.at_one,A.at_one,B.at_one,B.at_one] at h
  exact h

theorem sum_cross (i j k : J) :
    A.cross i k j + A.cross j k i = B.cross i k j + B.cross j k i := by
  have h := m.toMoments.recover (m.pairs i j) (Pi.single k 1)
  rw [A.at_one,B.at_one] at h
  change ⟪A.v k,_⟫_ℝ = ⟪B.v k,_⟫_ℝ at h
  rw [A.pair_read,B.pair_read,m.gram,m.gram] at h
  exact add_left_cancel h

theorem cross (i j k : J) : A.cross i j k = B.cross i j k := by
  have u := m.sum_cross i k j
  have v := m.sum_cross i j k
  have w := m.sum_cross j k i
  rw [A.cross_comm i k j,B.cross_comm i k j,A.cross_comm j k i,B.cross_comm j k i] at v
  rw [A.cross_comm k i j,B.cross_comm k i j] at w
  linarith only [u,v,w]

theorem reverse (i j : J) : A.reverse i j = B.reverse i j := by
  have h := m.four (both i j)
  simp only [Lab.pair_reverse,m.gram,m.cross] at h
  linarith only [h]
end Resolved

end ModularTime.Three
