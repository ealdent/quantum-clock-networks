import ModularTime.Rows

noncomputable section
namespace ModularTime.Three
open Set Submodule
open scoped InnerProductSpace
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] {J : Type*}

variable {A : Lab J H} {B : Lab J K} {e : J}
namespace Same
variable (s : Same A B e)
include s

theorem pair (i k : J) (b : Bool) :
    ‖A.P k (A.ask i b A.g)‖^2 = ‖B.P k (B.ask i b B.g)‖^2 := by
  simpa only [Lab.ask,if_true,s.left,s.right] using s.data i e k b true

theorem inner (i j k : J) (b : Bool) :
    ⟪A.P j (A.ask i b A.g),A.P k (A.ask i b A.g)⟫_ℝ =
    ⟪B.P j (B.ask i b B.g),B.P k (B.ask i b B.g)⟫_ℝ := by
  apply mul_left_cancel₀ (two_ne_zero : (2:ℝ) ≠ 0)
  rw [← A.polar,← B.polar,s.data,s.pair,s.data]

theorem gram (j k : J) : A.gram j k = B.gram j k := by
  simpa only [Lab.ask,if_true,s.left,s.right,Lab.gram,Lab.v] using s.inner e j k true

theorem row_pair (i j k : J) :
    A.cross j i k + A.cross k i j = B.cross j i k + B.cross k i j := by
  rw [← A.split,← B.split,s.inner,s.inner]
  have z := s.gram j k
  unfold Lab.gram Lab.v at z
  rw [z]

theorem cross (i j k : J) : A.cross i j k = B.cross i j k := by
  have a := s.row_pair j i k
  have b := s.row_pair k i j
  have c := s.row_pair i j k
  rw [A.cross_comm k j i,B.cross_comm k j i] at a
  rw [A.cross_comm j k i,B.cross_comm j k i,A.cross_comm i k j,B.cross_comm i k j] at b
  linarith only [a,b,c]

theorem reverse (i j : J) : A.reverse i j = B.reverse i j := by
  have a : ‖A.P i (A.v j)‖^2 = ‖B.P i (B.v j)‖^2 := s.pair j i true
  have b := s.data i j i true true
  have c := s.data i j i false true
  apply mul_left_cancel₀ (two_ne_zero : (2:ℝ) ≠ 0)
  rw [← A.alternating,← B.alternating,a]
  simp only [Lab.ask,if_true,Bool.false_eq_true,if_false] at b c ⊢
  rw [b,c]

end Same
end ModularTime.Three
