import ClockFlow.ShiftSwap

/-! The discrepancy for a basis input and the symmetric question
is the squared chord between the two phases divided by four. -/
noncomputable section
namespace ClockFlow.Shifts
open Matrix Finset Conserving Repeat
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
variable {I D J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {U V A B R : Operator I} {i j : I} {e : D → I → ℂ} {u v p : I → ℂ}

theorem diag_single (u : I → ℂ) (i j : I) :
    diagonal u * single i j 1 = u i • (single i j 1 : Operator I) := by
  ext a b : 1
  rw [diagonal_mul,Matrix.smul_apply]
  by_cases h : i=a
  · subst a
    rfl
  simp [h]

theorem single_mass (i j : I) : Tag.weight (single i j 1 : Operator I)=1 := by
  simp [Tag.weight]

theorem comm_ray (u : I → ℂ) (i j : I) :
    (diagonal u*symmetric i j-symmetric i j*diagonal u)*ray j =
      ((u i-u j)/2) • single i j 1 := by
  rw [symmetric,Matrix.sub_mul,Matrix.mul_assoc,Matrix.mul_assoc,
    Matrix.smul_mul,Matrix.add_mul,Matrix.one_mul,exchange_ray,Matrix.mul_smul,
    Matrix.mul_add,ray,diag_single,diag_single,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.add_mul,Matrix.one_mul]
  rw [show Conserving.swap i j*single j j 1=single i j 1 from exchange_ray i j]
  module

theorem half_gap (u : I → ℂ) (i j : I) :
    disagree (symmetric i j) (diagonal u) (ray j)=Complex.normSq ((u i-u j)/2) := by
  have g : ray j*(ray j)ᴴ=ray j := by
    rw [show (ray j)ᴴ=ray j from (marked j).isSelfAdjoint]
    exact (marked j).isIdempotentElem
  rw [← g,split_sign (symmetric_sharp _ _),comm_ray,Tag.weight_scale,single_mass,mul_one]

end ClockFlow.Shifts
