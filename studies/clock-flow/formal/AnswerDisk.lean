import ClockFlow.AnswerInside

/-! If the odd part is itself a reflection, the region of the two
observed scores is exactly a disk. Construct its four-outcome record. -/
noncomputable section
namespace ClockFlow.Answer
open Matrix Finset Conserving Tag
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L]
  {P F A B H R U W X Y Z : Operator I} {G : L → Operator I} {a b : L → Bool}

def disk (U W : Operator I) (x y : ℝ) (v : Bool × Bool) :=
  (1/4:ℝ) • ((1:Operator I) + mix U W x y v.1 v.2)

theorem deficit (h : X.IsHermitian) {r : ℝ} (s : X*X=r • (1:Operator I))
    (d : r≤1) : 0 ≤ 1+X := by
  have n : 0 ≤ (1+X)ᴴ * (1+X) :=
    nonneg_iff_posSemidef.mpr (posSemidef_conjTranspose_mul_self _)
  have m : 0 ≤ (1-r) • (1:Operator I) := by
    rw [nonneg_iff_posSemidef]
    exact (nonneg_iff_posSemidef.mp (show (0:Operator I) ≤ 1 from zero_le_one)).smul (sub_nonneg.mpr d)
  have a : (1+X)ᴴ * (1+X) + (1-r) • (1:Operator I) = (2:ℝ) • (1+X) := by
    rw [conjTranspose_add,conjTranspose_one,h.eq,Matrix.add_mul,Matrix.one_mul,
      Matrix.mul_add,Matrix.mul_one,s,sub_smul,one_smul,two_smul]
    abel
  have k := a ▸ add_nonneg n m
  have pos := (nonneg_iff_posSemidef.mp k).smul (show 0 ≤ (2:ℝ)⁻¹ by norm_num)
  rw [smul_smul,inv_mul_cancel₀ two_ne_zero,one_smul] at pos
  exact nonneg_iff_posSemidef.mpr pos

theorem disk_pos (u : Symmetry U) (w : Symmetry W)
    (e : U*W= -(W*U)) {x y : ℝ} (d : x^2+y^2≤1) (v : Bool × Bool) :
    0 ≤ disk U W x y v := by
  have m := mix_square u e x y v.1 v.2
  rw [w.sq,← add_smul] at m
  have p := deficit (mix_herm u.herm w.herm x y v.1 v.2) m d
  exact nonneg_iff_posSemidef.mpr
    ((nonneg_iff_posSemidef.mp p).smul (show 0 ≤ (1/4:ℝ) by norm_num))

theorem disk_conserves (u : Commute H U) (w : Commute H W)
    (x y : ℝ) (v : Bool × Bool) :
    Commute H (disk U W x y v) :=
  ((Commute.one_right H).add_right ((u.smul_right _).add_right (w.smul_right _))).smul_right _

end ClockFlow.Answer
