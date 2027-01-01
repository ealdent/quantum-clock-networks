import ModularTime.AreaMarkLag

/-! The tangent parabola bound in Montanaro, quant-ph/0607011, Eq. (8).
Factoring the gap as a positive matrix avoids diagonalizing again. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Marks
open Real Matrix Finset
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 1400000

variable {I : Type*} [Fintype I] [DecidableEq I] {A : Matrix I I ℂ}

theorem norm_diag (ha : A.PosSemidef) (i : I) : ‖A i i‖ = (A i i).re := by
  have he : (↑(A i i).re : ℂ) = A i i :=
    Complex.ext rfl (Complex.nonneg_iff.mp (diagonal_positive ha i)).2
  exact (congrArg norm he).symm.trans (Complex.norm_of_nonneg (real_diagonal ha i))

theorem tangent_matrix (ha : A.PosSemidef) (i : I) {t : ℝ} (ht : 0 ≤ t) :
    3*t^2*(A i i).re ≤ (∑ j, ‖A j i‖^2) + 2*t^3*‖CFC.sqrt A i i‖ := by
  let R := CFC.sqrt A
  have hr : R.PosSemidef := root_positive A
  have hr2 : R * R = A := square_root ha
  have h := real_diagonal ((ha.add (hr.smul (by positivity : (0:ℝ) ≤ 2*t))).conjTranspose_mul_mul_same
    (R - t • (1 : Matrix I I ℂ))) i
  have hrr : R*A = A*R := by rw [← hr2,Matrix.mul_assoc]
  simp only [conjTranspose_sub,conjTranspose_smul,conjTranspose_one,hr.isHermitian.eq,
    star_trivial,Matrix.sub_mul,Matrix.mul_sub,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,
    Matrix.mul_smul,mul_one,one_mul,hr2,hrr,Matrix.mul_assoc A R R] at h
  rw [← norm_column A,ha.isHermitian.eq,norm_diag (root_positive A)]
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Complex.sub_re,
    Complex.add_re,Complex.smul_re,smul_eq_mul] at h
  unfold R at h
  linarith only [h]

theorem tangent_best {d b c : ℝ} (hd : 0 < d) (hb : 0 < b)
    (h : ∀ t : ℝ, 0 ≤ t → 3*t^2*d ≤ b+2*t^3*c) : d^3 ≤ b*c^2 := by
  let t := √(b/d)
  have ht : 0 < t := by unfold t; positivity
  have he : t^2*d = b := by
    rw [show t^2 = b/d from sq_sqrt (by positivity),div_mul_cancel₀ _ hd.ne']
  have hd' : d ≤ t*c := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < t^2)
    linarith only [h t ht.le,he]
  have hh := pow_le_pow_left₀ hd.le hd' 2
  rw [← he]
  nlinarith only [mul_le_mul_of_nonneg_left hh hd.le]

theorem montanaro (ha : A.PosSemidef) (i : I) :
    (A i i).re^3 ≤ (∑ j, ‖A j i‖^2) * ‖CFC.sqrt A i i‖^2 := by
  rcases (real_diagonal ha i).eq_or_lt with h|h
  · rw [← h,zero_pow (by decide : 3 ≠ 0)]
    positivity
  refine tangent_best h ?_ (fun t ht => tangent_matrix ha i ht)
  have hl := single_le_sum (f:=fun j => ‖A j i‖^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  simp only [norm_diag ha] at hl
  exact lt_of_lt_of_le (by positivity) hl

end ModularTime.Gowdy.HistoryReader.Marks
