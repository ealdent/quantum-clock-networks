import Frontiers.path_capacity.extensions.QubitMixing
import Frontiers.path_capacity.extensions.Longer

/-! Entropy and purity from the determinant of a two-dimensional
density matrix. Eigenvalues may vanish or coincide. -/
namespace PathQubit
open Real Matrix SignalInfo SignalRead
open scoped MatrixOrder ComplexOrder
noncomputable section

abbrev Q := CMat (Fin 2)
def height (A : Q) : ℝ := 2 * Real.sqrt A.det.re
variable {A B : Q}

theorem height_sq (h : A.PosSemidef) : height A ^ 2 = 4 * A.det.re := by
  rw [height,mul_pow,Real.sq_sqrt (Complex.nonneg_iff.mp h.det_nonneg).1]
  norm_num

theorem height_prod (h : A.PosSemidef) :
    height A ^ 2 = 4 * h.isHermitian.eigenvalues 0 * h.isHermitian.eigenvalues 1 := by
  rw [height_sq h,h.isHermitian.det_eq_prod_eigenvalues,Fin.prod_univ_two,mul_assoc]
  simp

theorem height_range (h : A.PosSemidef) (t : A.trace = 1) :
    height A ∈ Set.Icc (0:ℝ) 1 := by
  have k := spectrum_sum h.isHermitian t
  rw [Fin.sum_univ_two] at k
  refine ⟨by unfold height; positivity,?_⟩
  nlinarith [height_prod h,congrArg (fun x : ℝ => x^2) k,
    sq_nonneg (h.isHermitian.eigenvalues 0 - h.isHermitian.eigenvalues 1)]

theorem pair_eq {a b : ℝ} (t : a + b = 1) :
    negMulLog a + negMulLog b = ent (4*a*b) := by
  rw [ent,rad,show 1-4*a*b=(a-b)^2 by nlinarith [congrArg (fun x : ℝ => x^2) t],
    sqrt_sq_eq_abs]
  rcases le_total b a with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h),show (1-(a-b))/2=b by linarith,
      binEntropy_eq_negMulLog_add_negMulLog_one_sub,show 1-b=a by linarith,add_comm]
  · rw [abs_of_nonpos (sub_nonpos.mpr h),show (1- -(a-b))/2=a by linarith,
      binEntropy_eq_negMulLog_add_negMulLog_one_sub,show 1-a=b by linarith]

theorem state_entropy (h : A.PosSemidef) (t : A.trace = 1) :
    vNEntropy h.isHermitian = ent (height A ^ 2) := by
  have k := spectrum_sum h.isHermitian t
  rw [Fin.sum_univ_two] at k
  rw [vNEntropy,Fin.sum_univ_two,neg_add,height_prod h,← pair_eq k]
  simp only [negMulLog,neg_mul]

theorem trace_det (S : Q) : S.trace^2 = (S*S).trace+2*S.det := by
  simp only [trace,diag_apply,Matrix.mul_apply,Fin.sum_univ_two,det_fin_two]
  ring

theorem purity (h : A.PosSemidef) (t : A.trace = 1) :
    2 * (A*A).trace.re = 2 - height A ^ 2 := by
  have e := congrArg Complex.re (trace_det A)
  rw [t,one_pow,Complex.one_re,Complex.add_re,Complex.mul_re,Complex.re_ofNat,
    Complex.im_ofNat,zero_mul,sub_zero] at e
  rw [height_sq h]
  linarith

end
end PathQubit
