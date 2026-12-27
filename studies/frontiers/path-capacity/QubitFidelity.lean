import Frontiers.path_capacity.extensions.QubitDeterminant

/-! The exact qubit fidelity formula, including singular signals.
The convention here is to call the *square root* of fidelity "root". -/
namespace PathQubit
open Real Matrix SignalInfo SignalRead
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {A B : Q}

theorem det_sandwich (T : Q) (h : A.PosSemidef) :
    (T*A*T).det.re = A.det.re * (T*T).det.re := by
  rw [det_mul,det_mul,det_mul,mul_comm T.det A.det,mul_assoc,Complex.mul_re,
    (Complex.nonneg_iff.mp h.det_nonneg).2.symm,zero_mul,sub_zero]

theorem sqrt_det (h : A.PosSemidef) :
    (CFC.sqrt A).det.re = Real.sqrt A.det.re := by
  have k := Complex.nonneg_iff.mp ((CFC.sqrt_nonneg A).posSemidef.det_nonneg)
  have u := CFC.sqrt_mul_sqrt_self A h.nonneg
  have t := congrArg (fun M : Q => M.det.re) u
  dsimp only at t
  rw [det_mul,Complex.mul_re,k.2.symm,mul_zero,sub_zero] at t
  rw [← t,Real.sqrt_mul_self k.1]

theorem root_trace (h : A.PosSemidef) :
    (CFC.sqrt A).trace.re ^ 2 = A.trace.re + 2 * Real.sqrt A.det.re := by
  have u := (Complex.nonneg_iff.mp (CFC.sqrt_nonneg A).posSemidef.trace_nonneg).2.symm
  have t := congrArg Complex.re (trace_det (CFC.sqrt A))
  rw [CFC.sqrt_mul_sqrt_self A h.nonneg,Complex.add_re,Complex.mul_re,
    Complex.re_ofNat,Complex.im_ofNat,zero_mul,sub_zero,sqrt_det h,
    sq,Complex.mul_re,u,mul_zero,sub_zero] at t
  rwa [sq]

theorem square_fidelity (h : A.PosSemidef) (k : B.PosSemidef) :
    2 * root A B ^ 2 - 1 = 2 * (A*B).trace.re - 1 + height A * height B := by
  have a := (CFC.sqrt_nonneg A).posSemidef
  have b := (CFC.sqrt_nonneg B).posSemidef
  unfold root nuclear height
  rw [root_trace (posSemidef_conjTranspose_mul_self _),conjTranspose_mul,a.isHermitian.eq,b.isHermitian.eq,← Matrix.mul_assoc,
    Matrix.mul_assoc _ (CFC.sqrt A) (CFC.sqrt A),CFC.sqrt_mul_sqrt_self A h.nonneg,
    det_sandwich _ h,CFC.sqrt_mul_sqrt_self B k.nonneg,trace_mul_cycle,
    CFC.sqrt_mul_sqrt_self B k.nonneg,trace_mul_comm,
    sqrt_mul (Complex.nonneg_iff.mp h.det_nonneg).1]
  ring

end
end PathQubit
