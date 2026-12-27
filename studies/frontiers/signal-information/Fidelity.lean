import Frontiers.signal_information.extensions.Optimum

/-! Symmetry and normalization for root fidelity. The variational
formula uses the same contractions as the entropy certificate. -/
namespace SignalRead
open SignalInfo Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
variable {E : Type} [Fintype E] [DecidableEq E]

def column (A : CMat E) (i : E) := (EuclideanSpace.equiv E ℂ).symm (A.col i)

omit [DecidableEq E] in
theorem norm_column (A : CMat E) (i : E) : ‖column A i‖ ^ 2 = ((Aᴴ * A) i i).re := by
  rw [EuclideanSpace.norm_sq_eq,Matrix.mul_apply,Complex.re_sum]
  apply sum_congr rfl
  intro j _
  rw [conjTranspose_apply,Complex.star_def,Complex.conj_mul',← Complex.ofReal_pow,Complex.ofReal_re]
  rfl

theorem column_contract {R : CMat E} (h : ‖R‖ ≤ 1) (A : CMat E) (i : E) :
    ‖column (R * A) i‖ ≤ ‖column A i‖ := by
  have u := R.l2_opNorm_mulVec (column A i)
  exact u.trans (mul_le_of_le_one_left (norm_nonneg _) h)

theorem shrink {R : CMat E} (h : ‖R‖ ≤ 1) (A : CMat E) :
    ((R*A)ᴴ * (R*A)).trace.re ≤ (Aᴴ * A).trace.re := by
  simp only [Matrix.trace,diag_apply,Complex.re_sum]
  apply sum_le_sum
  intro i _
  rw [← norm_column,← norm_column]
  exact pow_le_pow_left₀ (norm_nonneg _) (column_contract h _ _) _

omit [DecidableEq E] in
theorem two_norms (A B : CMat E) :
    2 * (Aᴴ * B).trace.re ≤ (Aᴴ * A).trace.re + (Bᴴ * B).trace.re := by
  have h := (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self (A-B)).trace_nonneg).1
  have e : (Bᴴ * A).trace.re = (Aᴴ * B).trace.re := by
    rw [← Complex.conj_re (Aᴴ * B).trace,← Complex.star_def,← trace_conjTranspose,
      conjTranspose_mul,conjTranspose_conjTranspose]
  simp only [conjTranspose_sub,Matrix.mul_sub,Matrix.sub_mul,trace_sub,Complex.sub_re,e] at h
  linarith

theorem root_le {A B : CMat E} (a : A.PosSemidef) (b : B.PosSemidef)
    (u : A.trace = 1) (v : B.trace = 1) : root A B ≤ 1 := by
  obtain ⟨R,h,e⟩ := polar (CFC.sqrt A * CFC.sqrt B)
  have sa := (CFC.sqrt_nonneg A).posSemidef.isHermitian.eq
  have sb := (CFC.sqrt_nonneg B).posSemidef.isHermitian.eq
  have t := two_norms (CFC.sqrt B) (R * CFC.sqrt A)
  rw [sb,← Matrix.mul_assoc,trace_mul_cycle,e,CFC.sqrt_mul_sqrt_self B b.nonneg,
    v,Complex.one_re] at t
  have w := shrink h (CFC.sqrt A)
  rw [sa,CFC.sqrt_mul_sqrt_self A a.nonneg,u,Complex.one_re] at w
  unfold root
  linarith

theorem root_ge (A B : CMat E) : 0 ≤ root A B :=
  (Complex.nonneg_iff.mp (CFC.sqrt_nonneg _).posSemidef.trace_nonneg).1

variable [Nonempty E]

theorem dual_norm (X R : CMat E) (h : ‖R‖ ≤ 1) : (X * R).trace.re ≤ nuclear X := by
  have ps := posSemidef_conjTranspose_mul_self X
  let V := ps.isHermitian.eigenvectorUnitary
  let q := ps.isHermitian.eigenvalues
  let s := fun i => Real.sqrt (q i)
  have sq (i : E) : s i * s i = q i := Real.mul_self_sqrt (ps.eigenvalues_nonneg i)
  have e : Xᴴ * X = inBasis V q := spec ps.isHermitian
  have f : CFC.sqrt (Xᴴ * X) = inBasis V s :=
    CFC.sqrt_unique (by rw [inBasis_mul,funext sq,e])
      (inBasis_pos V (s:=s) (fun _ => Real.sqrt_nonneg _)).nonneg
  have n : ‖V.valᴴ * R‖ ≤ 1 := by
    apply (norm_mul_le _ _).trans
    rw [l2_opNorm_conjTranspose,frame_norm,one_mul];exact h
  let Z := X * V.val
  have diag : Zᴴ * Z = D q := by
    unfold Z
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ Xᴴ X,e,inBasis,
      ← Matrix.mul_assoc _ _ V.valᴴ,← Matrix.mul_assoc _ V.val,left,Matrix.one_mul,Matrix.mul_assoc,
      left,Matrix.mul_one]
  have tr : (V.valᴴ * R * Z).trace = (X * R).trace := by
    unfold Z
    rw [← Matrix.mul_assoc,trace_mul_cycle,← Matrix.mul_assoc,
      right,Matrix.one_mul,trace_mul_comm]
  rw [nuclear,f,inBasis,trace_mul_cycle,left,Matrix.one_mul,D,trace_diagonal,← tr,
    Matrix.trace,Complex.re_sum,Complex.re_sum]
  apply sum_le_sum
  intro i _
  have u : ‖column Z i‖ = s i := by
    rw [← Real.sqrt_sq (norm_nonneg _),norm_column,diag,D,diagonal_apply_eq,Complex.ofReal_re]
  rw [diag_apply,Complex.ofReal_re]
  exact (Complex.re_le_norm _).trans
    (((column ((V.valᴴ * R) * Z) i).norm_apply_le i).trans ((column_contract n _ _).trans_eq u))

theorem adjoint_norm (X : CMat E) : nuclear Xᴴ ≤ nuclear X := by
  obtain ⟨R,h,e⟩ := polar Xᴴ
  rw [← e,← Complex.conj_re (Xᴴ * R).trace,← Complex.star_def,← trace_conjTranspose,
    conjTranspose_mul,conjTranspose_conjTranspose,trace_mul_comm]
  exact dual_norm _ _ ((l2_opNorm_conjTranspose _).trans_le h)

theorem root_symm (A B : CMat E) : root A B = root B A := by
  have e (X Y : CMat E) : root X Y ≤ root Y X := by
    have h := adjoint_norm (CFC.sqrt Y * CFC.sqrt X)
    rw [conjTranspose_mul,(CFC.sqrt_nonneg X).posSemidef.isHermitian.eq,
      (CFC.sqrt_nonneg Y).posSemidef.isHermitian.eq] at h
    exact h
  exact le_antisymm (e A B) (e B A)

end
end SignalRead
