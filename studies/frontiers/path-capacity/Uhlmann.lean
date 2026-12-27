import Frontiers.path_capacity.extensions.PolarFrame

/-! The maximum real overlap of square purifications is exactly
root fidelity (Uhlmann's theorem in finite dimension). This version
keeps one purification fixed and realizes the other by a unitary. -/
namespace PathMoments
open Matrix SignalInfo SignalRead
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
variable {E : Type} [Fintype E] [DecidableEq E]

theorem self_adjoint (A : CMat E) : (CFC.sqrt A)ᴴ = CFC.sqrt A :=
  (CFC.sqrt_nonneg _).posSemidef.isHermitian.eq

theorem square {A : CMat E} (h : A.PosSemidef) :
    CFC.sqrt A * (CFC.sqrt A)ᴴ = A := by
  rw [self_adjoint,CFC.sqrt_mul_sqrt_self A h.nonneg]

theorem unitary_polar (X : CMat E) :
    ∃ U : Frame E, (X * U.val).trace.re = nuclear X := by
  let Y := CFC.sqrt (Xᴴ*X)
  have h : Yᴴ * Y = Xᴴ * X := by
    unfold Y
    rw [self_adjoint,CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self _).nonneg]
  obtain ⟨W,k⟩ := frames Y X h
  refine ⟨⟨W.valᴴ,unitary.star_mem W.property⟩,?_⟩
  change (X * W.valᴴ).trace.re = Y.trace.re
  rw [← k,trace_mul_cycle,left,Matrix.one_mul]

theorem aligned {A B : CMat E} (h : B.PosSemidef) :
    ∃ Y : CMat E, Y * Yᴴ = B ∧ ((CFC.sqrt A)ᴴ * Y).trace.re = root A B := by
  obtain ⟨U,e⟩ := unitary_polar (CFC.sqrt A * CFC.sqrt B)
  refine ⟨CFC.sqrt B * U.val,?_,?_⟩
  · rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ U.val U.valᴴ,right,
      Matrix.mul_one,square h]
  · rw [self_adjoint,← Matrix.mul_assoc]; exact e

variable [Nonempty E]

theorem trace_norm_adj (X : CMat E) : nuclear Xᴴ = nuclear X := by
  have u := adjoint_norm Xᴴ
  rw [conjTranspose_conjTranspose] at u
  exact (adjoint_norm X).antisymm u

omit [Nonempty E] in
theorem trace_norm_sq (X Y : CMat E) :
    nuclear (Xᴴ*Y) = nuclear (CFC.sqrt (X * Xᴴ)*Y) := by
  unfold nuclear
  rw [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_mul,self_adjoint,
    Matrix.mul_assoc,← Matrix.mul_assoc X,Matrix.mul_assoc Yᴴ (CFC.sqrt _),
    ← Matrix.mul_assoc (CFC.sqrt _),
    CFC.sqrt_mul_sqrt_self _ (posSemidef_mul_conjTranspose_self' _).nonneg]

theorem trace_norm (X Y : CMat E) : nuclear (Xᴴ*Y) = root (X*Xᴴ) (Y*Yᴴ) := by
  rw [trace_norm_sq,← trace_norm_adj,conjTranspose_mul,self_adjoint,trace_norm_sq,← root,
    root_symm]

theorem overlap_le (X Y : CMat E) : (Xᴴ * Y).trace.re ≤ root (X * Xᴴ) (Y * Yᴴ) := by
  have e := dual_norm (Xᴴ*Y) 1 (le_of_eq norm_one)
  rwa [Matrix.mul_one,trace_norm] at e

end
end PathMoments
