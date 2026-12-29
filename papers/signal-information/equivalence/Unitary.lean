import Frontiers.signal_information.extensions.Replacement

noncomputable section
namespace SignalRead.GMT
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

/-- Fill the zero columns after normalization, keeping all the nonzero ones. -/
theorem completeColumns (Z : CMat E) (q : E → ℝ) (diag : Zᴴ * Z = D q) :
    ∃ W : Frame E, Z = W.val * D (fun i => Real.sqrt (q i)) := by
  let s i := Real.sqrt (q i)
  let S : Set E := {i | s i ≠ 0}
  let v (i : E) := (s i : ℂ)⁻¹ • column Z i
  have length (i : E) : ‖column Z i‖ = s i := by
    rw [← Real.sqrt_sq (norm_nonneg _),norm_column,diag,D,diagonal_apply_eq,Complex.ofReal_re]
  have orth : Orthonormal ℂ (S.restrict v) := by
    rw [orthonormal_iff_ite]
    intro i j
    change inner ℂ (v i) (v j) = _
    by_cases e : i = j
    · subst j
      rw [if_pos rfl,inner_self_eq_norm_sq_to_K]
      have h : s i ≠ 0 := i.property
      simp [v,norm_smul,length,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (show 0 ≤ s i from Real.sqrt_nonneg _),h]
    · have a : (i : E) ≠ j := fun f => e (Subtype.ext f)
      have b : inner ℂ (column Z i) (column Z j) = (Zᴴ * Z) i j :=
        inner_matrix_col_col Z Z i j
      simp [v,inner_smul_left,inner_smul_right,b,diag,D,a,e]
  obtain ⟨b,agree⟩ := orth.exists_orthonormalBasis_extension_of_card_eq (by simp)
  let W : CMat E := Matrix.of fun a i => b i a
  have unit : Wᴴ * W = 1 := by
    ext i j
    rw [← inner_matrix_col_col,one_apply]
    exact orthonormal_iff_ite.mp b.orthonormal i j
  refine ⟨⟨W,mem_unitaryGroup_iff'.mpr unit⟩,?_⟩
  ext a i
  change Z a i = (W * D s) a i
  rw [D,mul_diagonal]
  change Z a i = b i a * (s i : ℂ)
  by_cases h : s i = 0
  · have e := norm_eq_zero.mp ((length i).trans h)
    have z : Z a i = 0 := congrArg (fun u : EuclideanSpace ℂ E => u a) e
    simp [z,h]
  · rw [agree i h]
    change Z a i = ((s i : ℂ)⁻¹ * Z a i) * ↑(s i)
    rw [mul_comm _ (↑(s i) : ℂ),← mul_assoc,mul_inv_cancel₀ (by exact_mod_cast h),one_mul]

/-- Square polar decomposition, including singular matrices. -/
theorem unitaryPolar (X : CMat E) :
    ∃ W : Frame E, X = W.val * CFC.sqrt (Xᴴ * X) := by
  have ps := posSemidef_conjTranspose_mul_self X
  let V := ps.isHermitian.eigenvectorUnitary
  let q := ps.isHermitian.eigenvalues
  let s := fun i => Real.sqrt (q i)
  have sq (i : E) : s i * s i = q i := Real.mul_self_sqrt (ps.eigenvalues_nonneg i)
  have e : Xᴴ * X = inBasis V q := spec ps.isHermitian
  have f : CFC.sqrt (Xᴴ * X) = inBasis V s :=
    CFC.sqrt_unique (by rw [inBasis_mul,funext sq,e])
      (inBasis_pos V (s:=s) (fun _ => Real.sqrt_nonneg _)).nonneg
  have diag : (X * V.val)ᴴ * (X * V.val) = D q := by
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ Xᴴ X,e,inBasis,
      ← Matrix.mul_assoc _ _ V.valᴴ,← Matrix.mul_assoc _ V.val,left,Matrix.one_mul,Matrix.mul_assoc,
      left,Matrix.mul_one]
  obtain ⟨W,w⟩ := completeColumns _ _ diag
  refine ⟨W * star V,?_⟩
  change X = W.val * V.valᴴ * _
  rw [f,inBasis,Matrix.mul_assoc,← Matrix.mul_assoc V.valᴴ,← Matrix.mul_assoc V.valᴴ,
    left,Matrix.one_mul,← Matrix.mul_assoc,← w,Matrix.mul_assoc,right,Matrix.mul_one]

end SignalRead.GMT
