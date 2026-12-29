import SignalInfo.GMT.Statements

noncomputable section
namespace SignalRead.GMT
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

variable {K : RMat (Fin n)}

/-- The largest eigenvalue bounds the whole quadratic form. -/
theorem topBound (k : K.IsHermitian) (s : ℝ) (m : ∀ i, k.eigenvalues i ≤ s) :
    (s • (1 : RMat (Fin n)) - K).PosSemidef := by
  let V := k.eigenvectorUnitary
  have h : K = V.val * Matrix.diagonal k.eigenvalues * V.valᴴ := k.spectral_theorem
  have d : Matrix.diagonal (fun i => s - k.eigenvalues i) =
      s • (1 : RMat (Fin n)) - Matrix.diagonal k.eigenvalues := by
    ext i j
    by_cases e : i = j <;> simp [e]
  have a := (posSemidef_diagonal_iff.mpr
    (show ∀ i, 0 ≤ s - k.eigenvalues i from fun i => sub_nonneg.mpr (m i))
    ).mul_mul_conjTranspose_same V.val
  have u : V.val * V.valᴴ = 1 := V.property.2
  rwa [d,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,
    Matrix.smul_mul,u,← h] at a

/-- Taking entrywise absolute values cannot increase the energy of a
matrix with nonpositive off-diagonal entries. -/
theorem modulusKernel {M : RMat (Fin n)} (a : M.PosSemidef)
    (off : ∀ i j, i ≠ j → M i j ≤ 0) {y : Fin n → ℝ} (e : M *ᵥ y = 0) :
    M *ᵥ (fun i => |y i|) = 0 := by
  let x i := |y i|
  apply (a.dotProduct_mulVec_zero_iff x).mp
  apply le_antisymm _ (a.2 x)
  apply le_trans _ ((a.dotProduct_mulVec_zero_iff y).mpr e).le
  simp only [dotProduct,mulVec,star_trivial,Finset.mul_sum,x]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [mul_left_comm |y i|,mul_left_comm (y i),← abs_mul]
  by_cases h : i = j
  · subst j
    rw [abs_of_nonneg (mul_self_nonneg _)]
  exact mul_le_mul_of_nonpos_left (le_abs_self _) (off i j h)

theorem positiveEigenvector [NeZero n] (k : K.IsHermitian)
    (off : ∀ i j, i ≠ j → 0 < K i j) :
    ∃ (s : ℝ) (x : Fin n → ℝ), (∀ i, 0 < x i) ∧ K *ᵥ x = s • x := by
  obtain ⟨j,_,m⟩ := exists_max_image univ k.eigenvalues univ_nonempty
  let s := k.eigenvalues j
  let y : Fin n → ℝ := ⇑(k.eigenvectorBasis j)
  let x i := |y i|
  have ne : y ≠ 0 := by
    intro z
    apply k.eigenvectorBasis.orthonormal.ne_zero j
    ext i
    exact congrFun z i
  have a := topBound k s (fun i => m i (mem_univ i))
  have e : (s • (1 : RMat (Fin n)) - K) *ᵥ y = 0 := by
    rw [sub_mulVec,smul_mulVec,one_mulVec,sub_eq_zero]
    exact (k.mulVec_eigenvectorBasis j).symm
  have g := modulusKernel a (by intro i l h; simpa [h] using (off i l h).le) e
  rw [sub_mulVec,smul_mulVec,one_mulVec,sub_eq_zero] at g
  refine ⟨s,x,?_,g.symm⟩
  intro i
  by_contra! bad
  have zero : x i = 0 := le_antisymm bad (abs_nonneg _)
  obtain ⟨l,hl⟩ := Function.ne_iff.mp ne
  have xl : 0 < x l := abs_pos.mpr hl
  have il : i ≠ l := by rintro rfl; exact xl.ne' zero
  have t : 0 < (K *ᵥ x) i := by
    change 0 < ∑ b, K i b * x b
    apply sum_pos'
    · intro b _
      by_cases ib : i = b
      · subst b; simp [zero]
      exact mul_nonneg (off i b ib).le (abs_nonneg _)
    · exact ⟨l,mem_univ _,mul_pos (off i l il) xl⟩
  have eq : K *ᵥ x = s • x := g.symm
  simp [eq,zero] at t

end SignalRead.GMT
