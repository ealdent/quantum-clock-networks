import ModularTime.AreaMarkRotation

/-! An elementary square-root perturbation bound in a basis in
which the difference is diagonal. No assumption of commutation. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Marks
open Matrix Finset
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 1250000

variable {I : Type*} [Fintype I] [DecidableEq I] {A B U : Matrix I I ℂ}

theorem scalar_square {z w : ℂ} (hz : 0 ≤ z) (hw : 0 ≤ w) :
    ((z-w)*(z-w)).re ≤ ‖z*z - w*w‖ := by
  obtain ⟨hzr,hzi⟩ := Complex.le_def.mp hz
  obtain ⟨hwr,hwi⟩ := Complex.le_def.mp hw
  apply le_trans _ (Complex.abs_re_le_norm _)
  simp only [Complex.zero_re,Complex.zero_im] at hzr hwr hzi hwi
  simp only [Complex.mul_re,Complex.sub_re,Complex.sub_im,← hzi,← hwi]
  rcases le_total z.re w.re with h|h
  · apply le_trans _ (neg_le_abs _)
    nlinarith only [mul_nonneg hzr (sub_nonneg.mpr h)]
  apply le_trans _ (le_abs_self _)
  nlinarith only [mul_nonneg hwr (sub_nonneg.mpr h)]

theorem square_trace (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hd : ∀ i j, i ≠ j → A i j = B i j) :
    ((A-B)*(A-B)).trace.re ≤ ∑ i, ‖(A*A-B*B) i i‖ := by
  rw [Matrix.trace,Complex.re_sum]
  apply sum_le_sum
  intro i _
  rw [Matrix.diag_apply,Matrix.mul_apply,Matrix.sub_apply (A*A) (B*B)]
  rw [Matrix.mul_apply,Matrix.mul_apply,← sum_sub_distrib]
  have h1 (j : I) (_ : j ∈ Finset.univ) (hj : j ≠ i) :
      (A-B) i j * (A-B) j i = 0 := by rw [Matrix.sub_apply,hd i j hj.symm,sub_self,zero_mul]
  have h2 (j : I) (_ : j ∈ Finset.univ) (hj : j ≠ i) :
      A i j * A j i - B i j * B j i = 0 := by rw [hd i j hj.symm,hd j i hj,sub_self]
  rw [sum_eq_single_of_mem i (mem_univ i) h1,sum_eq_single_of_mem i (mem_univ i) h2,
    Matrix.sub_apply]
  exact scalar_square (diagonal_positive ha i) (diagonal_positive hb i)

theorem rotate_product (hu : U*Uᴴ = 1) (A B : Matrix I I ℂ) :
    Uᴴ*A*U * (Uᴴ*B*U) = Uᴴ*(A*B)*U := by
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc (Uᴴ*A),hu,mul_one]
  simp only [Matrix.mul_assoc]

theorem rotate_trace (hu : U*Uᴴ = 1) (A : Matrix I I ℂ) :
    (Uᴴ*A*U).trace = A.trace := by
  rw [Matrix.trace_mul_cycle,hu,one_mul]

theorem diagonal_basis (h : A.IsHermitian) :
    ∃ U : Matrix I I ℂ, U*Uᴴ = 1 ∧ ∀ i j, i ≠ j → (Uᴴ*A*U) i j = 0 := by
  let U : Matrix I I ℂ := h.eigenvectorUnitary
  have hl : Uᴴ*U = 1 := h.eigenvectorUnitary.2.1
  have hr : U*Uᴴ = 1 := h.eigenvectorUnitary.2.2
  have he : Uᴴ*A*U = diagonal (RCLike.ofReal ∘ h.eigenvalues) := by
    calc
      _ = Uᴴ*(U*diagonal (RCLike.ofReal ∘ h.eigenvalues)*Uᴴ)*U := by
        exact congrArg (fun M => Uᴴ*M*U) h.spectral_theorem
      _ = _ := by
        rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hl,one_mul,Matrix.mul_assoc,hl,mul_one]
  exact ⟨U,hr,fun i j hij => by rw [he,diagonal_apply_ne _ hij]⟩

end ModularTime.Gowdy.HistoryReader.Marks
