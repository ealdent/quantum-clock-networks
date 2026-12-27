import Frontiers.clock_record_time.extensions.Localize
import Frontiers.clock_record_time.Record

/-! Two-column overlap bound for a report of a material instrument
including its work register. The other column pair is an arbitrarily
chosen orthonormal pair, so the estimate includes conditional repair. -/
namespace BinaryRecord
open Matrix MemoryRecord
open scoped ComplexOrder InnerProductSpace
noncomputable section

abbrev B := Fin 2
abbrev Bit := Matrix B B ℂ
abbrev Pair (M : Type*) := Matrix M B ℂ
variable {M : Type*} [Fintype M]

theorem entry (A X : Pair M) (i j : B) :
    (Aᴴ * X) i j = ⟪vec A i, vec X j⟫_ℂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl

theorem diag (X : Pair M) (i : B) :
    ((Xᴴ * X) i i).re = ‖vec X i‖^2 := by
  rw [entry]
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm

theorem col_norm (X : Pair M) (i : B) :
    ‖vec X i‖ = Real.sqrt ((Xᴴ * X) i i).re := by
  rw [diag, Real.sqrt_sq (norm_nonneg _)]

theorem diagonal_sum (Y X : Pair M) (iso : Yᴴ * Y = 1) :
    ‖(Yᴴ * X).trace‖ ≤ ∑ i, Real.sqrt ((Xᴴ * X) i i).re := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Matrix.diag_apply, entry]
  apply (norm_inner_le_norm _ _).trans
  rw [col_norm, col_norm, iso, Matrix.one_apply_eq]
  simp

theorem rotate (Y X : Pair M) (U : Bit) (hu : U * Uᴴ = 1) :
    ((Y*U)ᴴ * (X*U)).trace = (Yᴴ * X).trace := by
  rw [conjTranspose_mul, Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc,
      Matrix.mul_assoc (Yᴴ*X) U, hu, Matrix.mul_one]

theorem overlap (Y X : Pair M) (iso : Yᴴ * Y = 1) :
    ‖(Yᴴ * X).trace‖^2 ≤ (Xᴴ * X).trace.re + 2*Real.sqrt (Xᴴ * X).det.re := by
  let h := posSemidef_conjTranspose_mul_self X
  let v := h.isHermitian.eigenvalues
  let U : Bit := h.isHermitian.eigenvectorUnitary
  have u : Uᴴ * U = 1 := h.isHermitian.eigenvectorUnitary.2.1
  have u' : U * Uᴴ = 1 := h.isHermitian.eigenvectorUnitary.2.2
  have diagU : (X*U)ᴴ * (X*U) = Matrix.diagonal fun i => (v i : ℂ) := by
    have spec : Xᴴ * X = U * Matrix.diagonal (fun i => (v i : ℂ)) * Uᴴ :=
      h.isHermitian.spectral_theorem
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Xᴴ X, spec,
      Matrix.mul_assoc _ Uᴴ, u, Matrix.mul_one, ← Matrix.mul_assoc, u, Matrix.one_mul]
  have orth : (Y*U)ᴴ * (Y*U) = 1 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Yᴴ Y, iso,
      Matrix.one_mul, u]
  have c := diagonal_sum (Y*U) (X*U) orth
  rw [rotate _ _ _ u', diagU] at c
  simp only [diagonal_apply_eq, Complex.ofReal_re, Fin.sum_univ_two] at c
  apply (pow_le_pow_left₀ (norm_nonneg _) c 2).trans
  have det : (Xᴴ * X).det.re = v 0 * v 1 := by
    rw [h.isHermitian.det_eq_prod_eigenvalues, Fin.prod_univ_two]
    simp [v]
  have tr : (Xᴴ * X).trace.re = v 0 + v 1 := by
    rw [h.isHermitian.trace_eq_sum_eigenvalues, Fin.sum_univ_two]
    simp [v]
  rw [det, tr, Real.sqrt_mul (h.eigenvalues_nonneg 0), add_sq,
    Real.sq_sqrt (h.eigenvalues_nonneg 0), Real.sq_sqrt (h.eigenvalues_nonneg 1)]
  exact le_of_eq (by ring)

def prob (X : Pair M) (i : B) := ((Xᴴ * X) i i).re

theorem prob_nn (X : Pair M) (i : B) : 0 ≤ prob X i := by
  rw [prob, diag]
  exact sq_nonneg _

theorem det_nn (X : Pair M) : 0 ≤ (Xᴴ * X).det.re :=
  (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self X).det_nonneg).1

theorem det_le (X : Pair M) : (Xᴴ * X).det.re ≤ prob X 0 * prob X 1 := by
  let A := Xᴴ * X
  have he : Aᴴ = A := (posSemidef_conjTranspose_mul_self X).isHermitian
  have im (i : B) : (A i i).im = 0 := by
    have e := congrArg (fun m => (m i i).im) he
    simp at e
    linarith
  have e : A 1 0 = star (A 0 1) := by rw [← Matrix.conjTranspose_apply, he]
  change A.det.re ≤ (A 0 0).re * (A 1 1).re
  rw [Matrix.det_fin_two, e, Complex.sub_re, Complex.star_def, Complex.mul_conj,
    Complex.ofReal_re, Complex.mul_re, im, zero_mul, sub_zero]
  exact sub_le_self _ (Complex.normSq_nonneg _)

end
end BinaryRecord
