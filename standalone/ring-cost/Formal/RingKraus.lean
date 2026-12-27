import Formal.RingGram

/-!
Elementary instrument identities. Summing final rows preserves the
whole Gram matrix. A complete local Kraus family splits the previous
effect. Trace normalization acts by a square root on a bra.
-/
noncomputable section
namespace RingKraus
open Matrix RingGram
open scoped ComplexOrder MatrixOrder ComplexConjugate
variable {I J V : Type*} [Fintype I] [Fintype J]

omit [Fintype I] in
/-- Summing the rank-one effects of a final basis readout restores
the original effect, including its off-diagonal entries. -/
theorem refine_rows (M : Matrix J I ℂ) :
    ∑ j, pureBlock (fun i => M j i) = gram M := by
  ext x y
  rw [Matrix.sum_apply, gram_apply]
  rfl

omit [Fintype I] in
/-- The completeness equation may be restricted to the reached subspace. -/
theorem split_gram {O : V → Type*} [∀ j, Fintype (O j)] {s : Finset V} (K : ∀ j, Matrix (O j) J ℂ)
    (M : Matrix J I ℂ) (ok : (∑ j ∈ s, gram (K j)) * M = M) :
    ∑ j ∈ s, gram (K j * M) = gram M := by
  calc
    _ = Mᴴ * ((∑ j ∈ s, gram (K j)) * M) := by
      rw [Matrix.sum_mul, Matrix.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [gram,conjTranspose_mul,Matrix.mul_assoc]
    _ = _ := by rw [ok]; rfl

omit [Fintype I] in
theorem norm_pure (a : ℝ) (ha : 0 ≤ a) (v : I → ℂ) :
    a • pureBlock v = pureBlock (fun i => (↑(Real.sqrt a) : ℂ) * v i) := by
  ext i j
  simp only [Matrix.smul_apply,pure_apply,Complex.real_smul,map_mul,Complex.conj_ofReal]
  have h : (↑(Real.sqrt a) : ℂ) * ↑(Real.sqrt a) = ↑a := by
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt ha]
  linear_combination -(conj (v i) * v j) * h

end RingKraus
