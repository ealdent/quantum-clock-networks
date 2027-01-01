import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/- **What is left of a vector.** Take finitely many vectors `e` in a space with an inner product. Each vector `x` splits into a combination of them and a rest that is orthogonal to all of them. This file proves what is needed about the rest: it is the shortest of all `x - ∑ c e`, and the determinant of a matrix of inner products with two blocks splits off the determinant of the first block. What remains contains only the rests. -/
namespace Leftover
open Matrix
open scoped InnerProductSpace ComplexConjugate

section blocks
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- The determinant of a matrix with two blocks. -/
theorem split_off {A : Matrix m m ℂ} (h : IsUnit A.det) (B : Matrix m n ℂ) (C : Matrix n m ℂ) (D : Matrix n n ℂ) : (fromBlocks A B C D).det = A.det * (D - C * A⁻¹ * B).det := by
  have e : fromBlocks 1 0 (-(C * A⁻¹)) 1 * fromBlocks A B C D = fromBlocks A B 0 (D - C * A⁻¹ * B) := by
    rw [fromBlocks_multiply]
    congr 1
    · simp
    · simp
    · rw [Matrix.neg_mul, Matrix.mul_assoc, nonsing_inv_mul _ h, Matrix.mul_one, Matrix.one_mul, neg_add_cancel]
    · rw [Matrix.neg_mul, Matrix.one_mul]
      abel
  have d := congrArg Matrix.det e
  rwa [det_mul, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁, det_one, det_one, one_mul, one_mul] at d

/-- The two orders of a product give the same determinant. -/
theorem either (X : Matrix m n ℂ) (Y : Matrix n m ℂ) : (1 + X * Y).det = (1 + Y * X).det := by
  have a := split_off (A := (1 : Matrix m m ℂ)) (by simp) X (-Y) 1
  have b := split_off (A := (1 : Matrix n n ℂ)) (by simp) (-Y) X 1
  have s : (fromBlocks (1 : Matrix n n ℂ) (-Y) X 1) = (fromBlocks (1 : Matrix m m ℂ) X (-Y) 1).submatrix (Equiv.sumComm n m) (Equiv.sumComm n m) := (fromBlocks_submatrix_sum_swap_sum_swap _ _ _ _).symm
  rw [s, det_submatrix_equiv_self, a] at b
  simpa using b.symm
end blocks

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ι κ κ' : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix of the inner products. -/
noncomputable def gram (e : ι → H) (f : κ → H) : Matrix ι κ ℂ := Matrix.of fun i j => ⟪e i, f j⟫_ℂ

/-- The rest of `x`. -/
noncomputable def rest (e : ι → H) (x : H) : H := x - ∑ j, ((gram e e)⁻¹ *ᵥ fun k => ⟪e k, x⟫_ℂ) j • e j

omit [Fintype ι] [DecidableEq ι] in
theorem gram_adjoint (e : ι → H) (f : κ → H) : (gram e f)ᴴ = gram f e := by
  ext i j
  simp [gram, Matrix.conjTranspose_apply, inner_conj_symm]

variable {e : ι → H} (h : IsUnit (gram e e).det)
include h

/-- The rest is orthogonal to all `e`. -/
theorem rest_apart (x : H) (i : ι) : ⟪e i, rest e x⟫_ℂ = 0 := by
  have k : gram e e *ᵥ ((gram e e)⁻¹ *ᵥ fun k => ⟪e k, x⟫_ℂ) = fun k => ⟪e k, x⟫_ℂ := by rw [mulVec_mulVec, mul_nonsing_inv _ h, one_mulVec]
  have := congrFun k i
  rw [rest, inner_sub_right, inner_sum, sub_eq_zero, ← this]
  simp only [mulVec, dotProduct, gram, Matrix.of_apply, inner_smul_right]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem rest_apart_sum (x : H) (c : ι → ℂ) : ⟪∑ j, c j • e j, rest e x⟫_ℂ = 0 := by
  rw [sum_inner]
  exact Finset.sum_eq_zero fun j _ => by rw [inner_smul_left, rest_apart h, mul_zero]

/-- **The rest is the shortest one.** -/
theorem rest_least (x : H) (c : ι → ℂ) : ‖rest e x‖ ≤ ‖x - ∑ j, c j • e j‖ := by
  set d := (gram e e)⁻¹ *ᵥ fun k => ⟪e k, x⟫_ℂ with hd
  have s : x - ∑ j, c j • e j = ∑ j, (d j - c j) • e j + rest e x := by
    rw [rest, ← hd]
    simp only [sub_smul, Finset.sum_sub_distrib]
    abel
  have p := @norm_add_sq ℂ _ _ _ _ (∑ j, (d j - c j) • e j) (rest e x)
  rw [rest_apart_sum h, map_zero, mul_zero, add_zero, ← s] at p
  exact le_of_sq_le_sq (by nlinarith [sq_nonneg ‖∑ j, (d j - c j) • e j‖]) (norm_nonneg _)

omit h in
theorem rest_add (x y : H) : rest e (x + y) = rest e x + rest e y := by
  have : (fun k => ⟪e k, x + y⟫_ℂ) = (fun k => ⟪e k, x⟫_ℂ) + fun k => ⟪e k, y⟫_ℂ := funext fun k => inner_add_right _ _ _
  rw [rest, this, mulVec_add]
  simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, rest]
  abel

omit h in
theorem rest_smul (a : ℂ) (x : H) : rest e (a • x) = a • rest e x := by
  have : (fun k => ⟪e k, a • x⟫_ℂ) = a • fun k => ⟪e k, x⟫_ℂ := funext fun k => inner_smul_right _ _ _
  rw [rest, this, mulVec_smul]
  simp only [Pi.smul_apply, smul_eq_mul, MulAction.mul_smul, ← Finset.smul_sum, rest, smul_sub]

/-- A combination of the `e` leaves nothing. -/
theorem rest_none (c : ι → ℂ) : rest e (∑ j, c j • e j) = 0 := by
  have := rest_least h (∑ j, c j • e j) c
  rwa [sub_self, norm_zero, norm_le_zero_iff] at this

omit h in
/-- A vector that is orthogonal to all `e` is its own rest. -/
theorem rest_all {x : H} (o : ∀ i, ⟪e i, x⟫_ℂ = 0) : rest e x = x := by
  have : (fun k => ⟪e k, x⟫_ℂ) = 0 := funext o
  rw [rest, this, mulVec_zero]
  simp

/-- The inner products of the rests. -/
theorem rest_inner (x y : H) : ⟪rest e x, rest e y⟫_ℂ = ⟪x, rest e y⟫_ℂ := by
  nth_rw 1 [rest]
  rw [inner_sub_left, rest_apart_sum h, sub_zero]

theorem gram_rest (f : κ → H) (f' : κ' → H) : gram f f' - gram f e * (gram e e)⁻¹ * gram e f' = gram (fun i => rest e (f i)) fun j => rest e (f' j) := by
  ext i j
  show _ = ⟪rest e (f i), rest e (f' j)⟫_ℂ
  rw [rest_inner h, rest, inner_sub_right, inner_sum, sub_apply, Matrix.mul_assoc, Matrix.mul_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [inner_smul_right, mul_comm]
  rfl

variable [Fintype κ] [DecidableEq κ]

/-- **The determinant with two blocks.** -/
theorem blocks (f : κ → H) (D : Matrix κ κ ℂ) : (fromBlocks (gram e e) (gram e f) (gram f e) D).det = (gram e e).det * (D - gram f f + gram (fun i => rest e (f i)) fun j => rest e (f j)).det := by
  rw [split_off h, ← gram_rest h]
  congr 2
  abel

variable {ω : Type*} [Fintype ω] [DecidableEq ω]

omit [Fintype κ] [DecidableEq κ] h [DecidableEq ω] [Fintype ι] [DecidableEq ι] in
/-- If all vectors are combinations of a few, then so is the matrix. -/
theorem gram_few {f : κ → H} {v : ω → H} {L : Matrix ω κ ℂ} (hf : ∀ k, f k = ∑ i, L i k • v i) : gram f f = Lᴴ * gram v v * L := by
  ext j k
  show ⟪f j, f k⟫_ℂ = _
  rw [hf, hf, sum_inner, Matrix.mul_assoc, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_left, inner_sum, Matrix.mul_apply, conjTranspose_apply]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [inner_smul_right, mul_comm]
  rfl

omit h [Fintype ι] [DecidableEq ι] in
/-- **A change by a matrix of low rank.** -/
theorem low_rank {R : Matrix κ κ ℂ} (hR : IsUnit R.det) (L : Matrix ω κ ℂ) (G : Matrix ω ω ℂ) : (R + Lᴴ * G * L).det = R.det * (1 + G * (L * R⁻¹ * Lᴴ)).det := by
  have e : R + Lᴴ * G * L = R * (1 + R⁻¹ * Lᴴ * (G * L)) := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc R, mul_nonsing_inv _ hR, Matrix.one_mul, Matrix.mul_assoc]
  rw [e, det_mul, either]
  congr 3
  simp only [Matrix.mul_assoc]

#print axioms split_off
#print axioms either
#print axioms gram_adjoint
#print axioms rest_apart
#print axioms rest_apart_sum
#print axioms rest_least
#print axioms rest_add
#print axioms rest_smul
#print axioms rest_none
#print axioms rest_all
#print axioms rest_inner
#print axioms gram_rest
#print axioms blocks
#print axioms gram_few
#print axioms low_rank
end Leftover
